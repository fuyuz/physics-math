module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.Complex.Norm

/-!
# Where the order of the altermagnet comes from

The energy of the exchange field `J` in the two-sublattice model,

`F(J) = J²/U - ⟨√(t_x² + (t_z + J)²) + √(t_x² + (t_z - J)²)⟩ / 2`,

where `⟨·⟩` is the average over the zone. `HartreeFock.lean` derives it from a repulsion `U`
between two electrons on the same site: the energy per cell is `2F` up to a constant, so that `F`
is the energy per site (per electron). Here `a` stands for `t_x` and `b` for `t_z`.

## Physical assumptions
Those of `HartreeFock.lean`; the average over the zone is a probability measure `μ`.

## Main definitions
- `halfGap a b J = √(a² + (b + J)²)`
- `orderEnergy U μ a b J = J²/U - ⟨r_J + r_{-J}⟩/2`

## Main results
- `orderEnergy_neg`: `F` is even
- `exists_isMinOn_orderEnergy`: a minimizer exists, for every `U > 0`
- `exists_orderEnergy_lt_of_lt`: if `2/U < ⟨a²/(a² + b²)^{3/2}⟩` (that is `U > U_c`, with
  `1/U_c = ⟨a²/(a² + b²)^{3/2}⟩/2`, possibly infinite), then `J = 0` is not a minimum

## References
- M. Roig, A. Kreisel, Y. Yu, B. M. Andersen, D. F. Agterberg, *Minimal models for altermagnetism*,
  Phys. Rev. B **110**, 144412 (2024)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Altermagnets

open MeasureTheory Filter Real
open scoped Topology ENNReal

variable {K : Type*} [MeasurableSpace K] {μ : Measure K} {a b : K → ℝ} {U J : ℝ}

/-- `√(a² + (b + J)²)`, half the gap at the momentum `k`. -/
noncomputable def halfGap (a b : K → ℝ) (J : ℝ) (k : K) : ℝ := √(a k ^ 2 + (b k + J) ^ 2)

/-- The energy per electron `F(J) = J²/U - ⟨r_J + r_{-J}⟩/2` of the order with the exchange
field `J`, up to a constant. -/
noncomputable def orderEnergy (U : ℝ) (μ : Measure K) (a b : K → ℝ) (J : ℝ) : ℝ :=
  J ^ 2 / U - (∫ k, halfGap a b J k ∂μ + ∫ k, halfGap a b (-J) k ∂μ) / 2

/-- **`F` is even.** -/
theorem orderEnergy_neg (J : ℝ) : orderEnergy U μ a b (-J) = orderEnergy U μ a b J := by
  rw [orderEnergy, orderEnergy, neg_neg, neg_sq, add_comm (∫ k, halfGap a b (-J) k ∂μ)]

omit [MeasurableSpace K] in
private theorem abs_halfGap_sub_le (J J' : ℝ) (k : K) :
    |halfGap a b J k - halfGap a b J' k| ≤ |J - J'| := by
  have h : ∀ J : ℝ, halfGap a b J k = ‖(a k : ℂ) + (b k + J : ℝ) * Complex.I‖ := fun J =>
    (Complex.norm_add_mul_I _ _).symm
  rw [h, h]
  refine (abs_norm_sub_norm_le _ _).trans_eq ?_
  rw [add_sub_add_left_eq_sub, ← sub_mul, norm_mul, Complex.norm_I, mul_one,
    ← Complex.ofReal_sub, Complex.norm_real, norm_eq_abs, add_sub_add_left_eq_sub]

theorem integrable_halfGap [IsFiniteMeasure μ] (ha : Integrable a μ)
    (hb : Integrable b μ) (J : ℝ) : Integrable (halfGap a b J) μ := by
  refine (ha.norm.add (hb.add (integrable_const J)).norm).mono'
    (continuous_sqrt.comp_aestronglyMeasurable ((ha.1.pow 2).add
      ((hb.add (integrable_const J)).1.pow 2))) (ae_of_all _ fun k => ?_)
  simp only [Pi.add_apply]
  rw [halfGap, norm_of_nonneg (sqrt_nonneg _),
    sqrt_le_left (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  simp only [norm_eq_abs]
  nlinarith [mul_nonneg (abs_nonneg (a k)) (abs_nonneg (b k + J)), sq_abs (a k),
    sq_abs (b k + J)]

private theorem lipschitzWith_integral_halfGap [IsProbabilityMeasure μ] (ha : Integrable a μ)
    (hb : Integrable b μ) : LipschitzWith 1 fun J => ∫ k, halfGap a b J k ∂μ := by
  refine LipschitzWith.of_dist_le_mul fun J J' => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
    ← integral_sub (integrable_halfGap ha hb J) (integrable_halfGap ha hb J'), ← norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := |J - J'|)
    (ae_of_all _ fun k => ?_)).trans_eq (by rw [probReal_univ, mul_one])
  exact abs_halfGap_sub_le J J' k

theorem continuous_orderEnergy [IsProbabilityMeasure μ] (ha : Integrable a μ)
    (hb : Integrable b μ) : Continuous (orderEnergy U μ a b) := by
  have h := (lipschitzWith_integral_halfGap ha hb).continuous
  exact ((continuous_pow 2).div_const U).sub ((h.add (h.comp continuous_neg)).div_const 2)

/-- **A minimizer of `F` exists**, for every `U > 0`. -/
theorem exists_isMinOn_orderEnergy [IsProbabilityMeasure μ] (hU : 0 < U) (ha : Integrable a μ)
    (hb : Integrable b μ) : ∃ J, ∀ J', orderEnergy U μ a b J ≤ orderEnergy U μ a b J' := by
  refine (continuous_orderEnergy ha hb).exists_forall_le ?_
  set C := ∫ k, halfGap a b 0 k ∂μ
  have low : ∀ J : ℝ, ‖J‖ * (‖J‖ / U - 1) - C ≤ orderEnergy U μ a b J := by
    intro J
    have h : ∀ J' : ℝ, |J'| = |J| → ∫ k, halfGap a b J' k ∂μ ≤ C + |J| := by
      intro J' hJ
      have h := (lipschitzWith_integral_halfGap ha hb).dist_le_mul J' 0
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, sub_zero, hJ] at h
      linarith [(le_abs_self _).trans h]
    have e : ‖J‖ * (‖J‖ / U - 1) = J ^ 2 / U - |J| := by
      rw [norm_eq_abs, ← sq_abs J]
      ring
    rw [e, orderEnergy]
    linarith [h J rfl, h (-J) (abs_neg J)]
  refine tendsto_atTop_mono low (tendsto_atTop_add_const_right _ _ ?_)
  have h := tendsto_norm_cocompact_atTop (E := ℝ)
  exact h.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ _ (h.atTop_div_const hU))

/-- The second difference of `√(a² + (b + J)²)` at `J = 0`, written without the cancellation. -/
private theorem secondDifference {a b J : ℝ} (ha : a ^ 2 + b ^ 2 ≠ 0) (hJ : J ≠ 0) :
    (√(a ^ 2 + (b + J) ^ 2) + √(a ^ 2 + (b + -J) ^ 2) - 2 * √(a ^ 2 + b ^ 2)) / J ^ 2
      = 1 / (√(a ^ 2 + (b + J) ^ 2) + √(a ^ 2 + b ^ 2))
        + 1 / (√(a ^ 2 + (b + -J) ^ 2) + √(a ^ 2 + b ^ 2))
        - 8 * b ^ 2 / ((√(a ^ 2 + (b + J) ^ 2) + √(a ^ 2 + (b + -J) ^ 2))
          * (√(a ^ 2 + (b + J) ^ 2) + √(a ^ 2 + b ^ 2))
          * (√(a ^ 2 + (b + -J) ^ 2) + √(a ^ 2 + b ^ 2))) := by
  have h0 : 0 < √(a ^ 2 + b ^ 2) :=
    sqrt_pos.2 (lt_of_le_of_ne (by positivity) ha.symm)
  have sp : √(a ^ 2 + (b + J) ^ 2) ^ 2 = a ^ 2 + (b + J) ^ 2 := sq_sqrt (by positivity)
  have sm : √(a ^ 2 + (b + -J) ^ 2) ^ 2 = a ^ 2 + (b + -J) ^ 2 := sq_sqrt (by positivity)
  have s0 : √(a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := sq_sqrt (by positivity)
  set p := √(a ^ 2 + (b + J) ^ 2)
  set m := √(a ^ 2 + (b + -J) ^ 2)
  set r := √(a ^ 2 + b ^ 2)
  have hp : 0 ≤ p := sqrt_nonneg _
  have hm : 0 ≤ m := sqrt_nonneg _
  have hpm : 0 < p + m := by
    refine lt_of_le_of_ne (add_nonneg hp hm) fun h => hJ ?_
    have p0 : p = 0 := by linarith
    have m0 : m = 0 := by linarith
    rw [p0] at sp
    rw [m0] at sm
    have e1 := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1
      (sp.symm.trans (zero_pow two_ne_zero))
    have e2 := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1
      (sm.symm.trans (zero_pow two_ne_zero))
    have f1 := pow_eq_zero_iff two_ne_zero |>.1 e1.2
    have f2 := pow_eq_zero_iff two_ne_zero |>.1 e2.2
    linarith
  have dp : p - r = (2 * b * J + J ^ 2) / (p + r) := by
    rw [eq_div_iff (by positivity)]
    linear_combination sp - s0
  have dm : m - r = (-(2 * b * J) + J ^ 2) / (m + r) := by
    rw [eq_div_iff (by positivity)]
    linear_combination sm - s0
  have dpm : (m + r) - (p + r) = -(4 * b * J) / (p + m) := by
    rw [eq_div_iff hpm.ne']
    linear_combination sm - sp
  have key : p + m - 2 * r = J ^ 2 * (1 / (p + r) + 1 / (m + r))
      + 2 * b * J * (1 / (p + r) - 1 / (m + r)) := by
    rw [show p + m - 2 * r = (p - r) + (m - r) by ring, dp, dm]
    ring
  have diff : 1 / (p + r) - 1 / (m + r) = ((m + r) - (p + r)) / ((p + r) * (m + r)) := by
    rw [div_sub_div _ _ (by positivity) (by positivity), one_mul, mul_one]
  rw [key, diff, dpm]
  field_simp
  ring

private theorem tendsto_secondDifference {a b : ℝ} (ha : a ^ 2 + b ^ 2 ≠ 0) {J : ℕ → ℝ}
    (hJ : ∀ n, J n ≠ 0) (h : Tendsto J atTop (𝓝 0)) :
    Tendsto (fun n => (√(a ^ 2 + (b + J n) ^ 2) + √(a ^ 2 + (b + -J n) ^ 2)
        - 2 * √(a ^ 2 + b ^ 2)) / J n ^ 2) atTop (𝓝 (a ^ 2 / √(a ^ 2 + b ^ 2) ^ 3)) := by
  have h0 : 0 < √(a ^ 2 + b ^ 2) := sqrt_pos.2 (lt_of_le_of_ne (by positivity) ha.symm)
  have s0 : √(a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := sq_sqrt (by positivity)
  simp only [fun n => secondDifference ha (hJ n)]
  have cp : Tendsto (fun n => √(a ^ 2 + (b + J n) ^ 2)) atTop (𝓝 (√(a ^ 2 + b ^ 2))) := by
    simpa using (((h.const_add b).pow 2).const_add (a ^ 2)).sqrt
  have cm : Tendsto (fun n => √(a ^ 2 + (b + -J n) ^ 2)) atTop (𝓝 (√(a ^ 2 + b ^ 2))) := by
    simpa using (((h.neg.const_add b).pow 2).const_add (a ^ 2)).sqrt
  set r := √(a ^ 2 + b ^ 2)
  have lim := ((tendsto_const_nhds (x := (1 : ℝ))).div (cp.add_const r) (by positivity)).add
    ((tendsto_const_nhds (x := (1 : ℝ))).div (cm.add_const r) (by positivity)) |>.sub
    ((tendsto_const_nhds (x := 8 * b ^ 2)).div
      (((cp.add cm).mul (cp.add_const r)).mul (cm.add_const r)) (by positivity))
  have val : 1 / (r + r) + 1 / (r + r) - 8 * b ^ 2 / ((r + r) * (r + r) * (r + r))
      = a ^ 2 / r ^ 3 := by
    have ha2 : a ^ 2 = r ^ 2 - b ^ 2 := by linear_combination -s0
    rw [ha2]
    field_simp
    ring
  rwa [val] at lim

/-- **The state without order is unstable above `U_c`**: if `2/U < ⟨a²/(a² + b²)^{3/2}⟩`, where
the average may be infinite, then some `J` has a lower energy than `J = 0`. -/
theorem exists_orderEnergy_lt_of_lt [IsProbabilityMeasure μ] (ha : Integrable a μ)
    (hb : Integrable b μ)
    (h : ENNReal.ofReal (2 / U)
      < ∫⁻ k, ENNReal.ofReal (a k ^ 2 / √(a k ^ 2 + b k ^ 2) ^ 3) ∂μ) :
    ∃ J, orderEnergy U μ a b J < orderEnergy U μ a b 0 := by
  set J : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hJ : ∀ n, J n ≠ 0 := fun n => (Nat.one_div_pos_of_nat).ne'
  set g : ℕ → K → ℝ := fun n k =>
    (halfGap a b (J n) k + halfGap a b (-J n) k - 2 * halfGap a b 0 k) / J n ^ 2 with hg
  have gi : ∀ n, Integrable (g n) μ := fun n =>
    (((integrable_halfGap ha hb _).add (integrable_halfGap ha hb _)).sub
      ((integrable_halfGap ha hb _).const_mul 2)).div_const _
  have g0 : ∀ n k, 0 ≤ g n k := by
    intro n k
    refine div_nonneg (sub_nonneg.2 ?_) (sq_nonneg _)
    have e : ∀ J : ℝ, halfGap a b J k = ‖(a k : ℂ) + (b k + J : ℝ) * Complex.I‖ := fun J =>
      (Complex.norm_add_mul_I _ _).symm
    have hn := norm_add_le ((a k : ℂ) + (b k + J n : ℝ) * Complex.I)
      ((a k : ℂ) + (b k + -J n : ℝ) * Complex.I)
    have two : ((a k : ℂ) + (b k + J n : ℝ) * Complex.I)
        + ((a k : ℂ) + (b k + -J n : ℝ) * Complex.I)
        = 2 * ((a k : ℂ) + (b k + 0 : ℝ) * Complex.I) := by
      push_cast
      ring
    rw [two, norm_mul, Complex.norm_two] at hn
    rwa [e, e, e]
  -- Fatou's lemma
  have fatou : ∫⁻ k, ENNReal.ofReal (a k ^ 2 / √(a k ^ 2 + b k ^ 2) ^ 3) ∂μ
      ≤ liminf (fun n => ∫⁻ k, ENNReal.ofReal (g n k) ∂μ) atTop := by
    refine le_trans (lintegral_mono fun k => ?_)
      (lintegral_liminf_le' fun n => (gi n).1.aemeasurable.ennreal_ofReal)
    rcases eq_or_ne (a k ^ 2 + b k ^ 2) 0 with h0 | h0
    · simp [h0]
    · have lim := tendsto_secondDifference h0 hJ tendsto_one_div_add_atTop_nhds_zero_nat
      have e : ∀ n, g n k = (√(a k ^ 2 + (b k + J n) ^ 2) + √(a k ^ 2 + (b k + -J n) ^ 2)
          - 2 * √(a k ^ 2 + b k ^ 2)) / J n ^ 2 := fun n => by
        simp only [hg, halfGap, add_zero]
      simp only [e]
      exact (ENNReal.tendsto_ofReal lim).liminf_eq.symm.le
  obtain ⟨n, hn⟩ := (eventually_lt_of_lt_liminf (h.trans_le fatou)).exists
  rw [← ofReal_integral_eq_lintegral_ofReal (gi n) (ae_of_all _ (g0 n)),
    ENNReal.ofReal_lt_ofReal_iff'] at hn
  refine ⟨J n, ?_⟩
  have int : ∫ k, g n k ∂μ = (∫ k, halfGap a b (J n) k ∂μ + ∫ k, halfGap a b (-J n) k ∂μ
      - 2 * ∫ k, halfGap a b 0 k ∂μ) / J n ^ 2 := by
    rw [hg]
    dsimp only
    rw [integral_div, integral_sub, integral_add, integral_const_mul]
    · exact integrable_halfGap ha hb _
    · exact integrable_halfGap ha hb _
    · exact (integrable_halfGap ha hb _).add (integrable_halfGap ha hb _)
    · exact (integrable_halfGap ha hb _).const_mul 2
  have h2 := hn.1
  rw [int, lt_div_iff₀ (by positivity [hJ n])] at h2
  have e : 2 / U * J n ^ 2 = 2 * (J n ^ 2 / U) := by ring
  rw [orderEnergy, orderEnergy, neg_zero, zero_pow two_ne_zero, zero_div]
  linarith

end PhysicsMath.CondensedMatter.Altermagnets
