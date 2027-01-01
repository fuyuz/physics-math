module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PhysicsMath.CondensedMatter.Altermagnets.TwoSublattices

/-!
# Where the order of the altermagnet comes from

A repulsion `U` between two electrons on the same site, treated in the Hartree–Fock
approximation, for two electrons per cell of two sites, one of each spin at every momentum. The
state of the spin `s` at `k` is a density matrix of trace one on the two sublattices,
`(1 + n_s(k)·τ)/2` with `|n_s(k)| ≤ 1`, and the energy per cell is

`E[n] = ∑_s ⟨tr (ρ_s h)⟩ + U ∑_sites ⟨ρ↑_ii⟩ ⟨ρ↓_ii⟩`,

with `h = ε₀ + t_x τ_x + t_z τ_z` and `⟨·⟩` the average over the zone. The minimum over all such
states is `2 min_J F(J) + 2⟨ε₀⟩ + U/2`, where

`F(J) = J²/U - ⟨√(t_x² + (t_z + J)²) + √(t_x² + (t_z - J)²)⟩ / 2`.

So `F` is the energy per site (per electron), and the energy per cell is `2F` up to a constant.
The minimizing `J` is the exchange field of `TwoSublattices.lean`: the state has the sublattice
magnetizations `∓2J/U` of the two sites, and the lowest band of `h ± J τ_z` is filled.

## Physical assumptions
Inputs: the Hubbard repulsion on a site; the **Hartree–Fock approximation**, which here means
that the energy is minimized over Slater determinants of a collinear state, in which
`⟨n↑ n↓⟩ = ⟨n↑⟩⟨n↓⟩`, translation invariant with a cell of two sites, with one electron of each
spin at each momentum. The average over the zone is a probability measure `μ`. No other order is
compared (ferromagnetic order with a metal, larger cells, spirals).

## Main definitions
- `orderEnergy U μ a b J = J²/U - ⟨r_J + r_{-J}⟩/2` with `r_J = √(a² + (b + J)²)`
- `densityMatrix`, `IsOneBodyState`, `hfEnergy`

## Main results
- `orderEnergy_neg`: `F` is even
- `exists_isMinOn_orderEnergy`: a minimizer exists, for every `U > 0`
- `exists_orderEnergy_lt_of_lt`: if `2/U < ⟨a²/(a² + b²)^{3/2}⟩` (that is `U > U_c`, with
  `1/U_c = ⟨a²/(a² + b²)^{3/2}⟩/2`, possibly infinite), then `J = 0` is not a minimum
- `isLeast_hfEnergy`: **the Hartree–Fock ground state energy is `2 min F + 2⟨ε₀⟩ + U/2`**, if a
  symmetry `R` of the zone has `a ∘ R = a`, `b ∘ R = -b`
- `exists_hfEnergy_eq`: the state that attains it, and its sublattice magnetization

## References
- M. Roig, A. Kreisel, Y. Yu, B. M. Andersen, D. F. Agterberg, Phys. Rev. B **110**, 144412
  (2024)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Altermagnets

open Matrix MeasureTheory Filter Real
open PhysicsMath.Mathematics
open scoped Topology ENNReal

variable {K : Type*} [MeasurableSpace K] {μ : Measure K} {ε₀ a b : K → ℝ} {U J : ℝ}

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

private theorem integrable_halfGap [IsFiniteMeasure μ] (ha : Integrable a μ)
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

/-! ### The Hartree–Fock energy -/

/-- The density matrix `(1 + n·τ)/2` of one electron on the two sublattices. -/
noncomputable def densityMatrix (n : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 : ℂ)⁻¹ • (1 + sigmaDot n)

/-- A collinear one-body state: at each momentum and for each spin (`0` up, `1` down) a density
matrix of trace one, given by a vector of length at most one. -/
structure IsOneBodyState (μ : Measure K) (n : Fin 2 → K → Fin 3 → ℝ) : Prop where
  /-- The state depends measurably on the momentum. -/
  measurable : ∀ s i, AEStronglyMeasurable (fun k => n s k i) μ
  /-- The density matrix is positive. -/
  sum_sq_le : ∀ s k, ∑ i, n s k i ^ 2 ≤ 1

/-- The **Hartree–Fock energy** per cell: the kinetic energy of both spins and the repulsion `U`
between the mean densities of the two spins on each of the two sites. -/
noncomputable def hfEnergy (U : ℝ) (μ : Measure K) (ε₀ a b : K → ℝ)
    (n : Fin 2 → K → Fin 3 → ℝ) : ℝ :=
  ∑ s, ∫ k, (densityMatrix (n s k) * sublatticeBlock (ε₀ k) (a k) (b k) 0).trace.re ∂μ
    + U * ∑ i, (∫ k, (densityMatrix (n 0 k) i i).re ∂μ)
      * ∫ k, (densityMatrix (n 1 k) i i).re ∂μ

private theorem re_trace_densityMatrix_mul (n : Fin 3 → ℝ) (e a b : ℝ) :
    (densityMatrix n * sublatticeBlock e a b 0).trace.re = e + (a * n 0 + b * n 2) := by
  rw [densityMatrix, sublatticeBlock_eq_of, sigmaDot_eq_of]
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Complex.add_re,
    Complex.mul_re]
  ring

private theorem re_densityMatrix_diag (n : Fin 3 → ℝ) (i : Fin 2) :
    (densityMatrix n i i).re = (1 + (if i = 0 then n 2 else -n 2)) / 2 := by
  rw [densityMatrix, sigmaDot_eq_of]
  fin_cases i <;> simp [Complex.mul_re] <;> ring

private theorem abs_component_le {n : Fin 3 → ℝ} (h : ∑ i, n i ^ 2 ≤ 1) (i : Fin 3) :
    |n i| ≤ 1 :=
  (sq_le_one_iff_abs_le_one _).1
    ((Finset.single_le_sum (fun j _ => sq_nonneg (n j)) (Finset.mem_univ i)).trans h)

variable {n : Fin 2 → K → Fin 3 → ℝ}

private theorem IsOneBodyState.integrable_mul (hn : IsOneBodyState μ n) {f : K → ℝ}
    (hf : Integrable f μ) (s : Fin 2) (i : Fin 3) : Integrable (fun k => f k * n s k i) μ :=
  hf.mul_bdd (c := 1) (hn.measurable s i)
    (ae_of_all _ fun k => abs_component_le (hn.sum_sq_le s k) i)

/-- The energy in terms of the moments `⟨n_z⟩` of the two spins. -/
private theorem hfEnergy_eq [IsProbabilityMeasure μ] (hn : IsOneBodyState μ n)
    (he : Integrable ε₀ μ) (ha : Integrable a μ) (hb : Integrable b μ) :
    hfEnergy U μ ε₀ a b n = 2 * ∫ k, ε₀ k ∂μ
      + (∫ k, (a k * n 0 k 0 + b k * n 0 k 2) ∂μ + ∫ k, (a k * n 1 k 0 + b k * n 1 k 2) ∂μ)
      + U / 2 + U / 2 * ((∫ k, n 0 k 2 ∂μ) * ∫ k, n 1 k 2 ∂μ) := by
  have kin : ∀ s, ∫ k, (densityMatrix (n s k) * sublatticeBlock (ε₀ k) (a k) (b k) 0).trace.re ∂μ
      = ∫ k, ε₀ k ∂μ + ∫ k, (a k * n s k 0 + b k * n s k 2) ∂μ := by
    intro s
    simp only [re_trace_densityMatrix_mul]
    exact integral_add he ((hn.integrable_mul ha s 0).add (hn.integrable_mul hb s 2))
  have hz : ∀ s, Integrable (fun k => n s k 2) μ := fun s => by
    simpa using hn.integrable_mul (integrable_const (1 : ℝ)) s 2
  have dens : ∀ s (i : Fin 2), ∫ k, (densityMatrix (n s k) i i).re ∂μ
      = (1 + (if i = 0 then ∫ k, n s k 2 ∂μ else -∫ k, n s k 2 ∂μ)) / 2 := by
    intro s i
    simp only [re_densityMatrix_diag]
    rw [integral_div]
    split_ifs
    · rw [integral_add (integrable_const _) (hz s), integral_const, probReal_univ, one_smul]
    · rw [integral_add (g := fun k => -n s k 2) (integrable_const _) (hz s).neg, integral_neg,
        integral_const, probReal_univ, one_smul]
  rw [hfEnergy]
  simp only [Fin.sum_univ_two, kin, dens, ↓reduceIte, one_ne_zero]
  ring

omit [MeasurableSpace K] in
private theorem neg_halfGap_le {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1) (J : ℝ) (k : K) :
    -halfGap a b J k ≤ a k * x + (b k + J) * z := by
  refine neg_le_of_abs_le (abs_le_sqrt ?_)
  have h' : x ^ 2 + z ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
  nlinarith [sq_nonneg (a k * z - (b k + J) * x),
    mul_le_mul_of_nonneg_left h' (add_nonneg (sq_nonneg (a k)) (sq_nonneg (b k + J)))]

/-- The variational bound: the energy of the field `J` in a given state. -/
private theorem neg_integral_halfGap_le [IsProbabilityMeasure μ] (hn : IsOneBodyState μ n)
    (ha : Integrable a μ) (hb : Integrable b μ) (s : Fin 2) (J : ℝ) :
    -∫ k, halfGap a b J k ∂μ
      ≤ ∫ k, (a k * n s k 0 + b k * n s k 2) ∂μ + J * ∫ k, n s k 2 ∂μ := by
  have hz : Integrable (fun k => J * n s k 2) μ := by
    simpa using hn.integrable_mul (integrable_const J) s 2
  have hx : Integrable (fun k => a k * n s k 0 + b k * n s k 2) μ :=
    (hn.integrable_mul ha s 0).add (hn.integrable_mul hb s 2)
  rw [← integral_neg, ← integral_const_mul, ← integral_add hx hz]
  refine integral_mono (integrable_halfGap ha hb J).neg (hx.add hz) fun k => ?_
  have h := hn.sum_sq_le s k
  rw [Fin.sum_univ_three] at h
  refine (neg_halfGap_le (a := a) (b := b) h J k).trans_eq ?_
  ring

/-- **Lower bound**: every one-body state has at least the energy `2 F(J) + 2⟨ε₀⟩ + U/2` for
some `J`. -/
theorem le_hfEnergy [IsProbabilityMeasure μ] (hU : 0 < U) (hn : IsOneBodyState μ n)
    (he : Integrable ε₀ μ) (ha : Integrable a μ) (hb : Integrable b μ) :
    2 * orderEnergy U μ a b (U * (∫ k, n 1 k 2 ∂μ - ∫ k, n 0 k 2 ∂μ) / 4)
      + 2 * ∫ k, ε₀ k ∂μ + U / 2 ≤ hfEnergy U μ ε₀ a b n := by
  set m₀ := ∫ k, n 0 k 2 ∂μ with hm₀
  set m₁ := ∫ k, n 1 k 2 ∂μ with hm₁
  set J := U * (m₁ - m₀) / 4 with hJ
  have h0 := neg_integral_halfGap_le hn ha hb 0 J
  have h1 := neg_integral_halfGap_le hn ha hb 1 (-J)
  rw [hfEnergy_eq hn he ha hb, orderEnergy, ← hm₀, ← hm₁]
  rw [← hm₀] at h0
  rw [← hm₁] at h1
  have e : 2 * (J ^ 2 / U) + J * m₀ - J * m₁ + U / 8 * (m₀ + m₁) ^ 2 = U / 2 * (m₀ * m₁) := by
    rw [hJ]
    field_simp
    ring
  linarith [mul_nonneg (div_nonneg hU.le (by norm_num : (0 : ℝ) ≤ 8)) (sq_nonneg (m₀ + m₁))]

/-- The state in which the lower band of `h + s J τ_z` is filled for the spin `s`. -/
noncomputable def filledState (a b : K → ℝ) (J : ℝ) (s : Fin 2) (k : K) : Fin 3 → ℝ :=
  ![-a k / halfGap a b (if s = 0 then J else -J) k, 0,
    -(b k + if s = 0 then J else -J) / halfGap a b (if s = 0 then J else -J) k]

private theorem isOneBodyState_filledState (ha : Integrable a μ) (hb : Integrable b μ)
    [IsFiniteMeasure μ] (J : ℝ) : IsOneBodyState μ (filledState a b J) := by
  constructor
  · intro s i
    have hr := (integrable_halfGap ha hb (if s = 0 then J else -J)).1.aemeasurable
    fin_cases i
    · exact (ha.1.aemeasurable.neg.div hr).aestronglyMeasurable
    · exact aestronglyMeasurable_const
    · exact ((hb.1.aemeasurable.add_const _).neg.div hr).aestronglyMeasurable
  · intro s k
    rw [Fin.sum_univ_three]
    simp only [filledState, cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons]
    rw [zero_pow two_ne_zero, add_zero, div_pow, div_pow, neg_sq, neg_sq, ← add_div, halfGap,
      sq_sqrt (by positivity)]
    exact div_self_le_one _

omit [MeasurableSpace K] in
private theorem filledState_energy (x y : ℝ) :
    x * (-x / √(x ^ 2 + y ^ 2)) + y * (-y / √(x ^ 2 + y ^ 2)) = -√(x ^ 2 + y ^ 2) := by
  have e : x * (-x / √(x ^ 2 + y ^ 2)) + y * (-y / √(x ^ 2 + y ^ 2))
      = -((x ^ 2 + y ^ 2) / √(x ^ 2 + y ^ 2)) := by ring
  rw [e, div_sqrt]

/-- **The minimum is attained**: for a minimizer `J` of `F` the filled lower bands of
`h ± J τ_z` have the energy `2 F(J) + 2⟨ε₀⟩ + U/2`, and the difference of the moments of the two
spins between the sublattices is `⟨n↑_z⟩ - ⟨n↓_z⟩ = -4J/U`, with `⟨n↓_z⟩ = -⟨n↑_z⟩`. Here `R`
is a symmetry of the zone that exchanges the sublattices. -/
theorem exists_hfEnergy_eq [IsProbabilityMeasure μ] (hU : 0 < U) (he : Integrable ε₀ μ)
    (ha : Integrable a μ) (hb : Integrable b μ) (R : K ≃ᵐ K) (hR : MeasurePreserving R μ μ)
    (hRa : ∀ k, a (R k) = a k) (hRb : ∀ k, b (R k) = -b k)
    (hJ : ∀ J', orderEnergy U μ a b J ≤ orderEnergy U μ a b J') :
    ∃ n, IsOneBodyState μ n
      ∧ hfEnergy U μ ε₀ a b n = 2 * orderEnergy U μ a b J + 2 * ∫ k, ε₀ k ∂μ + U / 2
      ∧ ∫ k, n 0 k 2 ∂μ = -(2 * J / U) ∧ ∫ k, n 1 k 2 ∂μ = 2 * J / U := by
  set n := filledState a b J with hn'
  have hn : IsOneBodyState μ n := isOneBodyState_filledState ha hb J
  set m := ∫ k, n 0 k 2 ∂μ with hm
  -- the symmetry: the two spins have opposite moments
  have hm1 : ∫ k, n 1 k 2 ∂μ = -m := by
    have h : ∀ k, n 0 (R k) 2 = -n 1 k 2 := by
      intro k
      have hr : halfGap a b J (R k) = halfGap a b (-J) k := by
        rw [halfGap, halfGap, hRa, hRb]
        ring_nf
      simp only [hn', filledState, cons_val_two, tail_cons, head_cons, ↓reduceIte, one_ne_zero,
        hr, hRb]
      ring
    have i := hR.integral_comp' (f := R) fun k => n 0 k 2
    simp only [h, integral_neg] at i
    rw [hm, ← i, neg_neg]
  set S := ∫ k, (a k * n 0 k 0 + b k * n 0 k 2) ∂μ + ∫ k, (a k * n 1 k 0 + b k * n 1 k 2) ∂μ
    with hS
  set P := ∫ k, halfGap a b J k ∂μ + ∫ k, halfGap a b (-J) k ∂μ with hP
  -- in this state the bound of the field `J` is reached
  have at_J : ∀ s : Fin 2, ∫ k, (a k * n s k 0 + b k * n s k 2) ∂μ
      + (if s = 0 then J else -J) * ∫ k, n s k 2 ∂μ
      = -∫ k, halfGap a b (if s = 0 then J else -J) k ∂μ := by
    intro s
    have hz : Integrable (fun k => (if s = 0 then J else -J) * n s k 2) μ := by
      simpa using hn.integrable_mul (integrable_const (if s = 0 then J else -J)) s 2
    have hx : Integrable (fun k => a k * n s k 0 + b k * n s k 2) μ :=
      (hn.integrable_mul ha s 0).add (hn.integrable_mul hb s 2)
    rw [← integral_const_mul, ← integral_add hx hz, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    have e := filledState_energy (a k) (b k + if s = 0 then J else -J)
    simp only [hn', filledState, cons_val_zero, cons_val_two, tail_cons, head_cons, halfGap]
    rw [← e]
    ring
  have hSP : S + 2 * J * m = -P := by
    have h0 := at_J 0
    have h1 := at_J 1
    simp only [↓reduceIte, one_ne_zero, hm1, ← hm] at h0 h1
    linear_combination h0 + h1
  -- `J` is stationary
  have stat : J = -(U * m / 2) := by
    have h0 := neg_integral_halfGap_le hn ha hb 0 (-(U * m / 2))
    have h1 := neg_integral_halfGap_le hn ha hb 1 (-(-(U * m / 2)))
    rw [hm1] at h1
    rw [← hm] at h0
    have hF := hJ (-(U * m / 2))
    rw [orderEnergy, orderEnergy, ← hP] at hF
    have sq0 : (J + U * m / 2) ^ 2 / U ≤ 0 := by
      have e : (J + U * m / 2) ^ 2 / U
          = J ^ 2 / U - (-(U * m / 2)) ^ 2 / U + J * m + U * m ^ 2 / 2 := by
        field_simp
        ring
      rw [e]
      linarith
    rw [div_le_iff₀ hU, zero_mul] at sq0
    have := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm sq0 (sq_nonneg _))
    linarith
  have hm0 : m = -(2 * J / U) := by
    rw [stat]
    field_simp
  refine ⟨n, hn, ?_, hm0, by rw [hm1, hm0, neg_neg]⟩
  rw [hfEnergy_eq hn he ha hb, ← hS, ← hm, hm1, orderEnergy, ← hP]
  have hS' : S = -P - 2 * J * m := by linear_combination hSP
  rw [hS', hm0]
  field_simp
  ring

/-- **The Hartree–Fock ground state energy** per cell is `2 F(J) + 2⟨ε₀⟩ + U/2` with a minimizer
`J` of `F`. -/
theorem isLeast_hfEnergy [IsProbabilityMeasure μ] (hU : 0 < U) (he : Integrable ε₀ μ)
    (ha : Integrable a μ) (hb : Integrable b μ) (R : K ≃ᵐ K) (hR : MeasurePreserving R μ μ)
    (hRa : ∀ k, a (R k) = a k) (hRb : ∀ k, b (R k) = -b k)
    (hJ : ∀ J', orderEnergy U μ a b J ≤ orderEnergy U μ a b J') :
    IsLeast (hfEnergy U μ ε₀ a b '' {n | IsOneBodyState μ n})
      (2 * orderEnergy U μ a b J + 2 * ∫ k, ε₀ k ∂μ + U / 2) := by
  constructor
  · obtain ⟨n, hn, h, -⟩ := exists_hfEnergy_eq hU he ha hb R hR hRa hRb hJ
    exact ⟨n, hn, h⟩
  · rintro _ ⟨n, hn, rfl⟩
    refine le_trans ?_ (le_hfEnergy hU hn he ha hb)
    gcongr
    exact hJ _

end PhysicsMath.CondensedMatter.Altermagnets
