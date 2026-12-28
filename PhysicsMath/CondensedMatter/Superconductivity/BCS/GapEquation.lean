module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import PhysicsMath.Mathematics.Tanhc

/-!
# The gap equation

The mean-field free energy of the pairing Hamiltonian at the temperature `T` depends on `Δ` only
through `x = |Δ|²`:

`F(x) = x/G + ∑ (ξ_k - 2T log (2 cosh (E_k / 2T)))`, `E_k = √(ξ_k² + x)`.

(`Diagonalization.lean` and `FreeEnergy.lean` derive this from the Hamiltonian.) Its derivative is
`F'(x) = 1/G - (1/2) ∑ tanh (E_k/2T) / E_k`, so it is stationary where the **gap equation**
`1 = (G/2) ∑ tanh (E_k/2T) / E_k` holds. `F` is strictly convex, and it has exactly one minimum on
`x ≥ 0`.

## Physical assumptions
None beyond those of `MeanField.lean`: these are theorems about the function `F`. To read its
minimum as the order parameter of the equilibrium state is the mean-field approximation, which is
not proved to be exact. `k_B = 1`.

## Main definitions
- `pairKernel T E = tanh (E/2T) / E`, with the value `1/2T` at `E = 0`
- `pairSum ξ T x = ∑ tanh (E_k/2T) / E_k`
- `bcsFreeEnergy ξ G T x`
- `gapSq ξ G T`: the value of `|Δ|²` at the minimum

## Main results
- `bcsFreeEnergy_eq`: the expression with `cosh`
- `hasDerivAt_bcsFreeEnergy`, `strictConvexOn_bcsFreeEnergy`
- `fderiv_bcsFreeEnergy_norm_sq_eq_zero_iff`: `Δ ≠ 0` is stationary exactly if the gap equation
  holds
- `bcsFreeEnergy_gapSq_lt`: the minimum is unique

## References
- J. Bardeen, L. N. Cooper, J. R. Schrieffer, *Theory of superconductivity*, Phys. Rev. **108**
  (1957) 1175
- M. Tinkham, *Introduction to Superconductivity*, ch. 3
-/

@[expose] public section

open Real Set PhysicsMath.Mathematics

namespace PhysicsMath.CondensedMatter.Superconductivity.BCS

variable {ι : Type*} [Fintype ι] {ξ : ι → ℝ} {G T E x y : ℝ}

/-! ### The kernel `tanh (E/2T) / E` -/

/-- `tanh (E/2T) / E`, continued by `1/2T` at `E = 0`. -/
noncomputable def pairKernel (T E : ℝ) : ℝ := tanhc (E / (2 * T)) / (2 * T)

theorem pairKernel_of_ne_zero (hE : E ≠ 0) (T : ℝ) : pairKernel T E = tanh (E / (2 * T)) / E := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp [pairKernel]
  rw [pairKernel, tanhc_of_ne_zero (div_ne_zero hE (mul_ne_zero two_ne_zero hT))]
  field_simp

@[simp] theorem pairKernel_zero (T : ℝ) : pairKernel T 0 = 1 / (2 * T) := by
  rw [pairKernel, zero_div, tanhc_zero]

theorem mul_pairKernel (T E : ℝ) : E * pairKernel T E = tanh (E / (2 * T)) := by
  rcases eq_or_ne E 0 with rfl | hE
  · simp
  · rw [pairKernel_of_ne_zero hE, mul_div_cancel₀ _ hE]

theorem pairKernel_abs (hT : 0 < T) (E : ℝ) : pairKernel T |E| = pairKernel T E := by
  rw [pairKernel, pairKernel, ← tanhc_abs (E / (2 * T)), abs_div,
    abs_of_pos (mul_pos two_pos hT)]

theorem pairKernel_pos (hT : 0 < T) (E : ℝ) : 0 < pairKernel T E :=
  div_pos (tanhc_pos _) (mul_pos two_pos hT)

theorem pairKernel_le (hT : 0 < T) (E : ℝ) : pairKernel T E ≤ 1 / (2 * T) :=
  div_le_div_of_nonneg_right (tanhc_le_one _) (mul_pos two_pos hT).le

/-- `tanh (E/2T) / E < 1/E`. -/
theorem pairKernel_lt_inv (T : ℝ) (hE : 0 < E) : pairKernel T E < 1 / E := by
  rw [pairKernel_of_ne_zero hE.ne']
  exact div_lt_div_of_pos_right (tanh_lt_one _) hE

/-- The kernel decreases with the energy. -/
theorem strictAntiOn_pairKernel (hT : 0 < T) : StrictAntiOn (pairKernel T) (Ici 0) := by
  intro a (ha : 0 ≤ a) b (hb : 0 ≤ b) hab
  have h2 : 0 < 2 * T := mul_pos two_pos hT
  exact div_lt_div_of_pos_right (strictAntiOn_tanhc (div_nonneg ha h2.le) (div_nonneg hb h2.le)
    (div_lt_div_of_pos_right hab h2)) h2

theorem continuous_pairKernel (T : ℝ) : Continuous (pairKernel T) :=
  (continuous_tanhc.comp (continuous_id.div_const _)).div_const _

/-! ### The sum over the pairs -/

/-- `∑ tanh (E_k/2T) / E_k` with `E_k = √(ξ_k² + x)`, where `x = |Δ|²`. -/
noncomputable def pairSum (ξ : ι → ℝ) (T x : ℝ) : ℝ := ∑ k, pairKernel T √(ξ k ^ 2 + x)

theorem continuous_pairSum (ξ : ι → ℝ) (T : ℝ) : Continuous (pairSum ξ T) :=
  continuous_finsetSum _ fun _ _ => (continuous_pairKernel T).comp
    (continuous_const.add continuous_id).sqrt

theorem pairSum_nonneg (hT : 0 < T) (ξ : ι → ℝ) (x : ℝ) : 0 ≤ pairSum ξ T x :=
  Finset.sum_nonneg fun _ _ => (pairKernel_pos hT _).le

theorem antitoneOn_pairSum (hT : 0 < T) (ξ : ι → ℝ) : AntitoneOn (pairSum ξ T) (Ici 0) := by
  intro a (ha : 0 ≤ a) b (hb : 0 ≤ b) hab
  refine Finset.sum_le_sum fun k _ => ?_
  exact (strictAntiOn_pairKernel hT).antitoneOn (sqrt_nonneg _) (sqrt_nonneg _)
    (sqrt_le_sqrt (by linarith))

theorem strictAntiOn_pairSum [Nonempty ι] (hT : 0 < T) (ξ : ι → ℝ) :
    StrictAntiOn (pairSum ξ T) (Ici 0) := by
  intro a (ha : 0 ≤ a) b (hb : 0 ≤ b) hab
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ => ?_
  exact strictAntiOn_pairKernel hT (sqrt_nonneg _) (sqrt_nonneg _)
    (sqrt_lt_sqrt (add_nonneg (sq_nonneg _) ha) (by linarith))

/-- For large `|Δ|` the sum is small: `∑ tanh (E_k/2T) / E_k ≤ n / |Δ|`. -/
theorem pairSum_le_card_div (T : ℝ) (ξ : ι → ℝ) (hx : 0 < x) :
    pairSum ξ T x ≤ Fintype.card ι / √x := by
  have h : ∀ k, pairKernel T √(ξ k ^ 2 + x) ≤ 1 / √x := fun k => by
    have hs : 0 < √x := sqrt_pos.2 hx
    have hle : √x ≤ √(ξ k ^ 2 + x) := sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    exact (pairKernel_lt_inv T (hs.trans_le hle)).le.trans (one_div_le_one_div_of_le hs hle)
  refine (Finset.sum_le_sum fun k _ => h k).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]

/-! ### The free energy -/

/-- The **mean-field free energy** as a function of `x = |Δ|²`. It is written with the analytic
function `logCoshSqrt`, see `bcsFreeEnergy_eq` for the usual form. -/
noncomputable def bcsFreeEnergy (ξ : ι → ℝ) (G T x : ℝ) : ℝ :=
  x / G + ∑ k, (ξ k - 2 * T * (log 2 + logCoshSqrt ((ξ k ^ 2 + x) / (4 * T ^ 2))))

/-- `F = |Δ|²/G + ∑ (ξ_k - 2T log (2 cosh (E_k/2T)))`. -/
theorem bcsFreeEnergy_eq (T : ℝ) (ξ : ι → ℝ) (G : ℝ) (hx : 0 ≤ x) :
    bcsFreeEnergy ξ G T x
      = x / G + ∑ k, (ξ k - 2 * T * log (2 * cosh (√(ξ k ^ 2 + x) / (2 * T)))) := by
  rw [bcsFreeEnergy]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : (ξ k ^ 2 + x) / (4 * T ^ 2) = (√(ξ k ^ 2 + x) / (2 * T)) ^ 2 := by
    rw [div_pow, sq_sqrt (add_nonneg (sq_nonneg _) hx)]
    ring
  rw [h, logCoshSqrt_sq, log_mul two_ne_zero (cosh_pos _).ne']

/-- **`F'(x) = 1/G - (1/2) ∑ tanh (E_k/2T) / E_k`.** -/
theorem hasDerivAt_bcsFreeEnergy (hT : 0 < T) (ξ : ι → ℝ) (G : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (bcsFreeEnergy ξ G T) (1 / G - pairSum ξ T x / 2) x := by
  have h : ∀ k, HasDerivAt
      (fun x => ξ k - 2 * T * (log 2 + logCoshSqrt ((ξ k ^ 2 + x) / (4 * T ^ 2))))
      (-(pairKernel T √(ξ k ^ 2 + x) / 2)) x := by
    intro k
    have hy : 0 ≤ (ξ k ^ 2 + x) / (4 * T ^ 2) := by positivity
    have hin : HasDerivAt (fun x => (ξ k ^ 2 + x) / (4 * T ^ 2)) (1 / (4 * T ^ 2)) x :=
      ((hasDerivAt_id x).const_add _).div_const _
    have hs : √((ξ k ^ 2 + x) / (4 * T ^ 2)) = √(ξ k ^ 2 + x) / (2 * T) := by
      have h4 : (4 : ℝ) * T ^ 2 = (2 * T) ^ 2 := by ring
      rw [h4, sqrt_div' _ (sq_nonneg _), sqrt_sq (by positivity)]
    have := ((((hasDerivAt_logCoshSqrt hy).comp x hin).const_add (log 2)).const_mul
      (2 * T)).const_sub (ξ k)
    refine this.congr_deriv ?_
    rw [hs, pairKernel]
    field_simp
    ring
  have hsum := ((hasDerivAt_id x).div_const G).fun_add
    (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => h k)
  refine hsum.congr_deriv ?_
  rw [pairSum, Finset.sum_neg_distrib, ← Finset.sum_div, ← sub_eq_add_neg]

theorem continuousOn_bcsFreeEnergy (hT : 0 < T) (ξ : ι → ℝ) (G : ℝ) :
    ContinuousOn (bcsFreeEnergy ξ G T) (Ici 0) := fun _ hx =>
  (hasDerivAt_bcsFreeEnergy hT ξ G hx).continuousAt.continuousWithinAt

/-- **`F` is a strictly convex function of `|Δ|²`.** -/
theorem strictConvexOn_bcsFreeEnergy [Nonempty ι] (hT : 0 < T) (ξ : ι → ℝ) (G : ℝ) :
    StrictConvexOn ℝ (Ici 0) (bcsFreeEnergy ξ G T) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0)
    (continuousOn_bcsFreeEnergy hT ξ G) ?_
  rw [interior_Ici]
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  rw [(hasDerivAt_bcsFreeEnergy hT ξ G ha.le).deriv,
    (hasDerivAt_bcsFreeEnergy hT ξ G hb.le).deriv]
  have := strictAntiOn_pairSum hT ξ ha.le hb.le hab
  linarith

/-- The derivative of `F` vanishes exactly where the **gap equation** holds. -/
theorem deriv_bcsFreeEnergy_eq_zero_iff (hT : 0 < T) (hG : G ≠ 0) (hx : 0 ≤ x) :
    deriv (bcsFreeEnergy ξ G T) x = 0 ↔ G / 2 * pairSum ξ T x = 1 := by
  rw [(hasDerivAt_bcsFreeEnergy hT ξ G hx).deriv]
  have h : G / 2 * pairSum ξ T x - 1 = -G * (1 / G - pairSum ξ T x / 2) := by
    field_simp
    ring
  rw [← sub_eq_zero (b := (1 : ℝ)), h, mul_eq_zero, or_iff_right (neg_ne_zero.2 hG)]

/-- **A nonzero `Δ` is a stationary point of the free energy exactly if the gap equation holds.** -/
theorem fderiv_bcsFreeEnergy_norm_sq_eq_zero_iff (hT : 0 < T) (hG : G ≠ 0) {Δ : ℂ}
    (hΔ : Δ ≠ 0) :
    fderiv ℝ (fun z : ℂ => bcsFreeEnergy ξ G T (‖z‖ ^ 2)) Δ = 0
      ↔ G / 2 * pairSum ξ T (‖Δ‖ ^ 2) = 1 := by
  have h := (hasDerivAt_bcsFreeEnergy hT ξ G (sq_nonneg ‖Δ‖)).comp_hasFDerivAt Δ
    (hasStrictFDerivAt_norm_sq Δ).hasFDerivAt
  change HasFDerivAt (fun z : ℂ => bcsFreeEnergy ξ G T (‖z‖ ^ 2)) _ Δ at h
  have h2 : (2 • innerSL ℝ Δ : ℂ →L[ℝ] ℝ) ≠ 0 := by
    intro h0
    have := DFunLike.congr_fun h0 Δ
    rw [_root_.smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, _root_.zero_apply,
      nsmul_eq_mul, mul_eq_zero] at this
    exact this.elim (by norm_num) (by simpa using hΔ)
  rw [h.fderiv, smul_eq_zero, or_iff_left h2, ← deriv_bcsFreeEnergy_eq_zero_iff hT hG
    (sq_nonneg _), (hasDerivAt_bcsFreeEnergy hT ξ G (sq_nonneg ‖Δ‖)).deriv]

/-! ### The minimum -/

open Classical in
/-- The value of `|Δ|²` at the minimum of the free energy: the positive solution of the gap
equation if there is one, and `0` otherwise. -/
noncomputable def gapSq (ξ : ι → ℝ) (G T : ℝ) : ℝ :=
  if h : ∃ x, 0 < x ∧ G / 2 * pairSum ξ T x = 1 then h.choose else 0

theorem gapSq_nonneg (ξ : ι → ℝ) (G T : ℝ) : 0 ≤ gapSq ξ G T := by
  rw [gapSq]
  split_ifs with h
  · exact h.choose_spec.1.le
  · exact le_rfl

/-- There is a positive solution of the gap equation exactly if `(G/2) ∑ tanh (ξ_k/2T)/ξ_k > 1`. -/
theorem exists_gap_equation_iff (hT : 0 < T) (hG : 0 < G) :
    (∃ x, 0 < x ∧ G / 2 * pairSum ξ T x = 1) ↔ 1 < G / 2 * pairSum ξ T 0 := by
  constructor
  · rintro ⟨x, hx, h⟩
    have : Nonempty ι := by
      by_contra hn
      rw [not_nonempty_iff] at hn
      simp [pairSum] at h
    rw [← h]
    exact mul_lt_mul_of_pos_left (strictAntiOn_pairSum hT ξ self_mem_Ici hx.le hx)
      (half_pos hG)
  · intro h
    -- at `x = (G n)²` the left side is at most `1/2`
    have hcard : 0 < (Fintype.card ι : ℝ) := by
      rw [Nat.cast_pos]
      by_contra hn
      have : IsEmpty ι := Fintype.card_eq_zero_iff.1 (by omega)
      simp [pairSum] at h
      linarith
    have hX : 0 < (G * Fintype.card ι) ^ 2 := by positivity
    have hle : G / 2 * pairSum ξ T ((G * Fintype.card ι) ^ 2) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left (pairSum_le_card_div T ξ hX) (half_pos hG).le).trans ?_
      have he : G / 2 * (Fintype.card ι / √((G * Fintype.card ι) ^ 2)) = 1 / 2 := by
        rw [sqrt_sq (mul_pos hG hcard).le]
        field_simp
      linarith
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hX.le
      ((continuous_pairSum ξ T).const_mul (G / 2)).continuousOn ⟨hle, h.le⟩
    refine ⟨x, lt_of_le_of_ne hx.1 fun h0 => h.ne' ?_, hfx⟩
    rw [h0]
    exact hfx

/-- Below the threshold the minimum is at `Δ = 0`. -/
theorem gapSq_eq_zero (hT : 0 < T) (hG : 0 < G) (h : G / 2 * pairSum ξ T 0 ≤ 1) :
    gapSq ξ G T = 0 := by
  rw [gapSq, dite_eq_right]
  rw [exists_gap_equation_iff hT hG]
  exact h.not_gt

/-- Above the threshold `gapSq` is positive and solves the gap equation. -/
theorem gapSq_spec (hT : 0 < T) (hG : 0 < G) (h : 1 < G / 2 * pairSum ξ T 0) :
    0 < gapSq ξ G T ∧ G / 2 * pairSum ξ T (gapSq ξ G T) = 1 := by
  have he := (exists_gap_equation_iff hT hG).2 h
  rw [gapSq, dite_eq_left he]
  exact he.choose_spec

theorem gapSq_pos_iff (hT : 0 < T) (hG : 0 < G) :
    0 < gapSq ξ G T ↔ 1 < G / 2 * pairSum ξ T 0 := by
  refine ⟨fun h => ?_, fun h => (gapSq_spec hT hG h).1⟩
  by_contra h'
  rw [gapSq_eq_zero hT hG (not_lt.1 h')] at h
  exact lt_irrefl 0 h

/-- `|Δ|² < gapSq` exactly if the left side of the gap equation is larger than `1`. -/
theorem lt_gapSq_iff (hT : 0 < T) (hG : 0 < G) (hx : 0 ≤ x) :
    x < gapSq ξ G T ↔ 1 < G / 2 * pairSum ξ T x := by
  have hanti : AntitoneOn (fun x => G / 2 * pairSum ξ T x) (Ici 0) := fun a ha b hb hab =>
    mul_le_mul_of_nonneg_left (antitoneOn_pairSum hT ξ ha hb hab) (half_pos hG).le
  rcases lt_or_ge 1 (G / 2 * pairSum ξ T 0) with h | h
  · obtain ⟨hpos, heq⟩ := gapSq_spec hT hG h
    have : Nonempty ι := by
      by_contra hn
      rw [not_nonempty_iff] at hn
      simp [pairSum] at heq
    have hs : StrictAntiOn (fun x => G / 2 * pairSum ξ T x) (Ici 0) := fun a ha b hb hab =>
      mul_lt_mul_of_pos_left (strictAntiOn_pairSum hT ξ ha hb hab) (half_pos hG)
    rw [← hs.lt_iff_gt hpos.le hx, heq]
  · rw [gapSq_eq_zero hT hG h]
    exact iff_of_false hx.not_gt ((hanti self_mem_Ici hx hx).trans h).not_gt

theorem gapSq_lt_iff (hT : 0 < T) (hG : 0 < G) (hx : 0 < x) :
    gapSq ξ G T < x ↔ G / 2 * pairSum ξ T x < 1 := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    have h0 : ∀ y, G / 2 * pairSum ξ T y = 0 := fun y => by simp [pairSum]
    rw [gapSq_eq_zero hT hG (by rw [h0]; exact zero_le_one), h0]
    exact iff_of_true hx one_pos
  | inr _ =>
    have hs : StrictAntiOn (fun x => G / 2 * pairSum ξ T x) (Ici 0) := fun a ha b hb hab =>
      mul_lt_mul_of_pos_left (strictAntiOn_pairSum hT ξ ha hb hab) (half_pos hG)
    rcases lt_or_ge 1 (G / 2 * pairSum ξ T 0) with h | h
    · obtain ⟨hpos, heq⟩ := gapSq_spec hT hG h
      rw [← hs.lt_iff_gt hx.le hpos.le, heq]
    · rw [gapSq_eq_zero hT hG h]
      exact iff_of_true hx ((hs self_mem_Ici hx.le hx).trans_le h)

/-- **The minimum of the free energy is unique**: every other value of `|Δ|²` has a larger free
energy than `gapSq`. -/
theorem bcsFreeEnergy_gapSq_lt (hT : 0 < T) (hG : 0 < G) (hx : 0 ≤ x) (hne : x ≠ gapSq ξ G T) :
    bcsFreeEnergy ξ G T (gapSq ξ G T) < bcsFreeEnergy ξ G T x := by
  have hx0 := gapSq_nonneg ξ G T
  have hsign : ∀ y, 0 ≤ y → 1 / G - pairSum ξ T y / 2 = (1 - G / 2 * pairSum ξ T y) / G :=
    fun y _ => by field_simp
  have hcont := continuousOn_bcsFreeEnergy hT ξ G
  rcases hne.lt_or_gt with h | h
  · refine strictAntiOn_of_deriv_neg (convex_Icc 0 (gapSq ξ G T))
      (hcont.mono Icc_subset_Ici_self) (fun y hy => ?_) ⟨hx, h.le⟩ ⟨hx0, le_rfl⟩ h
    rw [interior_Icc] at hy
    rw [(hasDerivAt_bcsFreeEnergy hT ξ G hy.1.le).deriv, hsign y hy.1.le]
    exact div_neg_of_neg_of_pos (sub_neg.2 ((lt_gapSq_iff hT hG hy.1.le).1 hy.2)) hG
  · refine strictMonoOn_of_deriv_pos (convex_Ici (gapSq ξ G T))
      (hcont.mono (Ici_subset_Ici.2 hx0)) (fun y hy => ?_) self_mem_Ici h.le h
    rw [interior_Ici] at hy
    have hy0 : 0 < y := hx0.trans_lt hy
    rw [(hasDerivAt_bcsFreeEnergy hT ξ G hy0.le).deriv, hsign y hy0.le]
    exact div_pos (sub_pos.2 ((gapSq_lt_iff hT hG hy0).1 hy)) hG

end PhysicsMath.CondensedMatter.Superconductivity.BCS
