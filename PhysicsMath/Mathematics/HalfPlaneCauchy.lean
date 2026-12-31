module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Cauchy's theorem and formula for the upper half-plane

Let `H` be continuous on the closed and holomorphic on the open upper half-plane with
`‖H z‖ ≤ C (1 + ‖z‖)^{-p}`, `p > 1`. Then `∫_ℝ H = 0`. If `‖φ z‖ ≤ C (1 + ‖z‖)^β` with
`β < 1`, then `∫_ℝ φ(x)/(x - w)² dx = 2πi φ'(w)` for every `w` in the open half-plane. Pure
mathematics; no physical assumption is used.

## Main results
- `integral_eq_zero_of_upperHalfPlane`
- `integral_div_sub_sq_of_upperHalfPlane`: **Cauchy's formula for the derivative**

-/

@[expose] public section

open Complex MeasureTheory Set Filter intervalIntegral
open scoped Real Topology ComplexConjugate

namespace PhysicsMath.Mathematics

/-- **Cauchy's theorem for the upper half-plane**: the integral over the real axis vanishes. -/
theorem integral_eq_zero_of_upperHalfPlane {H : ℂ → ℂ} {C p : ℝ}
    (hc : ContinuousOn H {z | 0 ≤ z.im}) (hd : DifferentiableOn ℂ H {z | 0 < z.im})
    (hp : 1 < p) (hb : ∀ z : ℂ, 0 ≤ z.im → ‖H z‖ ≤ C * (1 + ‖z‖) ^ (-p)) :
    Integrable (fun x : ℝ => H x) ∧ ∫ x : ℝ, H x = 0 := by
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hb 0 (by simp))
    simpa using h
  have hHr : Continuous fun x : ℝ => H x :=
    hc.comp_continuous continuous_ofReal fun x => by simp
  have hint : Integrable (fun x : ℝ => H x) := by
    refine Integrable.mono' ((integrable_one_add_norm (E := ℝ) (r := p)
      (by simpa using hp)).const_mul C) hHr.aestronglyMeasurable (.of_forall fun x => ?_)
    simpa only [norm_real] using hb x (by simp)
  refine ⟨hint, ?_⟩
  -- the three other sides of the rectangle `[-R, R] × [0, R]`
  have side : ∀ R : ℝ, 0 < R → ‖∫ x in -R..R, H x‖ ≤ 4 * C * (R * (1 + R) ^ (-p)) := by
    intro R hR
    have hbig : ∀ z : ℂ, 0 ≤ z.im → R ≤ ‖z‖ → ‖H z‖ ≤ C * (1 + R) ^ (-p) := fun z hz hzR =>
      (hb z hz).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)) hC)
    have h := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn H
      (-R : ℂ) (R + R * I) (hc.mono fun z hz => by
        have h := hz.2
        simp only [mem_preimage, neg_im, ofReal_im, neg_zero, add_im, mul_im, ofReal_re, I_im,
          mul_one, I_re, mul_zero, add_zero, zero_add, uIcc_of_le hR.le] at h
        exact h.1) (hd.mono fun z hz => by
        have h := hz.2
        simp only [mem_preimage, neg_im, ofReal_im, neg_zero, add_im, mul_im, ofReal_re, I_im,
          mul_one, I_re, mul_zero, add_zero, zero_add, min_eq_left hR.le] at h
        exact h.1)
    simp only [neg_re, ofReal_re, neg_im, ofReal_im, neg_zero, add_re, mul_re, I_re, mul_zero,
      I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add, ofReal_zero, zero_mul] at h
    have h1 : ‖∫ x in -R..R, H (x + R * I)‖ ≤ C * (1 + R) ^ (-p) * |R - -R| := by
      refine norm_integral_le_of_norm_le_const fun x _ => hbig _ (by simpa using hR.le) ?_
      refine le_trans ?_ (abs_im_le_norm _)
      simpa using le_abs_self R
    have h2 : ∀ a : ℝ, |a| = R →
        ‖∫ y in (0 : ℝ)..R, H (a + y * I)‖ ≤ C * (1 + R) ^ (-p) * |R - 0| := by
      intro a ha
      refine norm_integral_le_of_norm_le_const fun y hy => hbig _ ?_ ?_
      · rw [uIoc_of_le hR.le] at hy
        simpa using hy.1.le
      · refine le_trans ?_ (abs_re_le_norm _)
        simp [ha]
    have e : ∫ x in -R..R, H x = (∫ x in -R..R, H (x + R * I))
        - I • (∫ y in (0 : ℝ)..R, H (R + y * I))
        + I • ∫ y in (0 : ℝ)..R, H ((-R : ℝ) + y * I) := by
      linear_combination h
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    rw [norm_smul, norm_smul, norm_I, one_mul, one_mul]
    refine (add_le_add (add_le_add h1 (h2 R (abs_of_pos hR)))
      (h2 (-R) (by rw [abs_neg, abs_of_pos hR]))).trans_eq ?_
    rw [sub_neg_eq_add, sub_zero, abs_of_pos (by linarith : 0 < R + R), abs_of_pos hR]
    ring
  have hlim : Tendsto (fun R : ℝ => 4 * C * (R * (1 + R) ^ (-p))) atTop (𝓝 0) := by
    have h : Tendsto (fun R : ℝ => R * (1 + R) ^ (-p)) atTop (𝓝 0) := by
      refine squeeze_zero' (g := fun R : ℝ => R ^ (-(p - 1))) ?_ ?_
        (tendsto_rpow_neg_atTop (by linarith))
      · filter_upwards [eventually_ge_atTop 0] with R hR
        exact mul_nonneg hR (Real.rpow_nonneg (by linarith) _)
      · filter_upwards [eventually_gt_atTop 0] with R hR
        refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hR (by linarith)
          (by linarith : -p ≤ 0)) hR.le).trans_eq ?_
        rw [show -(p - 1) = 1 + -p by ring, Real.rpow_add hR, Real.rpow_one]
    simpa using h.const_mul (4 * C)
  have h0 : Tendsto (fun R : ℝ => ∫ x in -R..R, H x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with R hR
    exact side R hR
  exact tendsto_nhds_unique
    (intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id) h0

/-! ### Two integrals over the real axis -/

private theorem ofReal_sub_ne_zero {w : ℂ} (hw : w.im ≠ 0) (x : ℝ) : (x : ℂ) - w ≠ 0 := by
  intro h
  exact hw (by simpa using congrArg Complex.im h)

private theorem integrable_inv_sq_sub {w : ℂ} (hw : 0 < w.im) :
    Integrable (fun x : ℝ => (((x : ℂ) - w) ^ 2)⁻¹) ∧ ∫ x : ℝ, (((x : ℂ) - w) ^ 2)⁻¹ = 0 := by
  have hne := ofReal_sub_ne_zero hw.ne'
  have hn : ∀ x : ℝ, ‖(((x : ℂ) - w) ^ 2)⁻¹‖ = ((x - w.re) ^ 2 + w.im ^ 2)⁻¹ := fun x => by
    rw [norm_inv, norm_pow, Complex.sq_norm, normSq_apply]
    simp [sq]
  have hint : Integrable (fun x : ℝ => (((x : ℂ) - w) ^ 2)⁻¹) := by
    have h : Integrable fun x : ℝ => ((x - w.re) ^ 2 + w.im ^ 2)⁻¹ := by
      have h := ((integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hw.ne')).comp_sub_right
        w.re).const_mul (w.im ^ 2)⁻¹
      refine h.congr (.of_forall fun x => ?_)
      have := hw.ne'
      field_simp
      ring
    refine h.mono' (((continuous_ofReal.sub continuous_const).pow 2).inv₀
      fun x => pow_ne_zero 2 (hne x)).aestronglyMeasurable (.of_forall fun x => (hn x).le)
  refine ⟨hint, ?_⟩
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => -((x : ℂ) - w)⁻¹) ((((x : ℂ) - w) ^ 2)⁻¹) x := by
    intro x
    have h := (((hasDerivAt_id' (x : ℂ)).sub_const w).fun_inv (hne x)).neg.comp_ofReal
    refine h.congr_deriv ?_
    rw [neg_div, neg_neg, one_div]
  have hlim : ∀ l : Filter ℝ, Tendsto (fun x : ℝ => |x|) l atTop →
      Tendsto (fun x : ℝ => -((x : ℂ) - w)⁻¹) l (𝓝 0) := by
    intro l hl
    have h : Tendsto (fun x : ℝ => ‖(x : ℂ) - w‖) l atTop := by
      refine tendsto_atTop_mono (fun x => ?_) (tendsto_atTop_add_const_right l (-‖w‖) hl)
      have h := norm_sub_norm_le (x : ℂ) w
      rwa [norm_real, Real.norm_eq_abs, sub_eq_add_neg] at h
    have h' := (tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 h)).neg
    rwa [neg_zero] at h'
  rw [integral_of_hasDerivAt_of_tendsto hd hint (hlim _ tendsto_abs_atBot_atTop)
    (hlim _ tendsto_abs_atTop_atTop), sub_zero]

private theorem integrable_inv_sub_sub_inv_sub_conj {w : ℂ} (hw : 0 < w.im) :
    Integrable (fun x : ℝ => ((x : ℂ) - w)⁻¹ - ((x : ℂ) - conj w)⁻¹) ∧
      ∫ x : ℝ, (((x : ℂ) - w)⁻¹ - ((x : ℂ) - conj w)⁻¹) = 2 * π * I := by
  have hne := ofReal_sub_ne_zero hw.ne'
  have hne' := ofReal_sub_ne_zero (w := conj w) (by simpa using hw.ne')
  have e : ∀ x : ℝ, ((x : ℂ) - w)⁻¹ - ((x : ℂ) - conj w)⁻¹
      = 2 * I * w.im⁻¹ * (((1 + (w.im⁻¹ * (x - w.re)) ^ 2)⁻¹ : ℝ) : ℂ) := by
    intro x
    have hb : (w.im : ℂ) ≠ 0 := ofReal_ne_zero.2 hw.ne'
    have h1 : ((x : ℂ) - w) * ((x : ℂ) - conj w) = (x - w.re) ^ 2 + (w.im : ℂ) ^ 2 := by
      conv_lhs => rw [← re_add_im w]
      simp only [map_add, map_mul, conj_ofReal, conj_I]
      linear_combination -((w.im : ℂ) ^ 2) * I_sq
    have h2 : w - conj w = 2 * I * w.im := by
      rw [sub_conj]
      push_cast
      ring
    have h3 : (x - w.re : ℂ) ^ 2 + (w.im : ℂ) ^ 2 ≠ 0 := h1 ▸ mul_ne_zero (hne x) (hne' x)
    rw [inv_sub_inv (hne x) (hne' x), h1,
      show (x : ℂ) - conj w - (x - w) = 2 * I * w.im by rw [← h2]; ring]
    push_cast
    have h4 : (w.im : ℂ) ^ 2 + (x - w.re) ^ 2 ≠ 0 := by rwa [add_comm]
    field_simp
    ring
  simp only [e]
  have hi : Integrable fun x : ℝ => (1 + (w.im⁻¹ * (x - w.re)) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hw.ne')).comp_sub_right w.re
  refine ⟨hi.ofReal.const_mul _, ?_⟩
  rw [MeasureTheory.integral_const_mul, integral_complex_ofReal,
    integral_sub_right_eq_self (fun x => (1 + (w.im⁻¹ * x) ^ 2)⁻¹) w.re,
    Measure.integral_comp_mul_left (fun x : ℝ => (1 + x ^ 2)⁻¹) w.im⁻¹,
    integral_univ_inv_one_add_sq, inv_inv, abs_of_pos hw, smul_eq_mul]
  have : (w.im : ℂ) ≠ 0 := ofReal_ne_zero.2 hw.ne'
  push_cast
  field_simp

/-- A continuous function on the closed upper half-plane that is bounded by `K (1 + ‖z‖)^{-p}`
outside a disc is so bounded everywhere, with another constant. -/
private theorem exists_bound_of_bound_outside_disc {H : ℂ → ℂ} {K p R : ℝ} (hp : 0 ≤ p)
    (hc : ContinuousOn H {z | 0 ≤ z.im})
    (h : ∀ z : ℂ, 0 ≤ z.im → R < ‖z‖ → ‖H z‖ ≤ K * (1 + ‖z‖) ^ (-p)) :
    ∃ K', ∀ z : ℂ, 0 ≤ z.im → ‖H z‖ ≤ K' * (1 + ‖z‖) ^ (-p) := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) R).inter_right
    (isClosed_le continuous_const continuous_im)).exists_bound_of_continuousOn
    (hc.mono inter_subset_right)
  refine ⟨max (M * (1 + R) ^ p) K, fun z hz => ?_⟩
  have h1 : (0 : ℝ) < 1 + ‖z‖ := by positivity
  rcases le_or_gt ‖z‖ R with hzR | hzR
  · have hMz := hM z ⟨mem_closedBall_zero_iff.2 hzR, hz⟩
    have hM0 : 0 ≤ M := (norm_nonneg _).trans hMz
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg h1.le _))
    rw [Real.rpow_neg h1.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos h1 _)]
    exact mul_le_mul hMz (Real.rpow_le_rpow h1.le (by linarith) hp)
      (Real.rpow_nonneg h1.le _) hM0
  · exact (h z hz hzR).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg h1.le _))

/-- Far from the points `w` and `conj w` the difference quotient, with the pole moved to `conj w`,
decays like `(1 + ‖z‖)^{β - 2}`. -/
private theorem norm_quotient_add_le {a b c w z : ℂ} {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (ha : ‖a‖ ≤ C * (1 + ‖z‖) ^ β) (hz : 2 * ‖w‖ + 1 < ‖z‖) :
    ‖(a - b) / (z - w) ^ 2 + c * (conj w - w) / ((z - w) * (z - conj w))‖
      ≤ (16 * (C + ‖b‖) + 32 * (‖c‖ * ‖conj w - w‖)) * (1 + ‖z‖) ^ (-(2 - β)) := by
  have h1 : (0 : ℝ) < 1 + ‖z‖ := by positivity
  have hsplit : (1 + ‖z‖) ^ (-(2 - β)) = (1 + ‖z‖) ^ β / (1 + ‖z‖) ^ 2 := by
    rw [show -(2 - β) = β - (2 : ℕ) by push_cast; ring, Real.rpow_sub h1, Real.rpow_natCast]
  have hwn := norm_nonneg w
  have hzw : (1 + ‖z‖) / 4 ≤ ‖z - w‖ := by
    have := norm_sub_norm_le z w
    linarith
  have hzw' : (1 + ‖z‖) / 4 ≤ ‖z - conj w‖ := by
    have := norm_sub_norm_le z (conj w)
    rw [RCLike.norm_conj] at this
    linarith
  have hpow : (1 : ℝ) ≤ (1 + ‖z‖) ^ β :=
    Real.one_le_rpow (by linarith [norm_nonneg z]) hβ
  have hab : ‖a - b‖ ≤ (C + ‖b‖) * (1 + ‖z‖) ^ β := by
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul]
    exact add_le_add ha (le_mul_of_one_le_right (norm_nonneg _) hpow)
  have t1 : ‖(a - b) / (z - w) ^ 2‖ ≤ 16 * (C + ‖b‖) * (1 + ‖z‖) ^ β / (1 + ‖z‖) ^ 2 := by
    rw [norm_div, norm_pow]
    refine (div_le_div₀ (by positivity) hab (by positivity)
      (pow_le_pow_left₀ (by positivity) hzw 2)).trans_eq ?_
    field_simp
    ring
  have t2 : ‖c * (conj w - w) / ((z - w) * (z - conj w))‖
      ≤ 32 * (‖c‖ * ‖conj w - w‖) * (1 + ‖z‖) ^ β / (1 + ‖z‖) ^ 2 := by
    rw [norm_div, norm_mul, norm_mul]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul hzw hzw' (by positivity) (norm_nonneg _))).trans ?_
    rw [show ‖c‖ * ‖conj w - w‖ / ((1 + ‖z‖) / 4 * ((1 + ‖z‖) / 4))
      = 16 * (‖c‖ * ‖conj w - w‖) / (1 + ‖z‖) ^ 2 by field_simp; ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h0 : 0 ≤ ‖c‖ * ‖conj w - w‖ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hpow h0]
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add t1 t2).trans_eq ?_)
  ring

/-! ### Cauchy's formula -/

/-- **Cauchy's formula for the derivative in the upper half-plane**:
`∫_ℝ φ(x)/(x - w)² dx = 2πi φ'(w)` for `‖φ z‖ ≤ C (1 + ‖z‖)^β`, `β < 1`. -/
theorem integral_div_sub_sq_of_upperHalfPlane {φ : ℂ → ℂ} {C β : ℝ}
    (hc : ContinuousOn φ {z | 0 ≤ z.im}) (hd : DifferentiableOn ℂ φ {z | 0 < z.im})
    (hβ : β < 1) (hb : ∀ z : ℂ, 0 ≤ z.im → ‖φ z‖ ≤ C * (1 + ‖z‖) ^ β) {w : ℂ} (hw : 0 < w.im) :
    Integrable (fun x : ℝ => φ x / ((x : ℂ) - w) ^ 2) ∧
      ∫ x : ℝ, φ x / ((x : ℂ) - w) ^ 2 = 2 * π * I * deriv φ w := by
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hb 0 (by simp))
    simpa using h
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hUw : {z : ℂ | 0 < z.im} ∈ 𝓝 w := hU.mem_nhds hw
  have hCw : {z : ℂ | 0 ≤ z.im} ∈ 𝓝 w := mem_of_superset hUw fun z (hz : 0 < z.im) => hz.le
  set c := deriv φ w with hcdef
  have hcw : ∀ z : ℂ, 0 ≤ z.im → z - conj w ≠ 0 := fun z hz h => by
    have := congrArg Complex.im h
    simp only [sub_im, conj_im, sub_neg_eq_add, zero_im] at this
    linarith
  set H : ℂ → ℂ := fun z => dslope (dslope φ w) w z + c / (z - conj w) with hH
  -- `H` is holomorphic
  have hds : DifferentiableOn ℂ (dslope φ w) {z | 0 < z.im} :=
    (differentiableOn_dslope hUw).2 hd
  have hHd : DifferentiableOn ℂ H {z | 0 < z.im} :=
    ((differentiableOn_dslope hUw).2 hds).add fun z (hz : 0 < z.im) =>
      ((differentiableAt_const c).div (differentiableAt_id.sub_const (conj w))
        (hcw z hz.le)).differentiableWithinAt
  have hHc : ContinuousOn H {z | 0 ≤ z.im} := by
    refine ((continuousOn_dslope hCw).2 ⟨(continuousOn_dslope hCw).2
      ⟨hc, hd.differentiableAt hUw⟩, hds.differentiableAt hUw⟩).add ?_
    exact continuousOn_const.div (continuousOn_id.sub continuousOn_const) hcw
  have hHe : ∀ z, z ≠ w →
      H z = (φ z - φ w) / (z - w) ^ 2 - c / (z - w) + c / (z - conj w) := by
    intro z hz
    have hzw : z - w ≠ 0 := sub_ne_zero.2 hz
    simp only [hH]
    rw [dslope_of_ne _ hz, slope_def_field, dslope_same, dslope_of_ne _ hz, slope_def_field,
      ← hcdef]
    field_simp
  -- `H` decays
  set β' := max β 0 with hβ'
  have hβ'0 : 0 ≤ β' := le_max_right _ _
  set p := 2 - β' with hp
  have hp1 : 1 < p := by
    have : β' < 1 := max_lt hβ one_pos
    linarith
  obtain ⟨K, hK⟩ : ∃ K, ∀ z : ℂ, 0 ≤ z.im → ‖H z‖ ≤ K * (1 + ‖z‖) ^ (-p) := by
    refine exists_bound_of_bound_outside_disc (R := 2 * ‖w‖ + 1)
      (K := 16 * (C + ‖φ w‖) + 32 * (‖c‖ * ‖conj w - w‖)) (by linarith) hHc
      fun z hz hzR => ?_
    have hne : z ≠ w := fun h => by
      rw [h] at hzR
      linarith [norm_nonneg w]
    have e : H z = (φ z - φ w) / (z - w) ^ 2
        + c * (conj w - w) / ((z - w) * (z - conj w)) := by
      rw [hHe z hne]
      have := hcw z hz
      have := sub_ne_zero.2 hne
      field_simp
      ring
    rw [e]
    refine norm_quotient_add_le hC hβ'0 ((hb z hz).trans (mul_le_mul_of_nonneg_left ?_ hC)) hzR
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z]) (le_max_left _ _)
  obtain ⟨hHi, hH0⟩ := integral_eq_zero_of_upperHalfPlane hHc hHd hp1 hK
  -- the subtracted terms
  obtain ⟨h1i, h1⟩ := integrable_inv_sq_sub hw
  obtain ⟨h2i, h2⟩ := integrable_inv_sub_sub_inv_sub_conj hw
  have e : (fun x : ℝ => φ x / ((x : ℂ) - w) ^ 2) = fun x : ℝ =>
      H x + (φ w * (((x : ℂ) - w) ^ 2)⁻¹ + c * (((x : ℂ) - w)⁻¹ - ((x : ℂ) - conj w)⁻¹)) := by
    funext x
    have hne : (x : ℂ) ≠ w := sub_ne_zero.1 (ofReal_sub_ne_zero hw.ne' x)
    rw [hHe x hne]
    ring
  have h3 := h1i.const_mul (φ w)
  have h4 := h2i.const_mul c
  have h34 : Integrable fun x : ℝ =>
      φ w * (((x : ℂ) - w) ^ 2)⁻¹ + c * (((x : ℂ) - w)⁻¹ - ((x : ℂ) - conj w)⁻¹) := h3.add h4
  rw [e]
  refine ⟨hHi.add h34, ?_⟩
  rw [integral_add hHi h34, integral_add h3 h4, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, hH0, h1, h2]
  ring

end PhysicsMath.Mathematics
