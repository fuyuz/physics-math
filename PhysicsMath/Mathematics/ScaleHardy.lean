module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Hardy's inequality with the weight `x²` and its optimal constant

`¼ ∫ u² ≤ ∫ x² u'²` for compactly supported `C¹` functions on the line, and no constant larger than
`¼` will do, even for smooth functions supported in an arbitrarily short interval `(0, a)`. So the
form `∫ (x² u'² - D u²)` is nonnegative iff `D ≤ ¼`. Pure analysis; no physical assumption is used.

## Main results
- `hardy_sq_weight`
- `exists_hardy_sq_weight_lt`
- `hardy_form_nonneg_iff`
-/

@[expose] public section

open MeasureTheory Set Filter Real
open scoped ContDiff Topology

namespace PhysicsMath.Mathematics

/-- **Hardy's inequality**: `¼ ∫ u² ≤ ∫ x² u'²`. -/
theorem hardy_sq_weight {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u) :
    (∫ x, u x ^ 2) / 4 ≤ ∫ x, x ^ 2 * deriv u x ^ 2 := by
  have hd : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have i1 : Integrable fun x => u x ^ 2 :=
    (hu.continuous.pow 2).integrable_of_hasCompactSupport
      (hs.comp_left (g := fun y : ℝ => y ^ 2) (zero_pow two_ne_zero))
  have i2 : Integrable fun x => x ^ 2 * deriv u x ^ 2 :=
    ((continuous_pow 2).mul (hd.pow 2)).integrable_of_hasCompactSupport
      (hs.deriv.comp_left (g := fun y : ℝ => y ^ 2) (zero_pow two_ne_zero)).mul_left
  have i3 : Integrable fun x => u x ^ 2 + x * (2 * u x * deriv u x) := by
    refine i1.add ((continuous_id.mul ((continuous_const.mul hu.continuous).mul hd))
      |>.integrable_of_hasCompactSupport ?_)
    exact (hs.deriv.mul_left (f := fun x => 2 * u x)).mul_left (f := fun x => x)
  -- `x u²` has compact support, so its derivative integrates to zero
  have h0 : ∫ x, (u x ^ 2 + x * (2 * u x * deriv u x)) = 0 := by
    have hF : ∀ x, HasDerivAt (fun y => y * u y ^ 2)
        (u x ^ 2 + x * (2 * u x * deriv u x)) x := by
      intro x
      refine ((hasDerivAt_id' x).mul
        (((hu.differentiable one_ne_zero x).hasDerivAt).pow 2)).congr_deriv ?_
      simp only [Pi.pow_apply]
      push_cast
      ring
    have hFs : HasCompactSupport fun y => y * u y ^ 2 :=
      (hs.comp_left (g := fun y : ℝ => y ^ 2) (zero_pow two_ne_zero)).mul_left
    exact integral_eq_zero_of_hasDerivAt_of_integrable hF i3
      (((continuous_id.mul (hu.continuous.pow 2))).integrable_of_hasCompactSupport hFs)
  have h1 : 0 ≤ ∫ x, (x * deriv u x + u x / 2) ^ 2 := integral_nonneg fun x => sq_nonneg _
  have e : ∀ x, (x * deriv u x + u x / 2) ^ 2
      = x ^ 2 * deriv u x ^ 2 - u x ^ 2 / 4 + (u x ^ 2 + x * (2 * u x * deriv u x)) / 2 :=
    fun x => by ring
  have i4 : Integrable fun x => x ^ 2 * deriv u x ^ 2 - u x ^ 2 / 4 := i2.sub (i1.div_const 4)
  simp only [e] at h1
  rw [integral_add i4 (i3.div_const 2), integral_sub i2 (i1.div_const 4), integral_div,
    integral_div, h0] at h1
  linarith

/-- The substitution `x = e^t`. -/
private theorem integral_eq_integral_exp {g : ℝ → ℝ} (hg : ∀ x ≤ 0, g x = 0) :
    ∫ x, g x = ∫ t, exp t * g (exp t) := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := univ) (f := exp) (f' := exp)
    MeasurableSet.univ (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn g
  rw [image_univ, range_exp, setIntegral_univ] at h
  simp only [abs_exp, smul_eq_mul] at h
  rw [← h, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hg x (not_lt.1 hx)]

/-- **The constant `¼` is optimal**: for `D > ¼` there is a smooth function with compact support in
`(0, a)` and `∫ x² u'² < D ∫ u²`. -/
theorem exists_hardy_sq_weight_lt {D a : ℝ} (hD : 1 / 4 < D) (ha : 0 < a) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ioo 0 a ∧
      ∫ x, x ^ 2 * deriv u x ^ 2 < D * ∫ x, u x ^ 2 := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hφ : ContDiff ℝ ∞ φ := φ.contDiff
  have hφ1 : ContDiff ℝ 1 φ := φ.contDiff
  have hsq : ∀ {v : ℝ → ℝ}, Continuous v → HasCompactSupport v → Integrable fun x => v x ^ 2 :=
    fun hv hvs => (hv.pow 2).integrable_of_hasCompactSupport
      (hvs.comp_left (g := fun y : ℝ => y ^ 2) (zero_pow two_ne_zero))
  set I₀ := ∫ x, φ x ^ 2 with hI₀
  set I₁ := ∫ x, deriv φ x ^ 2 with hI₁
  have hI0 : 0 < I₀ := by
    refine integral_pos_of_integrable_nonneg_ne_zero (x := 0) (hφ.continuous.pow 2)
      (hsq hφ.continuous φ.hasCompactSupport) (fun x => sq_nonneg _) ?_
    rw [φ.one_of_mem_closedBall (by simp [φ])]
    norm_num
  have hI1 : 0 ≤ I₁ := integral_nonneg fun x => sq_nonneg _
  -- a wide enough bump in `t = log x`
  set L := I₁ / ((D - 1 / 4) * I₀) + 1 with hL
  have hD' : 0 < D - 1 / 4 := sub_pos.2 hD
  have hq : 0 ≤ I₁ / ((D - 1 / 4) * I₀) := div_nonneg hI1 (mul_pos hD' hI0).le
  have hL1 : 1 ≤ L := le_add_of_nonneg_left hq
  have hL0 : 0 < L := one_pos.trans_le hL1
  set T := log a - 3 * L with hT
  set w : ℝ → ℝ := fun t => φ ((t - T) / L) with hw
  have hwc : ContDiff ℝ ∞ w := hφ.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hw0 : ∀ t, w t ≠ 0 → T - 2 * L ≤ t ∧ t ≤ T + 2 * L := by
    intro t ht
    have h : (t - T) / L ∈ Metric.closedBall (0 : ℝ) 2 := by
      rw [show Metric.closedBall (0 : ℝ) 2 = tsupport φ from φ.tsupport_eq.symm]
      exact subset_tsupport _ ht
    rw [mem_closedBall_zero_iff, norm_eq_abs, abs_le, le_div_iff₀ hL0, div_le_iff₀ hL0] at h
    constructor <;> linarith [h.1, h.2]
  set u : ℝ → ℝ := fun x => if 0 < x then w (log x) / √x else 0 with hu
  have hlo : 0 < exp (T - 2 * L) := exp_pos _
  have husupp : ∀ x, u x ≠ 0 → x ∈ Icc (exp (T - 2 * L)) (exp (T + 2 * L)) := by
    intro x hx
    by_cases h : 0 < x
    · simp only [hu, ite_eq_left h] at hx
      have := hw0 _ fun h0 => hx (by rw [h0, zero_div])
      exact ⟨(le_log_iff_exp_le h).1 this.1, (log_le_iff_le_exp h).1 this.2⟩
    · exact absurd (by simp only [hu, ite_eq_right h]) hx
  have hts : tsupport u ⊆ Icc (exp (T - 2 * L)) (exp (T + 2 * L)) :=
    closure_minimal husupp isClosed_Icc
  have huc : ContDiff ℝ ∞ u := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases h : 0 < x
    · refine (((hwc.contDiffAt.comp x (contDiffAt_log.2 h.ne')).div (contDiffAt_sqrt h.ne')
        (sqrt_pos.2 h).ne').congr_of_eventuallyEq ?_)
      filter_upwards [eventually_gt_nhds h] with y hy
      simp only [hu, ite_eq_left hy, Pi.div_apply, Function.comp_apply]
    · have hx : x ∉ tsupport u := fun hx => h (hlo.trans_le (hts hx).1)
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 hx)
  have hus : HasCompactSupport u :=
    HasCompactSupport.intro isCompact_Icc fun x hx => by_contra fun h => hx (husupp x h)
  have hIoo : tsupport u ⊆ Ioo 0 a := by
    refine hts.trans fun x hx => ⟨hlo.trans_le hx.1, hx.2.trans_lt ?_⟩
    rw [← lt_log_iff_exp_lt ha]
    linarith
  refine ⟨u, huc, hus, hIoo, ?_⟩
  -- the two integrals in the variable `t`
  have hwd : Differentiable ℝ w := hwc.differentiable (by simp)
  have hws : HasCompactSupport w := by
    refine HasCompactSupport.intro (isCompact_Icc (a := T - 2 * L) (b := T + 2 * L))
      fun t ht => by_contra fun h => ht (hw0 t h)
  have hw1 : ContDiff ℝ 1 w := hwc.of_le (by exact_mod_cast le_top)
  have hwd' : Continuous (deriv w) := hw1.continuous_deriv le_rfl
  have e1 : ∫ x, u x ^ 2 = ∫ t, w t ^ 2 := by
    rw [integral_eq_integral_exp fun x hx => by
      simp only [hu, ite_eq_right hx.not_gt, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [hu, ite_eq_left (exp_pos t), log_exp, div_pow, sq_sqrt (exp_pos t).le]
    have := (exp_pos t).ne'
    field_simp
  have hder : ∀ x, 0 < x → deriv u x = (deriv w (log x) - w (log x) / 2) / (x * √x) := by
    intro x hx
    have h1 : HasDerivAt (fun y => w (log y) / √y)
        ((deriv w (log x) * x⁻¹ * √x - w (log x) * (1 / (2 * √x))) / √x ^ 2) x :=
      ((hwd _).hasDerivAt.comp x (hasDerivAt_log hx.ne')).div (hasDerivAt_sqrt hx.ne')
        (sqrt_pos.2 hx).ne'
    have h2 : u =ᶠ[𝓝 x] fun y => w (log y) / √y := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      simp only [hu, ite_eq_left hy]
    rw [h2.deriv_eq, h1.deriv]
    have hs := (sqrt_pos.2 hx).ne'
    have hxs : √x ^ 2 = x := sq_sqrt hx.le
    have := hx.ne'
    field_simp
    rw [hxs]
    ring
  have e2 : ∫ x, x ^ 2 * deriv u x ^ 2 = ∫ t, (deriv w t - w t / 2) ^ 2 := by
    rw [integral_eq_integral_exp fun x hx => by
      have hx' : x ∉ tsupport u := fun h => (hlo.trans_le (hts h).1).not_ge hx
      rw [(notMem_tsupport_iff_eventuallyEq.1 hx').deriv_eq]
      simp]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [hder _ (exp_pos t), log_exp, div_pow, mul_pow, sq_sqrt (exp_pos t).le]
    have := (exp_pos t).ne'
    field_simp
  have i1 : Integrable fun t => w t ^ 2 := hsq hwc.continuous hws
  have i2 : Integrable fun t => deriv w t ^ 2 := hsq hwd' hws.deriv
  have i3 : Integrable fun t => w t * deriv w t :=
    (hwc.continuous.mul hwd').integrable_of_hasCompactSupport hws.mul_right
  have h0 : ∫ t, w t * deriv w t = 0 := by
    have hF : ∀ t, HasDerivAt (fun y => w y ^ 2 / 2) (w t * deriv w t) t := fun t => by
      refine (((hwd t).hasDerivAt.pow 2).div_const 2).congr_deriv ?_
      push_cast
      ring
    exact integral_eq_zero_of_hasDerivAt_of_integrable hF i3 (i1.div_const 2)
  have e3 : ∫ t, (deriv w t - w t / 2) ^ 2 = (∫ t, deriv w t ^ 2) + (∫ t, w t ^ 2) / 4 := by
    have e : ∀ t, (deriv w t - w t / 2) ^ 2
        = deriv w t ^ 2 + w t ^ 2 / 4 - w t * deriv w t := fun t => by ring
    have i4 : Integrable fun t => deriv w t ^ 2 + w t ^ 2 / 4 := i2.add (i1.div_const 4)
    simp only [e]
    rw [integral_sub i4 i3, integral_add i2 (i1.div_const 4), integral_div, h0, sub_zero]
  have e4 : ∫ t, w t ^ 2 = L * I₀ := by
    have h := Measure.integral_comp_div (fun y => φ y ^ 2) L
    rw [abs_of_pos hL0, smul_eq_mul] at h
    rw [← h, ← integral_sub_right_eq_self (fun y => φ (y / L) ^ 2) T]
  have e5 : ∫ t, deriv w t ^ 2 = I₁ / L := by
    have hd : ∀ t, deriv w t = deriv φ ((t - T) / L) / L := by
      intro t
      refine (((hφ1.differentiable one_ne_zero _).hasDerivAt.comp t
        (((hasDerivAt_id' t).sub_const T).div_const L)).congr_deriv ?_).deriv
      ring
    have h := Measure.integral_comp_div (fun y => deriv φ y ^ 2) L
    rw [abs_of_pos hL0, smul_eq_mul] at h
    simp only [hd, div_pow]
    rw [integral_div, integral_sub_right_eq_self (fun y => deriv φ (y / L) ^ 2) T, h, ← hI₁]
    have := hL0.ne'
    field_simp
  rw [e1, e2, e3, e4, e5]
  have key : I₁ / L < (D - 1 / 4) * (L * I₀) := by
    rw [div_lt_iff₀ hL0]
    have h1 : I₁ < (D - 1 / 4) * I₀ * L := by
      have hc := mul_pos hD' hI0
      rw [← div_lt_iff₀' hc]
      exact lt_add_one _
    refine h1.trans_le ?_
    have h2 : (D - 1 / 4) * I₀ * L * 1 ≤ (D - 1 / 4) * I₀ * L * L :=
      mul_le_mul_of_nonneg_left hL1 (mul_pos (mul_pos hD' hI0) hL0).le
    linear_combination h2
  linear_combination key

/-- The form `∫ (x² u'² - D u²)` is nonnegative on compactly supported `C¹` functions iff
`D ≤ ¼`. -/
theorem hardy_form_nonneg_iff (D : ℝ) :
    (∀ u : ℝ → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      D * ∫ x, u x ^ 2 ≤ ∫ x, x ^ 2 * deriv u x ^ 2) ↔ D ≤ 1 / 4 := by
  constructor
  · intro h
    by_contra hD
    obtain ⟨u, hu, hs, -, hlt⟩ := exists_hardy_sq_weight_lt (not_le.1 hD) one_pos
    exact (h u (hu.of_le (by exact_mod_cast le_top)) hs).not_gt hlt
  · intro hD u hu hs
    refine (mul_le_mul_of_nonneg_right hD (integral_nonneg fun x => sq_nonneg _)).trans ?_
    linarith [hardy_sq_weight hu hs]

end PhysicsMath.Mathematics
