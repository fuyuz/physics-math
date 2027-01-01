module

public import PhysicsMath.Mathematics.InverseSquareForm
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Hardy's inequality with the weight `x²` and its optimal constant

`¼ ∫ u² ≤ ∫ x² u'²` for compactly supported `C¹` functions on the line, and no constant larger than
`¼` will do, even for smooth functions supported in an arbitrarily short interval `(0, a)`. So the
form `∫ (x² u'² - D u²)` is nonnegative iff `D ≤ ¼`. Pure analysis; no physical assumption is used.

With `u = g/x` the form is `∫ (g'² - D g²/x²)` on the half line (`InverseSquareForm.lean`).

## Main results
- `hardy_sq_weight`
- `inverseSquareForm_eq_integral_div`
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

/-- **The substitution `u = g/x`** turns the quadratic form of the attraction `-c/x²` on the half
line into `∫ (x² u'² - c u²)`. -/
theorem inverseSquareForm_eq_integral_div {c : ℝ} {g : ℝ → ℝ} (h : IsTestFunction 0 g) :
    ContDiff ℝ ∞ (fun x => g x / x) ∧ HasCompactSupport (fun x => g x / x) ∧
      inverseSquareForm c g
        = ∫ x, (x ^ 2 * deriv (fun y => g y / y) x ^ 2 - c * (g x / x) ^ 2) := by
  set u : ℝ → ℝ := fun x => g x / x with hu
  have hg0 : ∀ x, x ≤ 0 → g =ᶠ[𝓝 x] 0 := fun x hx =>
    notMem_tsupport_iff_eventuallyEq.1 fun m => (h.support m).not_ge hx
  have huc : ContDiff ℝ ∞ u := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    rcases le_or_gt x 0 with hx | hx
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hg0 x hx] with y hy
      simp only [hu, hy, Pi.zero_apply, zero_div]
    · exact h.smooth.contDiffAt.div contDiffAt_id hx.ne'
  have hus : HasCompactSupport u :=
    (h.compact.mul_right (f' := fun x => x⁻¹) :)
  have hgu : g = fun x => x * u x := by
    funext x
    rcases eq_or_ne x 0 with rfl | hx
    · rw [zero_mul]
      exact (hg0 0 le_rfl).eq_of_nhds
    · exact (mul_div_cancel₀ _ hx).symm
  refine ⟨huc, hus, ?_⟩
  have hu1 : ContDiff ℝ 1 u := huc.of_le (by exact_mod_cast le_top)
  have hd : Continuous (deriv u) := hu1.continuous_deriv le_rfl
  have hud : ∀ x, HasDerivAt u (deriv u x) x := fun x =>
    (hu1.differentiable one_ne_zero x).hasDerivAt
  have hgd : ∀ x, deriv g x = u x + x * deriv u x := fun x => by
    have d : HasDerivAt (fun y => y * u y) (1 * u x + x * deriv u x) x :=
      (hasDerivAt_id' x).mul (hud x)
    rw [← hgu, one_mul] at d
    exact d.deriv
  have hsq : ∀ {v : ℝ → ℝ}, Continuous v → HasCompactSupport v → Integrable fun x => v x ^ 2 :=
    fun hv hvs => (hv.pow 2).integrable_of_hasCompactSupport
      (hvs.comp_left (g := fun y : ℝ => y ^ 2) (zero_pow two_ne_zero))
  have i1 : Integrable fun x => x ^ 2 * deriv u x ^ 2 - c * u x ^ 2 := by
    refine Integrable.sub ?_ ((hsq huc.continuous hus).const_mul c)
    exact ((continuous_pow 2).mul (hd.pow 2)).integrable_of_hasCompactSupport
      (hus.deriv.comp_left (g := fun y : ℝ => y ^ 2) (zero_pow two_ne_zero)).mul_left
  -- the two integrands differ by the derivative of `x u²`, which has compact support
  have i2 : Integrable fun x => u x ^ 2 + x * (2 * u x * deriv u x) := by
    refine (hsq huc.continuous hus).add
      ((continuous_id.mul ((continuous_const.mul huc.continuous).mul hd))
        |>.integrable_of_hasCompactSupport ?_)
    exact (hus.deriv.mul_left (f := fun x => 2 * u x)).mul_left (f := fun x => x)
  have h0 : ∫ x, (u x ^ 2 + x * (2 * u x * deriv u x)) = 0 := by
    have hF : ∀ x, HasDerivAt (fun y => y * u y ^ 2)
        (u x ^ 2 + x * (2 * u x * deriv u x)) x := by
      intro x
      refine ((hasDerivAt_id' x).mul ((hud x).pow 2)).congr_deriv ?_
      simp only [Pi.pow_apply]
      push_cast
      ring
    exact integral_eq_zero_of_hasDerivAt_of_integrable hF i2
      ((continuous_id.mul (huc.continuous.pow 2)).integrable_of_hasCompactSupport
        (hus.comp_left (g := fun y : ℝ => y ^ 2) (zero_pow two_ne_zero)).mul_left)
  have e : ∀ x, deriv g x ^ 2 - c * g x ^ 2 / x ^ 2
      = (x ^ 2 * deriv u x ^ 2 - c * u x ^ 2) + (u x ^ 2 + x * (2 * u x * deriv u x)) := by
    intro x
    rw [hgd, mul_div_assoc, ← div_pow]
    simp only [hu]
    ring
  rw [inverseSquareForm, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_]
  · simp only [e]
    rw [integral_add i1 i2, h0, add_zero]
  · have hx' : x ≤ 0 := not_lt.1 hx
    rw [(hg0 x hx').deriv_eq, (hg0 x hx').eq_of_nhds]
    simp

/-- **The constant `¼` is optimal**: for `D > ¼` there is a smooth function with compact support in
`(0, a)` and `∫ x² u'² < D ∫ u²`. -/
theorem exists_hardy_sq_weight_lt {D a : ℝ} (hD : 1 / 4 < D) (ha : 0 < a) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ioo 0 a ∧
      ∫ x, x ^ 2 * deriv u x ^ 2 < D * ∫ x, u x ^ 2 := by
  obtain ⟨f, hf, -, hneg⟩ := exists_inverseSquareForm_neg hD 1 one_pos
  set g := f 0 with hg
  have hg1 : IsTestFunction 1 g := hf 0
  have hg0 : IsTestFunction 0 g :=
    ⟨hg1.smooth, hg1.compact, hg1.support.trans (Ioi_subset_Ioi zero_le_one)⟩
  have hlt : inverseSquareForm D g < 0 := by
    simpa [hg] using hneg (fun _ => 1) fun h => one_ne_zero (congrFun h 0)
  obtain ⟨huc, hus, he⟩ := inverseSquareForm_eq_integral_div (c := D) hg0
  set u : ℝ → ℝ := fun x => g x / x with hu
  -- scale the support into `(0, a)`
  obtain ⟨R, hR, hRg⟩ := hg1.compact.isBounded.exists_pos_norm_le
  set K := 2 * R / a with hK
  have hK0 : 0 < K := div_pos (mul_pos two_pos hR) ha
  set v : ℝ → ℝ := fun x => u (K * x) with hv
  have hvc : ContDiff ℝ ∞ v := huc.comp (contDiff_const.mul contDiff_id)
  have hsupp : ∀ x, v x ≠ 0 → x ∈ Icc (1 / K) (R / K) := by
    intro x hx
    have m : K * x ∈ tsupport g := subset_tsupport _ fun h0 => hx (by simp only [hv, hu, h0,
      zero_div])
    have h1 : 1 < K * x := hg1.support m
    have h2 : K * x ≤ R := (le_abs_self _).trans (hRg _ m)
    rw [mem_Icc, div_le_iff₀' hK0, le_div_iff₀' hK0]
    exact ⟨h1.le, h2⟩
  have hIoo : Icc (1 / K) (R / K) ⊆ Ioo 0 a := by
    have e : R / K = a / 2 := by
      have := hR.ne'
      have := ha.ne'
      rw [hK]
      field_simp
    exact fun x hx => ⟨(one_div_pos.2 hK0).trans_le hx.1,
      hx.2.trans_lt (e.trans_lt (half_lt_self ha))⟩
  refine ⟨v, hvc, HasCompactSupport.intro isCompact_Icc fun x hx => by_contra fun h =>
    hx (hsupp x h), (closure_minimal (fun x hx => hsupp x hx) isClosed_Icc).trans hIoo, ?_⟩
  have hu1 : ContDiff ℝ 1 u := huc.of_le (by exact_mod_cast le_top)
  have hd : ∀ x, deriv v x = K * deriv u (K * x) := fun x => deriv_comp_mul_left K u x
  have e1 : ∫ x, x ^ 2 * deriv v x ^ 2 = |K⁻¹| * ∫ y, y ^ 2 * deriv u y ^ 2 := by
    rw [← smul_eq_mul, ← Measure.integral_comp_mul_left]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hd]
    ring
  have e2 : ∫ x, v x ^ 2 = |K⁻¹| * ∫ y, u y ^ 2 := by
    rw [← smul_eq_mul, ← Measure.integral_comp_mul_left]
  have hsq : Integrable fun x => u x ^ 2 :=
    (hu1.continuous.pow 2).integrable_of_hasCompactSupport
      (hus.comp_left (g := fun y : ℝ => y ^ 2) (zero_pow two_ne_zero))
  have hsq' : Integrable fun x => x ^ 2 * deriv u x ^ 2 :=
    ((continuous_pow 2).mul ((hu1.continuous_deriv le_rfl).pow 2)).integrable_of_hasCompactSupport
      (hus.deriv.comp_left (g := fun y : ℝ => y ^ 2) (zero_pow two_ne_zero)).mul_left
  rw [he, integral_sub hsq' (hsq.const_mul D), integral_const_mul, sub_neg] at hlt
  rw [e1, e2, mul_left_comm]
  exact mul_lt_mul_of_pos_left hlt (abs_pos.2 (inv_ne_zero hK0.ne'))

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
