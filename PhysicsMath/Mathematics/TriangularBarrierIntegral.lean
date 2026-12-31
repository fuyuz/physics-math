module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The integral `∫₀^∞ x e^{-λ((w+x)^{3/2} - w^{3/2})} dx` for large `λ`

The exponent grows at least like its tangent `(3/2)√w x`, so the integral is at most
`(3√w λ/2)^{-2}`, and the two agree for `λ → ∞` (Laplace's method at an end point). Pure analysis;
no physical assumption is used.
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Real MeasureTheory Set Filter
open scoped Topology

variable {w x l : ℝ}

/-- `(w + x)^{3/2} - w^{3/2}`. -/
noncomputable def threeHalvesExcess (w x : ℝ) : ℝ := (w + x) * √(w + x) - w * √w

theorem threeHalvesExcess_zero (w : ℝ) : threeHalvesExcess w 0 = 0 := by
  rw [threeHalvesExcess, add_zero, sub_self]

/-- The function lies above its tangent. -/
theorem le_threeHalvesExcess (hw : 0 ≤ w) (hx : 0 ≤ x) :
    3 / 2 * √w * x ≤ threeHalvesExcess w x := by
  set a := √(w + x) with ha
  set b := √w with hb
  have a2 : a ^ 2 = w + x := sq_sqrt (add_nonneg hw hx)
  have b2 : b ^ 2 = w := sq_sqrt hw
  have key : 0 ≤ (a - b) ^ 2 * (a + b / 2) :=
    mul_nonneg (sq_nonneg _)
      (add_nonneg (sqrt_nonneg _) (div_nonneg (sqrt_nonneg _) zero_le_two))
  have e : threeHalvesExcess w x - 3 / 2 * b * x = (a - b) ^ 2 * (a + b / 2) := by
    have hx' : x = a ^ 2 - b ^ 2 := by rw [a2, b2]; ring
    rw [threeHalvesExcess, ← ha, ← hb, ← a2, ← b2, hx']
    ring
  linarith

theorem continuous_threeHalvesExcess (w : ℝ) : Continuous (threeHalvesExcess w) := by
  unfold threeHalvesExcess
  fun_prop

theorem hasDerivAt_threeHalvesExcess_zero (hw : 0 < w) :
    HasDerivAt (threeHalvesExcess w) (3 / 2 * √w) 0 := by
  have h0 : HasDerivAt (fun x => w + x) 1 0 := (hasDerivAt_id 0).const_add w
  have h := (h0.mul (h0.sqrt (by rw [add_zero]; exact hw.ne'))).sub_const (w * √w)
  refine h.congr_deriv ?_
  have s : 0 < √w := sqrt_pos.2 hw
  have s2 := sq_sqrt hw.le
  rw [add_zero]
  field_simp
  linear_combination -s2

private theorem integrableOn_mul_exp_neg_mul {k : ℝ} (hk : 0 < k) :
    IntegrableOn (fun x => x * exp (-(k * x))) (Ioi 0) ∧
      ∫ x in Ioi 0, x * exp (-(k * x)) = (k ^ 2)⁻¹ := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi two_pos hk
  have e : (2 : ℝ) - 1 = 1 := by norm_num
  have g : Gamma 2 = 1 := by simp
  simp only [e, rpow_one, g, mul_one, rpow_two, one_div, inv_pow] at h
  exact ⟨Integrable.of_integral_ne_zero (by rw [h]; positivity), h⟩

private theorem mul_exp_threeHalves_le (hw : 0 ≤ w) (hl : 0 ≤ l) (hx : 0 ≤ x) :
    x * exp (-(l * threeHalvesExcess w x)) ≤ x * exp (-(3 / 2 * √w * l * x)) := by
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) hx
  exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left (le_threeHalvesExcess hw hx) hl)

theorem integrableOn_mul_exp_threeHalves (hw : 0 < w) (hl : 0 < l) :
    IntegrableOn (fun x => x * exp (-(l * threeHalvesExcess w x))) (Ioi 0) := by
  have k : 0 < 3 / 2 * √w * l := mul_pos (mul_pos (by norm_num) (sqrt_pos.2 hw)) hl
  have := continuous_threeHalvesExcess w
  refine (integrableOn_mul_exp_neg_mul k).1.mono'
    (Continuous.aestronglyMeasurable (by fun_prop))
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x (hx : 0 < x) => ?_))
  rw [norm_of_nonneg (mul_nonneg hx.le (exp_pos _).le)]
  exact mul_exp_threeHalves_le hw.le hl.le hx.le

/-- The upper bound `(3√w l/2)^{-2}`. -/
theorem integral_mul_exp_threeHalves_le (hw : 0 < w) (hl : 0 < l) :
    ∫ x in Ioi 0, x * exp (-(l * threeHalvesExcess w x)) ≤ ((3 / 2 * √w * l) ^ 2)⁻¹ := by
  have k : 0 < 3 / 2 * √w * l := mul_pos (mul_pos (by norm_num) (sqrt_pos.2 hw)) hl
  rw [← (integrableOn_mul_exp_neg_mul k).2]
  exact setIntegral_mono_on (integrableOn_mul_exp_threeHalves hw hl)
    (integrableOn_mul_exp_neg_mul k).1 measurableSet_Ioi
    fun x (hx : 0 < x) => mul_exp_threeHalves_le hw.le hl.le hx.le

/-- **Laplace's method**: `(3√w l/2)² ∫₀^∞ x e^{-l((w+x)^{3/2} - w^{3/2})} dx → 1`. -/
theorem tendsto_integral_mul_exp_threeHalves (hw : 0 < w) :
    Tendsto (fun l => (3 / 2 * √w * l) ^ 2 *
      ∫ x in Ioi 0, x * exp (-(l * threeHalvesExcess w x))) atTop (𝓝 1) := by
  set c := 3 / 2 * √w with hc
  have c0 : 0 < c := mul_pos (by norm_num) (sqrt_pos.2 hw)
  have limit : Tendsto (fun l => ∫ u in Ioi (0 : ℝ),
      u * exp (-(l * threeHalvesExcess w (u / (c * l))))) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), u * exp (-(1 * u)))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => u * exp (-(1 * u)))
      (Eventually.of_forall fun l => ?_) ?_ (integrableOn_mul_exp_neg_mul one_pos).1 ?_
    · have := continuous_threeHalvesExcess w
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · filter_upwards [eventually_gt_atTop 0] with l hl
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u (hu : 0 < u) => ?_)
      rw [norm_of_nonneg (mul_nonneg hu.le (exp_pos _).le)]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) hu.le
      have h := mul_le_mul_of_nonneg_left
        (le_threeHalvesExcess hw.le (div_nonneg hu.le (mul_pos c0 hl).le)) hl.le
      refine le_of_eq_of_le ?_ h
      rw [← hc]
      field_simp
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u (hu : 0 < u) => ?_)
      have inner : Tendsto (fun l : ℝ => u / (c * l)) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2
          ⟨(tendsto_id.const_mul_atTop c0).const_div_atTop u, ?_⟩
        filter_upwards [eventually_gt_atTop 0] with l hl
        exact (div_pos hu (mul_pos c0 hl)).ne'
      have slope := (hasDerivAt_threeHalvesExcess_zero hw).tendsto_slope_zero.comp inner
      have main : Tendsto (fun l => l * threeHalvesExcess w (u / (c * l))) atTop (𝓝 u) := by
        have h := slope.const_mul (u / c)
        rw [← hc, div_mul_cancel₀ _ c0.ne'] at h
        refine h.congr' ((eventually_gt_atTop 0).mono fun l hl => ?_)
        simp only [Function.comp_apply, zero_add, threeHalvesExcess_zero, sub_zero, smul_eq_mul]
        field_simp
      exact (main.neg.rexp.const_mul u).trans_eq (by rw [one_mul])
  rw [(integrableOn_mul_exp_neg_mul one_pos).2, one_pow, inv_one] at limit
  refine limit.congr' ((eventually_gt_atTop 0).mono fun l hl => ?_)
  have k : 0 < c * l := mul_pos c0 hl
  have h := integral_comp_mul_right_Ioi
    (fun u => u * exp (-(l * threeHalvesExcess w (u / (c * l))))) 0 k
  simp only [mul_div_cancel_right₀ _ k.ne', zero_mul, smul_eq_mul] at h
  have h' : ∫ x in Ioi (0 : ℝ), x * (c * l) * exp (-(l * threeHalvesExcess w x))
      = (c * l) * ∫ x in Ioi (0 : ℝ), x * exp (-(l * threeHalvesExcess w x)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
  rw [h'] at h
  have final : ∫ u in Ioi (0 : ℝ), u * exp (-(l * threeHalvesExcess w (u / (c * l))))
      = (c * l) ^ 2 * ∫ x in Ioi (0 : ℝ), x * exp (-(l * threeHalvesExcess w x)) := by
    rw [sq, mul_assoc (c * l), h, mul_inv_cancel_left₀ k.ne']
  exact final

end PhysicsMath.Mathematics
