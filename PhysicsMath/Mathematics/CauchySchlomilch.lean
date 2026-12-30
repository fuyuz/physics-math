module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The transformation of Cauchy and Schlömilch

For `c > 0` and an even function `g` that is integrable on the line,
`∫₀^∞ g(x - c/x) dx = (1/2) ∫ g`. Pure analysis; no physical assumption is used.

## Main results
- `integral_Ioi_comp_sub_div`
-/

@[expose] public section

open MeasureTheory Set

namespace PhysicsMath.Mathematics

/-- **Cauchy–Schlömilch**: `∫₀^∞ g(x - c/x) dx = (∫ g)/2` for an even integrable `g`. -/
theorem integral_Ioi_comp_sub_div {g : ℝ → ℝ} (hg : Continuous g) (hi : Integrable g)
    (heven : ∀ x, g (-x) = g x) {c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi (0 : ℝ), g (x - c / x) = (∫ x, g x) / 2 := by
  have hdu : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x => x - c / x) (1 + c / x ^ 2)
      (Ioi 0) x := fun x hx => by
    refine (((hasDerivAt_id' x).sub
      ((hasDerivAt_inv (ne_of_gt hx)).const_mul c)).congr_deriv ?_).hasDerivWithinAt
    ring
  have hdv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x => c / x) (-(c / x ^ 2)) (Ioi 0) x :=
    fun x hx => by
      refine (((hasDerivAt_inv (ne_of_gt hx)).const_mul c).congr_deriv ?_).hasDerivWithinAt
      ring
  have hmono : StrictMonoOn (fun x => x - c / x) (Ioi 0) := fun a ha b _ hab => by
    have : c / b ≤ c / a := div_le_div_of_nonneg_left hc.le ha hab.le
    dsimp only
    linarith
  have hinj : InjOn (fun x => c / x) (Ioi 0) := fun a _ b _ h => by
    simpa [div_eq_mul_inv, hc.ne'] using h
  have himu : (fun x => x - c / x) '' Ioi 0 = univ := by
    refine eq_univ_of_forall fun y => ?_
    have hs : |y| < √(y ^ 2 + 4 * c) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    have hx : 0 < (y + √(y ^ 2 + 4 * c)) / 2 := by linarith [neg_abs_le y]
    refine ⟨_, hx, ?_⟩
    have h2 := Real.sq_sqrt (show 0 ≤ y ^ 2 + 4 * c by positivity)
    have h3 : c / ((y + √(y ^ 2 + 4 * c)) / 2) = (y + √(y ^ 2 + 4 * c)) / 2 - y := by
      rw [div_eq_iff hx.ne']
      linear_combination (-1 / 4 : ℝ) * h2
    simp only [h3, sub_sub_cancel]
  have himv : (fun x => c / x) '' Ioi 0 = Ioi 0 := by
    refine Subset.antisymm (image_subset_iff.2 fun x hx => div_pos hc hx) fun y hy => ?_
    exact ⟨c / y, div_pos hc hy, div_div_cancel₀ hc.ne'⟩
  have habs : ∀ x : ℝ, |1 + c / x ^ 2| = 1 + c / x ^ 2 := fun x =>
    abs_of_nonneg (by positivity)
  have h1 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hdu hmono.injOn g
  have i1 := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hdu
    hmono.injOn g).1 (by rw [himu]; exact hi.integrableOn)
  rw [himu, Measure.restrict_univ] at h1
  simp only [habs, smul_eq_mul] at h1 i1
  have hm : AEStronglyMeasurable (fun x => g (x - c / x)) (volume.restrict (Ioi 0)) :=
    (hg.measurable.comp (measurable_id.sub (measurable_const.div measurable_id))
      ).aestronglyMeasurable
  have i2 : IntegrableOn (fun x => g (x - c / x)) (Ioi 0) := by
    refine Integrable.mono i1 hm (ae_of_all _ fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ 1 + c / x ^ 2 by positivity)]
    exact le_mul_of_one_le_left (norm_nonneg _)
      (le_add_of_nonneg_right (by positivity))
  have i3 : IntegrableOn (fun x => c / x ^ 2 * g (x - c / x)) (Ioi 0) :=
    (i1.sub i2).congr (ae_of_all _ fun x => by simp only [Pi.sub_apply]; ring)
  have h2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hdv hinj
    (fun x => g (x - c / x))
  rw [himv] at h2
  have h3 : ∫ x in Ioi (0 : ℝ), |(-(c / x ^ 2))| • g (c / x - c / (c / x))
      = ∫ x in Ioi (0 : ℝ), c / x ^ 2 * g (x - c / x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [abs_neg, abs_of_nonneg (show 0 ≤ c / x ^ 2 by positivity), smul_eq_mul,
      div_div_cancel₀ hc.ne']
    rw [← neg_sub x, heven]
  have h4 : (fun x => (1 + c / x ^ 2) * g (x - c / x))
      = fun x => g (x - c / x) + c / x ^ 2 * g (x - c / x) := funext fun x => by ring
  rw [h1, h4, integral_add i2 i3, ← h3, ← h2, add_self_div_two]

end PhysicsMath.Mathematics
