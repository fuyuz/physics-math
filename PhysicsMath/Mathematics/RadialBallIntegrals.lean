module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Radial integrals over balls of `ℝ³`

The integral of a radial function over a ball, its derivative with respect to a moving radius, and
the average of the square of a component of the vector over the directions. Pure mathematics; no
physical assumption is used.

## Main results
- `setIntegral_closedBall_norm`: `∫_{|p| ≤ R} f(|p|) d³p = 4π ∫₀^R r² f(r) dr`
- `hasDerivAt_integral_radius`: the derivative for a radius that depends on a parameter
- `integral_norm_mul_inner_sq`: `∫ g(|p|) (n·p)² d³p = (1/3) ∫ g(|p|) |p|² d³p`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Set Metric Real
open scoped RealInnerProductSpace

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- `∫_{|p| ≤ R} f(|p|) d³p = 4π ∫₀^R r² f(r) dr`. -/
theorem setIntegral_closedBall_norm (f : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ p in closedBall (0 : V) R, f ‖p‖ = 4 * π * ∫ r in (0 : ℝ)..R, r ^ 2 * f r := by
  have h1 : (closedBall (0 : V) R).indicator (fun p => f ‖p‖)
      = fun p : V => (Iic R).indicator f ‖p‖ := by
    funext p
    by_cases hp : ‖p‖ ≤ R
    · rw [indicator_of_mem (mem_closedBall_zero_iff.2 hp), indicator_of_mem (mem_Iic.2 hp)]
    · rw [indicator_of_notMem (mt mem_closedBall_zero_iff.1 hp),
        indicator_of_notMem (mt mem_Iic.1 hp)]
  have hball : volume.real (ball (0 : V) 1) = π * 4 / 3 := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal (by positivity)]
  have h2 : ∫ r in Ioi (0 : ℝ), r ^ 2 • (Iic R).indicator f r
      = ∫ r in (0 : ℝ)..R, r ^ 2 * f r := by
    have h : (fun r : ℝ => r ^ 2 • (Iic R).indicator f r)
        = (Iic R).indicator fun r => r ^ 2 * f r := by
      funext r
      by_cases hr : r ∈ Iic R
      · rw [indicator_of_mem hr, indicator_of_mem hr, smul_eq_mul]
      · rw [indicator_of_notMem hr, indicator_of_notMem hr, smul_zero]
    rw [h, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
      intervalIntegral.integral_of_le hR]
  rw [← integral_indicator measurableSet_closedBall, h1, integral_fun_norm_addHaar volume,
    finrank_euclideanSpace_fin, hball, show 3 - 1 = 2 from rfl, h2, nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- A measurable and bounded function is integrable over the sublevel sets of a function that is
at least the norm. -/
theorem integrableOn_sublevel_of_bounded {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasureSpace X] [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts (volume : Measure X)]
    {total density : X → ℝ} (ht : ∀ p, ‖p‖ ≤ total p) (hd : Measurable density) {C : ℝ}
    (hC : ∀ p, ‖density p‖ ≤ C) (E : ℝ) : IntegrableOn density {p | total p ≤ E} := by
  have hsub : {p | total p ≤ E} ⊆ closedBall (0 : X) E := fun p hp =>
    mem_closedBall_zero_iff.2 ((ht p).trans hp)
  refine IntegrableOn.mono_set ?_ hsub
  exact Measure.integrableOn_of_bounded measure_closedBall_lt_top.ne hd.aestronglyMeasurable
    (ae_of_all _ hC)

/-- **The derivative of a radial integral over a ball of radius `R E`**: `4π R² f(R) R'`. -/
theorem hasDerivAt_integral_radius {f R : ℝ → ℝ} (hf : Continuous fun r => r ^ 2 * f r)
    {E R' : ℝ} (hR : HasDerivAt R R' E) :
    HasDerivAt (fun x => 4 * π * ∫ r in (0 : ℝ)..R x, r ^ 2 * f r)
      (4 * π * (R E ^ 2 * f (R E) * R')) E :=
  (((hf.integral_hasStrictDerivAt 0 (R E)).hasDerivAt).comp E hR).const_mul (4 * π)

/-- **The average over the directions**: `∫ g(|p|) (n·p)² d³p = (1/3) ∫ g(|p|) |p|² d³p` for a
unit vector `n`. -/
theorem integral_norm_mul_inner_sq {g : ℝ → ℝ} (hg : Measurable g)
    (hint : Integrable fun p : V => g ‖p‖ * ‖p‖ ^ 2) {n : V} (hn : ‖n‖ = 1) :
    ∫ p : V, g ‖p‖ * ⟪n, p⟫ ^ 2 = (1 / 3) * ∫ p : V, g ‖p‖ * ‖p‖ ^ 2 := by
  have hi : ∀ u : V, ‖u‖ = 1 → Integrable fun p : V => g ‖p‖ * ⟪u, p⟫ ^ 2 := by
    intro u hu
    refine hint.mono ((hg.comp measurable_norm).mul
      ((Continuous.measurable (by fun_prop)).pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_norm]
    have h : ‖⟪u, p⟫‖ ≤ ‖p‖ := by
      simpa [hu] using norm_inner_le_norm (𝕜 := ℝ) u p
    gcongr
  set e : Fin 3 → V := fun i => EuclideanSpace.single i 1 with he
  have he1 : ∀ i, ‖e i‖ = 1 := fun i => by simp [he]
  have hrot : ∀ i, ∫ p : V, g ‖p‖ * ⟪e i, p⟫ ^ 2 = ∫ p : V, g ‖p‖ * ⟪n, p⟫ ^ 2 := by
    intro i
    set φ := (ℝ ∙ (n - e i))ᗮ.reflection with hφ
    have hφn : φ n = e i := Submodule.reflection_sub (by rw [hn, he1])
    rw [← φ.measurePreserving.integral_comp φ.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [← hφn, φ.norm_map, φ.inner_map_map]
  have hsum : ∀ p : V, ∑ i, g ‖p‖ * ⟪e i, p⟫ ^ 2 = g ‖p‖ * ‖p‖ ^ 2 := by
    intro p
    rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
    simp [he, EuclideanSpace.inner_single_left]
  have h3 : ∫ p : V, g ‖p‖ * ‖p‖ ^ 2 = 3 * ∫ p : V, g ‖p‖ * ⟪n, p⟫ ^ 2 := by
    simp only [← hsum]
    rw [integral_finsetSum _ fun i _ => hi (e i) (he1 i)]
    simp only [hrot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [h3]
  ring

end PhysicsMath.Mathematics
