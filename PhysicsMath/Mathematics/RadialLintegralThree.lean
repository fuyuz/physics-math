module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Lower integrals of radial functions in three dimensions

`∫ g(‖x‖) d³x = 4π ∫₀^∞ g(r) r² dr` for nonnegative `g`, and the average `⟨x₀²⟩ = |x|²/3` over the
directions. Pure analysis; no physical assumption is used.

## Main results
- `lintegral_fun_norm_three`
- `lintegral_fun_norm_mul_sq_apply`
-/

@[expose] public section

open MeasureTheory Set Measure Metric
open scoped ENNReal Real

namespace PhysicsMath.Mathematics

/-- **Polar coordinates** for the lower integral of a radial function. -/
theorem lintegral_fun_norm_three {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 3), g ‖x‖
      = ENNReal.ofReal (4 * π) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * g r := by
  set μ : Measure (EuclideanSpace ℝ (Fin 3)) := volume with hμ
  have dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have sphere_mass : μ.toSphere univ = ENNReal.ofReal (4 * π) := by
    rw [toSphere_apply_univ, dim, hμ, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one,
      one_pow, one_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    ring
  have h1 : ∫⁻ x, g ‖x‖ ∂μ
      = ∫⁻ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))), g ‖x.1‖ ∂μ.comap (↑) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl fun x => g ‖x‖,
      restrict_compl_singleton]
  have h2 : ∫⁻ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))), g ‖x.1‖ ∂μ.comap (↑)
      = ∫⁻ p, g p.2.1 ∂μ.toSphere.prod (volumeIoiPow 2) := by
    have h := (measurePreserving_homeomorphUnitSphereProd μ).lintegral_comp
      (f := fun p => g p.2.1) (hg.comp (measurable_subtypeVal.comp measurable_snd))
    simpa only [homeomorphUnitSphereProd_apply_snd_coe, dim, Nat.reduceSub] using h
  have h3 : ∫⁻ r, g r.1 ∂volumeIoiPow 2
      = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * g r := by
    rw [volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (g := fun r : Ioi (0 : ℝ) => g r.1) (hg.comp measurable_subtypeVal)]
    exact lintegral_subtype_comap measurableSet_Ioi fun r => ENNReal.ofReal (r ^ 2) * g r
  rw [h1, h2, lintegral_prod (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Ioi (0 : ℝ) =>
    g p.2.1) (hg.comp (measurable_subtypeVal.comp measurable_snd)).aemeasurable]
  simp only [h3, lintegral_const, sphere_mass, mul_comm (ENNReal.ofReal (4 * π))]

/-- **The average over the directions**: under a radial weight `x₀²` can be replaced by
`|x|²/3`. -/
theorem lintegral_fun_norm_mul_sq_apply {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 3), g ‖x‖ * ENNReal.ofReal (x 0 ^ 2)
      = ENNReal.ofReal (4 * π / 3) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 4) * g r := by
  set I := ∫⁻ x : EuclideanSpace ℝ (Fin 3), g ‖x‖ * ENNReal.ofReal (x 0 ^ 2) with hI
  have meas : ∀ i : Fin 3, Measurable fun x : EuclideanSpace ℝ (Fin 3) =>
      g ‖x‖ * ENNReal.ofReal (x i ^ 2) := fun i =>
    (hg.comp measurable_norm).mul (by fun_prop)
  -- all three coordinates give the same integral
  have same : ∀ i : Fin 3,
      ∫⁻ x : EuclideanSpace ℝ (Fin 3), g ‖x‖ * ENNReal.ofReal (x i ^ 2) = I := by
    intro i
    set R := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) i) with hR
    have h := R.measurePreserving.lintegral_comp (meas 0)
    rw [← hI] at h
    rw [← h]
    refine lintegral_congr fun x => ?_
    have c : R x 0 = x i := by
      simp [hR, Equiv.piCongrLeft', Equiv.swap_apply_left]
    rw [R.norm_map, c]
  have three : 3 * I = ∫⁻ x : EuclideanSpace ℝ (Fin 3), g ‖x‖ * ENNReal.ofReal (‖x‖ ^ 2) := by
    have sum : ∀ x : EuclideanSpace ℝ (Fin 3), g ‖x‖ * ENNReal.ofReal (‖x‖ ^ 2)
        = ∑ i, g ‖x‖ * ENNReal.ofReal (x i ^ 2) := by
      intro x
      rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _,
        EuclideanSpace.real_norm_sq_eq]
    simp only [sum]
    rw [lintegral_finsetSum _ fun i _ => meas i]
    simp only [same, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]
  have radial := lintegral_fun_norm_three (g := fun r => g r * ENNReal.ofReal (r ^ 2))
    (hg.mul (by fun_prop))
  rw [← three] at radial
  have e : ∀ r : ℝ, ENNReal.ofReal (r ^ 2) * (g r * ENNReal.ofReal (r ^ 2))
      = ENNReal.ofReal (r ^ 4) * g r := by
    intro r
    rw [mul_left_comm, ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]
    congr 2
    ring
  simp only [e] at radial
  have split : ENNReal.ofReal (4 * π) = 3 * ENNReal.ofReal (4 * π / 3) := by
    rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [split, mul_assoc] at radial
  exact (ENNReal.mul_right_inj three_ne_zero (ENNReal.ofNat_ne_top)).1 radial

end PhysicsMath.Mathematics
