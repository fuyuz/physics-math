module

public import PhysicsMath.Electromagnetism.MovingCharge.Fields
public import PhysicsMath.Mathematics.SphereDoppler

/-!
# Gauss's law for a moving charge

The signal that leaves the charge at the time `s` reaches the sphere `|x - r(s)| = ρ` at the time
`s + ρ`, all of it at once. On this sphere the acceleration part of the electric field is
tangential, and the flux of the field is `q` for every radius `ρ > 0` and every velocity, because
`∮ (1 - v²)/κ² dΩ = 4π`.

The sphere is centred at the retarded position of the charge, not at its position at the time
`s + ρ`, which is inside.

## Physical assumptions
- None beyond the Maxwell theory. The path is slower than light by a fixed margin.

## Main definitions
- `lightSphereEvent r s ρ n`: the event `(s + ρ, r(s) + ρ n)`

## Main results
- `retardedTime_lightSphereEvent`
- `sphereFlux_electricField_movingPotential`: the flux is `q`

## References
- J. D. Jackson, *Classical Electrodynamics*, 3rd ed., ch. 14
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §63
-/

@[expose] public section

open MeasureTheory Matrix Metric PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell PhysicsMath.Electromagnetism.Electrostatics
open scoped Real

namespace PhysicsMath.Electromagnetism.MovingCharge

variable {r : ℝ → Space} {β q s ρ : ℝ} {n : Space}

/-- The event at which the signal that leaves the charge at the time `s` in the direction `n` is
at the distance `ρ`. -/
def lightSphereEvent (r : ℝ → Space) (s ρ : ℝ) (n : Space) : FourVector :=
  Fin.cons (s + ρ) (r s + ρ • n)

theorem radius_eq_one (hn : n ⬝ᵥ n = 1) : radius n = 1 := by
  rw [radius, radiusSq_eq_dotProduct, hn, Real.sqrt_one]

theorem SlowerThanLight.retardedTime_lightSphereEvent (h : SlowerThanLight r β) (hρ : 0 ≤ ρ)
    (hn : n ⬝ᵥ n = 1) : retardedTime r (lightSphereEvent r s ρ n) = s := by
  refine h.retardedTime_eq ?_
  rw [lightSphereEvent, spatial_cons, Fin.cons_zero, add_sub_cancel_left, add_sub_cancel_left,
    radius_smul, abs_of_nonneg hρ, radius_eq_one hn, mul_one]

theorem SlowerThanLight.retardedSeparation_lightSphereEvent (h : SlowerThanLight r β)
    (hρ : 0 ≤ ρ) (hn : n ⬝ᵥ n = 1) :
    retardedSeparation r (lightSphereEvent r s ρ n) = ρ • n := by
  rw [retardedSeparation, h.retardedTime_lightSphereEvent hρ hn, lightSphereEvent, spatial_cons,
    add_sub_cancel_left]

/-- These events are away from the path. -/
theorem SlowerThanLight.lightSphereEvent_ne_path (h : SlowerThanLight r β) (hρ : 0 < ρ)
    (hn : n ⬝ᵥ n = 1) :
    spatial (lightSphereEvent r s ρ n) ≠ r (lightSphereEvent r s ρ n 0) := by
  intro heq
  have h1 := h.radius_sub_le s (s + ρ)
  rw [add_sub_cancel_left, abs_of_pos hρ] at h1
  have h2 : r (s + ρ) - r s = ρ • n := by
    rw [lightSphereEvent, spatial_cons, Fin.cons_zero] at heq
    rw [← heq, add_sub_cancel_left]
  rw [h2, radius_smul, abs_of_pos hρ, radius_eq_one hn, mul_one] at h1
  nlinarith [h.lt_one]

theorem SlowerThanLight.radius_velocity_lt_one (h : SlowerThanLight r β) (s : ℝ) :
    radius (deriv r s) < 1 :=
  (h.speed_le s).trans_lt h.lt_one

/-- The electric field on the light sphere. -/
theorem SlowerThanLight.electricField_lightSphereEvent (h : SlowerThanLight r β) (hρ : 0 < ρ)
    (hn : n ⬝ᵥ n = 1) :
    electricField (movingPotential q r) (lightSphereEvent r s ρ n)
      = lwElectricField q (ρ • n) (deriv r s) (deriv (deriv r) s) := by
  rw [electricField_movingPotential h (h.lightSphereEvent_ne_path hρ hn),
    h.retardedSeparation_lightSphereEvent hρ.le hn, h.retardedTime_lightSphereEvent hρ.le hn]

/-- The radial component of the field does not contain the acceleration. -/
theorem lwElectricField_dotProduct (q : ℝ) (hρ : 0 < ρ) (hn : n ⬝ᵥ n = 1) {v : Space}
    (hv : radius v < 1) (a : Space) :
    lwElectricField q (ρ • n) v a ⬝ᵥ n
      = q / (4 * π) * (1 - v ⬝ᵥ v) / ρ ^ 2 * (1 - n ⬝ᵥ v)⁻¹ ^ 2 := by
  have hκ : (1 : ℝ) - n ⬝ᵥ v ≠ 0 :=
    ((sub_pos.2 hv).trans_le (one_sub_radius_le_one_sub_dotProduct hn v)).ne'
  have hr : radius (ρ • n) = ρ := by
    rw [radius_smul, abs_of_pos hρ, radius_eq_one hn, mul_one]
  have hD : radius (ρ • n) - (ρ • n) ⬝ᵥ v = ρ * (1 - n ⬝ᵥ v) := by
    rw [hr, smul_dotProduct, smul_eq_mul]
    ring
  have hRa : (ρ • n) ⬝ᵥ a = ρ * (n ⬝ᵥ a) := by rw [smul_dotProduct, smul_eq_mul]
  rw [lwElectricField, hD, hr, hRa]
  simp only [smul_dotProduct, sub_dotProduct, smul_eq_mul, hn, dotProduct_comm v n,
    dotProduct_comm a n]
  have := Real.pi_pos.ne'
  have := hρ.ne'
  generalize n ⬝ᵥ v = c at hκ ⊢
  field_simp
  ring

/-- The flux through a sphere around any point as an integral over the surface measure. -/
theorem sphereFlux_eq_integral_sphereMeasure_center (E : Space → Space) (c : Space) (R : ℝ) :
    sphereFlux E c R = R ^ 2 * ∫ n, E (c + R • n) ⬝ᵥ n ∂sphereMeasure 3 := by
  have h : MeasurableEmbedding fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      WithLp.ofLp (n : EuclideanSpace ℝ (Fin 3)) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding.comp
      (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet)
  rw [sphereMeasure, h.integral_map, sphereFlux]
  simp only [dotProduct]

/-- **Gauss's law for a moving charge**: at the time `s + ρ` the flux of the electric field through
the sphere of radius `ρ` around the position of the charge at the time `s` is `q`. -/
theorem sphereFlux_electricField_movingPotential (h : SlowerThanLight r β) (q s : ℝ)
    (hρ : 0 < ρ) :
    sphereFlux (fun y => electricField (movingPotential q r) (Fin.cons (s + ρ) y)) (r s) ρ
      = q := by
  set v := deriv r s with hv
  have hv1 : radius v < 1 := h.radius_velocity_lt_one s
  have hae : ∀ᵐ n ∂sphereMeasure 3,
      electricField (movingPotential q r) (Fin.cons (s + ρ) (r s + ρ • n)) ⬝ᵥ n
        = q / (4 * π) * (1 - v ⬝ᵥ v) / ρ ^ 2 * (1 - n ⬝ᵥ v)⁻¹ ^ 2 := by
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    have e := h.electricField_lightSphereEvent (q := q) (s := s) hρ hn
    rw [lightSphereEvent] at e
    rw [e, lwElectricField_dotProduct q hρ hn hv1]
  rw [sphereFlux_eq_integral_sphereMeasure_center, integral_congr_ae hae, integral_const_mul,
    integral_sphere_doppler_sq hv1]
  have h1 : 1 - v ⬝ᵥ v ≠ 0 := (sub_pos.2 (dotProduct_self_lt_one hv1)).ne'
  have := Real.pi_pos.ne'
  have := hρ.ne'
  field_simp

end PhysicsMath.Electromagnetism.MovingCharge
