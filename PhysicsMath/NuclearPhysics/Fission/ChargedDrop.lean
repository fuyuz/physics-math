module

public import PhysicsMath.Mathematics.EllipsoidArea
public import PhysicsMath.Mathematics.EllipsoidPairIntegral
public import PhysicsMath.Mathematics.NewtonPotential

/-!
# The charged drop of Bohr and Wheeler: Coulomb energy and area of an ellipsoid

A nucleus is described as a drop of incompressible liquid that carries its charge uniformly. It is
deformed to an ellipsoid `A(B)`, the image of the ball `B` of radius `R` under a matrix `A` with
`|det A| = 1`, which has the same volume. Its Coulomb energy is that of the ball times the average
of `1/|An|` over the unit sphere, and its surface is that of the ball times the average of
`|A⁻ᵀn|`.

Units with `ε₀ = 1`: the potential of a point charge `Q` is `Q/(4πr)`.

## Physical assumptions
- **Input that describes a model**: the charge is spread uniformly over the drop, the drop is
  incompressible, and its energy is the electrostatic energy of the charge plus a surface tension
  times the area.
- Electrostatics, through the potential `newtonPotential` of a charge density.

## Main definitions
- `ellipsoid A R`, `coulombEnergy ρ`, `uniformCharge S Q`
- `ChargedDrop`, `ChargedDrop.coulomb`, `ChargedDrop.surface`, `ChargedDrop.energy`

## Main results
- `volume_ellipsoid`: the deformations preserve the volume
- `coulombEnergy_ball`: `(3/5) Q²/(4πR)`
- `ChargedDrop.coulomb_eq`: `E_C ⟨1/|An|⟩`
- `ChargedDrop.surface_eq`: `E_S ⟨|A⁻ᵀn|⟩`, from the area of the parametrized surface

## Not covered
Shapes other than ellipsoids (the multipoles of higher order), the rounding of the surface,
compression of the nuclear matter, and the dynamics of the drop.

## References
- N. Bohr, J. A. Wheeler, *The Mechanism of Nuclear Fission*, Phys. Rev. **56**, 426 (1939),
  doi 10.1103/PhysRev.56.426
-/

@[expose] public section

open MeasureTheory Set Real Matrix PhysicsMath.Mathematics
open scoped Matrix

namespace PhysicsMath.NuclearPhysics

variable {A : Matrix (Fin 3) (Fin 3) ℝ} {R Q : ℝ}

/-- The ellipsoid `A(B)`, the image of the ball `B` of radius `R` about the origin. -/
def ellipsoid (A : Matrix (Fin 3) (Fin 3) ℝ) (R : ℝ) : Set Space3 :=
  (A *ᵥ ·) '' ball3 0 R

/-- The density of the charge `Q` spread uniformly over the set `S` of the volume of a ball of
radius `R`. -/
noncomputable def uniformCharge (S : Set Space3) (R Q : ℝ) : Space3 → ℝ :=
  S.indicator fun _ => Q / (4 * π / 3 * R ^ 3)

/-- The **electrostatic energy** `½ ∫ ρ φ` of a charge density, `φ` its Coulomb potential. -/
noncomputable def coulombEnergy (ρ : Space3 → ℝ) : ℝ :=
  1 / 2 * ∫ x, ρ x * newtonPotential ρ x

@[simp]
theorem ellipsoid_one (R : ℝ) : ellipsoid 1 R = ball3 0 R := by
  simp [ellipsoid]

theorem measurableSet_ellipsoid (hA : |A.det| = 1) (R : ℝ) :
    MeasurableSet (ellipsoid A R) := by
  have hA0 : A.det ≠ 0 := fun h => by simp [h] at hA
  have hm : Measurable fun x : Space3 => A *ᵥ x :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  exact (hm.measurableEmbedding (mulVec_injective_iff_isUnit.2
    ((isUnit_iff_isUnit_det A).2 hA0.isUnit))).measurableSet_image.2 (measurableSet_ball3 _ _)

/-- **The deformations preserve the volume.** -/
theorem volume_ellipsoid (hA : |A.det| = 1) (hR : 0 ≤ R) :
    volume (ellipsoid A R) = ENNReal.ofReal (4 * π / 3 * R ^ 3) := by
  have hA0 : A.det ≠ 0 := fun h => by simp [h] at hA
  have h : ellipsoid A R = (A⁻¹ *ᵥ ·) ⁻¹' ball3 0 R := by
    unfold ellipsoid
    refine congrFun (image_eq_preimage_of_inverse (fun x => ?_) fun x => ?_) _
    · rw [mulVec_mulVec, nonsing_inv_mul _ hA0.isUnit, one_mulVec]
    · rw [mulVec_mulVec, mul_nonsing_inv _ hA0.isUnit, one_mulVec]
  have hdet : |A⁻¹.det| = 1 := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv', abs_inv, hA, inv_one]
  rw [h, (measurePreserving_mulVec hdet).measure_preimage
    (measurableSet_ball3 _ _).nullMeasurableSet, volume_ball3 0 hR]

/-- The electrostatic energy of a uniform charge density on a set. -/
theorem coulombEnergy_indicator {S : Set Space3} (hS : MeasurableSet S) (c : ℝ) :
    coulombEnergy (S.indicator fun _ => c) = c ^ 2 / (8 * π) * pairIntegral S := by
  have h : ∀ x, newtonPotential (S.indicator fun _ => c) x
      = c / (4 * π) * ∫ y in S, (radius (x - y))⁻¹ := by
    intro x
    rw [newtonPotential, ← integral_indicator hS, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ S <;> simp [hy, newtonKernel]
    ring
  have h2 : ∀ x, S.indicator (fun _ => c) x * newtonPotential (S.indicator fun _ => c) x
      = S.indicator (fun x => c ^ 2 / (4 * π) * ∫ y in S, (radius (x - y))⁻¹) x := by
    intro x
    rw [h]
    by_cases hx : x ∈ S <;> simp [hx]
    ring
  rw [coulombEnergy, integral_congr_ae (ae_of_all _ h2), integral_indicator hS,
    integral_const_mul, pairIntegral]
  ring

/-- **The energy of the uniformly charged ball** is `(3/5) Q²/(4πR)`. -/
theorem coulombEnergy_ball (hR : 0 < R) (Q : ℝ) :
    coulombEnergy (uniformCharge (ball3 0 R) R Q) = 3 / 5 * (Q ^ 2 / (4 * π * R)) := by
  rw [uniformCharge, coulombEnergy_indicator (measurableSet_ball3 _ _), pairIntegral_ball3 hR]
  have := hR.ne'
  have := pi_ne_zero
  field_simp
  ring

/-- **The energy of the uniformly charged ellipsoid** is that of the ball times the average of
`1/|An|` over the unit sphere. -/
theorem coulombEnergy_ellipsoid (hR : 0 < R) (hA : |A.det| = 1) (Q : ℝ) :
    coulombEnergy (uniformCharge (ellipsoid A R) R Q)
      = 3 / 5 * (Q ^ 2 / (4 * π * R)) * inverseMean A := by
  rw [← coulombEnergy_ball hR, uniformCharge, uniformCharge,
    coulombEnergy_indicator (measurableSet_ellipsoid hA R),
    coulombEnergy_indicator (measurableSet_ball3 _ _), ellipsoid, pairIntegral_mulVec_ball3 hR hA,
    mul_assoc]

/-- A charged drop with a surface tension. -/
structure ChargedDrop where
  /-- The radius of the spherical drop. -/
  radius : ℝ
  /-- The charge. -/
  charge : ℝ
  /-- The surface tension. -/
  tension : ℝ
  /-- The radius is positive. -/
  radius_pos : 0 < radius
  /-- The drop is charged. -/
  charge_ne_zero : charge ≠ 0
  /-- The surface tension is positive. -/
  tension_pos : 0 < tension

/-- A drop of unit radius, charge and surface tension. -/
def ChargedDrop.example : ChargedDrop := ⟨1, 1, 1, one_pos, one_ne_zero, one_pos⟩

namespace ChargedDrop

variable (D : ChargedDrop)

/-- The Coulomb energy of the drop in the shape `A(B)`. -/
noncomputable def coulomb (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  coulombEnergy (uniformCharge (ellipsoid A D.radius) D.radius D.charge)

/-- The surface energy of the drop in the shape `A(B)`: the tension times the area of the
surface, parametrized as the image of the sphere. -/
noncomputable def surface (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  D.tension * surfaceArea fun θ φ => A *ᵥ sphereParam D.radius θ φ

/-- The energy of the drop in the shape `A(B)`. -/
noncomputable def energy (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  D.surface A + D.coulomb A

/-- The Coulomb energy `E_C = (3/5) Q²/(4πR)` of the spherical drop. -/
noncomputable def sphereCoulomb : ℝ :=
  3 / 5 * (D.charge ^ 2 / (4 * π * D.radius))

/-- The surface energy `E_S = 4πR² σ` of the spherical drop. -/
noncomputable def sphereSurface : ℝ :=
  D.tension * (4 * π * D.radius ^ 2)

theorem sphereCoulomb_pos : 0 < D.sphereCoulomb := by
  have h1 := D.radius_pos
  have h2 : 0 < D.charge ^ 2 := by
    have := D.charge_ne_zero
    positivity
  unfold sphereCoulomb
  positivity

theorem sphereSurface_pos : 0 < D.sphereSurface := by
  have h1 := D.radius_pos
  have h2 := D.tension_pos
  unfold sphereSurface
  positivity

/-- **Coulomb energy of the deformed drop**: `E_C ⟨1/|An|⟩`. -/
theorem coulomb_eq (hA : |A.det| = 1) : D.coulomb A = D.sphereCoulomb * inverseMean A :=
  coulombEnergy_ellipsoid D.radius_pos hA _

/-- **Surface energy of the deformed drop**: `E_S ⟨|A⁻ᵀn|⟩`. -/
theorem surface_eq (hA : |A.det| = 1) : D.surface A = D.sphereSurface * areaMean A := by
  have hA0 : A.det ≠ 0 := fun h => by simp [h] at hA
  rw [surface, surfaceArea_mulVec_sphereParam hA0, hA, sphereSurface]
  ring

theorem energy_eq (hA : |A.det| = 1) :
    D.energy A = D.sphereSurface * areaMean A + D.sphereCoulomb * inverseMean A := by
  rw [energy, D.surface_eq hA, D.coulomb_eq hA]

/-- The energy of the spherical drop. -/
theorem energy_one : D.energy 1 = D.sphereSurface + D.sphereCoulomb := by
  rw [D.energy_eq (by simp), areaMean_one, inverseMean_one, mul_one, mul_one]

end ChargedDrop

end PhysicsMath.NuclearPhysics
