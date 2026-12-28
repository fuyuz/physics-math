module

public import PhysicsMath.Electromagnetism.Maxwell.ThreeVector

/-!
# Poynting's theorem

For every solution of Maxwell's equations the energy density `u = (|E|² + |B|²)/2` and the
energy flux `S = E × B` satisfy the local balance `∂_t u + ∇ · S = -j · E`: energy leaves a
region through its boundary or as work done on the charges.

## Physical assumptions
- The field equations `SolvesMaxwell`, which follow from stationary action.

## Main definitions
- `energyDensity`, `poyntingVector`

## Main results
- `poynting`: Poynting's theorem

## References
- J. D. Jackson, *Classical Electrodynamics*, 3rd ed., §6.7
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell
open scoped ContDiff

namespace PhysicsMath.Electromagnetism.Radiation

/-- The energy density `u = (|E|² + |B|²)/2` of the field. -/
noncomputable def energyDensity (A : Potential) (x : FourVector) : ℝ :=
  (∑ i, electricField A x i ^ 2 + ∑ i, magneticField A x i ^ 2) / 2

/-- The Poynting vector `S = E × B`, the energy flux of the field. -/
noncomputable def poyntingVector (A : Potential) (x : FourVector) : Fin 3 → ℝ :=
  ![electricField A x 1 * magneticField A x 2 - electricField A x 2 * magneticField A x 1,
    electricField A x 2 * magneticField A x 0 - electricField A x 0 * magneticField A x 2,
    electricField A x 0 * magneticField A x 1 - electricField A x 1 * magneticField A x 0]

variable {A : Potential} {J : Current}

theorem contDiff_electricField {n : ℕ∞ω} (hA : ContDiff ℝ (n + 1) A) (i : Fin 3) :
    ContDiff ℝ n fun x => electricField A x i :=
  contDiff_fieldStrength hA _ _

theorem contDiff_magneticField {n : ℕ∞ω} (hA : ContDiff ℝ (n + 1) A) (i : Fin 3) :
    ContDiff ℝ n fun x => magneticField A x i := by
  fin_cases i <;> exact contDiff_fieldStrength hA _ _

theorem contDiff_energyDensity (hA : ContDiff ℝ 2 A) : ContDiff ℝ 1 (energyDensity A) :=
  ((ContDiff.sum fun i _ => (contDiff_electricField (n := 1) hA i).pow 2).add
    (ContDiff.sum fun i _ => (contDiff_magneticField (n := 1) hA i).pow 2)).div_const _

theorem contDiff_poyntingVector (hA : ContDiff ℝ 2 A) (i : Fin 3) :
    ContDiff ℝ 1 fun x => poyntingVector A x i := by
  have hE := fun i => contDiff_electricField (n := 1) hA i
  have hB := fun i => contDiff_magneticField (n := 1) hA i
  fin_cases i <;> exact ((hE _).mul (hB _)).sub ((hE _).mul (hB _))

/-- **Poynting's theorem** `∂_t u + ∇ · (E × B) = -j · E`. -/
theorem poynting (h : SolvesMaxwell J A) (x : FourVector) :
    partialDeriv 0 (energyDensity A) x + spatialDiv (poyntingVector A) x
      = -∑ i, currentDensity J x i * electricField A x i := by
  have hE : DifferentiableAt ℝ (electricField A) x := differentiableAt_pi.2 fun i =>
    (contDiff_electricField (n := 1) h.contDiff i).differentiable one_ne_zero x
  have hB : DifferentiableAt ℝ (magneticField A) x := differentiableAt_pi.2 fun i =>
    (contDiff_magneticField (n := 1) h.contDiff i).differentiable one_ne_zero x
  have hu : energyDensity A = fun y => (electricField A y ⬝ᵥ ((1 : ℝ) • electricField A y)
      + magneticField A y ⬝ᵥ ((1 : ℝ) • magneticField A y)) / 2 := by
    funext y
    simp only [energyDensity, dotProduct, one_smul, sq]
  have hS : poyntingVector A = fun y => electricField A y ⨯₃ magneticField A y := by
    funext y
    rw [cross_apply, poyntingVector]
  rw [hu, hS]
  exact poynting_of_ampere_faraday (j := currentDensity J) hE hB
    (fun i => by rw [one_mul]; exact h.ampere x i)
    (fun i => by rw [one_mul]; exact faraday h.contDiff x i)

end PhysicsMath.Electromagnetism.Radiation
