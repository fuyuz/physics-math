module

public import PhysicsMath.StatisticalMechanics.IdealGases.ClassicalGas

/-!
# Example: a gas in the unit cube

The assumptions of the classical gas are satisfiable: particles in the unit cube, with `M = h = 1`,
at `β = 1`.
-/

@[expose] public section

open Real MeasureTheory PhysicsMath.StatisticalMechanics.GrandCanonical

namespace PhysicsMath.StatisticalMechanics.IdealGases.Examples

/-- The unit cube. -/
def unitCube : Set (Fin 3 → ℝ) :=
  Set.univ.pi fun _ => Set.Icc 0 1

theorem volume_unitCube : volume unitCube = 1 := by
  rw [unitCube, volume_pi_pi]
  simp

/-- `N` particles in the unit cube have an equilibrium state with energy `(3/2) N`. -/
theorem isEquilibrium_unitCube (N : ℕ) :
    IsEquilibrium (gasMeasure N 1 unitCube) (gasEnergy 1) (3 / 2 * N)
      (gasDensity N 1 1 1 unitCube) := by
  have hV : volume unitCube ≠ 0 := by simp [volume_unitCube]
  have hΛ : volume unitCube ≠ ⊤ := by simp [volume_unitCube]
  have h := isEquilibrium_classicalGas (N := N) one_pos one_pos one_pos hV hΛ
  rwa [meanEnergy_classicalGas one_pos one_pos one_pos hV hΛ, inv_one, mul_one] at h

end PhysicsMath.StatisticalMechanics.IdealGases.Examples
