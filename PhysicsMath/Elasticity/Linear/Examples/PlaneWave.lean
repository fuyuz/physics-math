module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Elasticity.Linear.Waves

/-!
# Example: a transverse wave

The displacement `u(t, x) = (0, sin (x₁ - t), 0)` in the body with `ρ = lam = mu = 1` makes the
action stationary. Together with `isQuadraticEnergy_hookeEnergy`, `isRotationFree_hookeEnergy` and
`isIsotropicEnergy_hookeEnergy` this shows that the postulates of linear elasticity are consistent.
The energy is stable, since `mu > 0` and `3 lam + 2 mu > 0`.
-/

@[expose] public section

open PhysicsMath.ContinuumMechanics
open scoped ContDiff

namespace PhysicsMath.Elasticity.Linear

/-- A transverse sine wave in the direction `e₁`, polarized along `e₂`, is a stationary
displacement. -/
theorem isStationary_sineWave :
    IsStationary 1 (hookeEnergy 1 1) 0 (planeWave Real.sin ![1, 0, 0] 1 ![0, 1, 0]) := by
  have hf : ContDiff ℝ 2 Real.sin := Real.contDiff_sin
  have hf'' : ∃ s, deriv (deriv Real.sin) s ≠ 0 := by
    refine ⟨Real.pi / 2, ?_⟩
    rw [Real.deriv_sin, Real.deriv_cos']
    simp
  have hk : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 := by
    simp [dotProduct, Fin.sum_univ_three]
  have ha : (![0, 1, 0] : Fin 3 → ℝ) ≠ 0 := fun h => by simpa using congrFun h 1
  have hak : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, 1, 0] = 0 := by
    simp [dotProduct, Fin.sum_univ_three]
  exact (isStationary_iff_solvesNavierCauchy continuous_const).2
    ((transverse_iff one_ne_zero hf hf'' hk ha hak).2 (by norm_num))

end PhysicsMath.Elasticity.Linear
