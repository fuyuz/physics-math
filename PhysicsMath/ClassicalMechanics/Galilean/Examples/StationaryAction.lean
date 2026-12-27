module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PhysicsMath.ClassicalMechanics.Galilean.StationaryAction

/-!
# Example: uniform motion of a Galilean free particle

The Lagrangian `‖v‖²/2` has the symmetries of a free particle, and uniform motion with a nonzero
velocity makes its action stationary. So the hypotheses of Newton's first law can be satisfied.

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §3, §4
-/

@[expose] public section

namespace PhysicsMath.ClassicalMechanics.Galilean

open Lagrangian

/-- With `L = ‖v‖²/2`, the motion with velocity `(1, 0, 0)` is stationary, and `(1, 0, 0) ≠ 0`. -/
example :
    ∃ (hL : IsFreeParticle fun (_ : ℝ) (_ v : EuclideanSpace ℝ (Fin 3)) => 1 / 2 * ‖v‖ ^ 2 + 0)
      (v₀ : EuclideanSpace ℝ (Fin 3)), v₀ ≠ 0 ∧ IsStationary hL.lagrangian fun t => t • v₀ := by
  refine ⟨isFreeParticle_norm_sq (1 / 2) 0, EuclideanSpace.single 0 1, ?_, ?_⟩
  · rw [Ne, PiLp.single_eq_zero_iff]
    exact one_ne_zero
  · exact (IsFreeParticle.isStationary_iff_uniform _ (a := 1 / 2) (b := 0) (by norm_num)
      fun _ _ _ => rfl).2 ⟨0, EuclideanSpace.single 0 1, by simp⟩

end PhysicsMath.ClassicalMechanics.Galilean
