module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PhysicsMath.Relativity.Dynamics.StationaryAction

/-!
# Example: a particle moving with half the speed of light

With `m = c = 1`, uniform motion along the first axis with speed `1/2` makes the action of the free
relativistic particle stationary. This shows that the hypotheses of the theorems about the free
particle can be satisfied with a nonzero velocity.

## Main results
- `isStationary_halfLightSpeed`: the path is stationary
- `deriv_halfLightSpeed_ne_zero`: its velocity is not zero

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §8
-/

@[expose] public section

open PhysicsMath.ClassicalMechanics.Lagrangian

namespace PhysicsMath.Relativity.Dynamics.Examples

/-- The velocity `(1/2, 0, 0)`, in units with `c = 1`. -/
noncomputable def halfVelocity : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 / 2)

/-- Uniform motion with half the speed of light is stationary. -/
theorem isStationary_halfLightSpeed :
    IsStationary (freeParticle 1 1 one_pos one_pos) fun t : ℝ => t • halfVelocity := by
  refine isStationary_freeParticle_iff_uniform.2 ⟨0, halfVelocity, ?_, by simp⟩
  rw [halfVelocity, PiLp.norm_single]
  norm_num

/-- The velocity of this path is not zero. -/
theorem deriv_halfLightSpeed_ne_zero (t : ℝ) :
    deriv (fun t : ℝ => t • halfVelocity) t ≠ 0 := by
  have h : deriv (fun t : ℝ => t • halfVelocity) t = halfVelocity := by
    simpa using ((hasDerivAt_id t).smul_const halfVelocity).deriv
  rw [h, halfVelocity, Ne, PiLp.single_eq_zero_iff]
  norm_num

end PhysicsMath.Relativity.Dynamics.Examples
