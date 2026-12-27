module

public import PhysicsMath.ClassicalMechanics.Newtonian.ConservativeSystem

/-!
# Newton's second law

Defines a motion of a particle in a conservative force field as a trajectory satisfying `m a = F`.

## Physical assumptions
- Newton's second law, the field `second_law` of `Motion`. It is not an independent postulate: for a
  `C²` potential, `Lagrangian/Newton.lean` derives it from the principle of stationary action.

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §5
-/

@[expose] public section

namespace PhysicsMath.ClassicalMechanics.Newtonian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A motion of the system `S`: a trajectory satisfying the second law `m a = F(x)`. -/
structure Motion (S : ConservativeSystem E) where
  /-- The position `x(t)`. -/
  position : ℝ → E
  /-- The velocity `v(t)`. -/
  velocity : ℝ → E
  /-- The acceleration `a(t)`. -/
  acceleration : ℝ → E
  hasDerivAt_position : ∀ t, HasDerivAt position (velocity t) t
  hasDerivAt_velocity : ∀ t, HasDerivAt velocity (acceleration t) t
  /-- Newton's second law of motion. -/
  second_law : ∀ t, S.mass • acceleration t = S.force (position t)

end PhysicsMath.ClassicalMechanics.Newtonian
