module

public import PhysicsMath.ClassicalMechanics.Newtonian.ConservativeSystem

/-!
# Newton's second law

Defines a motion of a particle in a conservative force field as a trajectory satisfying `m a = F`.

## Physical assumptions
- Newton's second law, the field `second_law` of `Motion`. It is not an independent postulate: for a
  potential that is `C²` on its domain, `Lagrangian/Newton.lean` derives it from the principle of
  stationary action.

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §5
-/

@[expose] public section

namespace PhysicsMath.ClassicalMechanics.Newtonian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A motion of the system `S`: a trajectory that stays in the domain of the potential
and satisfies the second law `m a = F(x)`. -/
structure Motion (S : ConservativeSystem E) where
  /-- The position `x(t)`. -/
  position : ℝ → E
  /-- The velocity `v(t)`. -/
  velocity : ℝ → E
  /-- The acceleration `a(t)`. -/
  acceleration : ℝ → E
  /-- The particle is always at a position where the potential is defined. -/
  mem_domain : ∀ t, position t ∈ S.domain
  hasDerivAt_position : ∀ t, HasDerivAt position (velocity t) t
  hasDerivAt_velocity : ∀ t, HasDerivAt velocity (acceleration t) t
  /-- Newton's second law of motion. -/
  second_law : ∀ t, S.mass • acceleration t = S.force (position t)

end PhysicsMath.ClassicalMechanics.Newtonian
