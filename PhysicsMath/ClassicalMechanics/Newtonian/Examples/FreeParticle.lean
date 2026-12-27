module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import PhysicsMath.ClassicalMechanics.Newtonian.Motion

/-!
# Example: free particle

Uniform motion of a force-free particle satisfies the second law.
This also shows that the assumptions of `Motion` can be satisfied.
-/

@[expose] public section

namespace PhysicsMath.ClassicalMechanics.Newtonian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A force-free (`V = 0`) particle of mass `m`. -/
def freeParticle (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : ℝ) (hm : 0 < m) : ConservativeSystem E where
  mass := m
  mass_pos := hm
  potential := fun _ => 0
  differentiable_potential := differentiable_const 0

/-- Uniform motion `x(t) = x₀ + t v₀` of a free particle. -/
def freeMotion (m : ℝ) (hm : 0 < m) (x₀ v₀ : E) : Motion (freeParticle E m hm) where
  position := fun t => x₀ + t • v₀
  velocity := fun _ => v₀
  acceleration := fun _ => 0
  hasDerivAt_position := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v₀).const_add x₀
  hasDerivAt_velocity := fun t => hasDerivAt_const t v₀
  second_law := fun t => by
    simp [ConservativeSystem.force, freeParticle]

end PhysicsMath.ClassicalMechanics.Newtonian
