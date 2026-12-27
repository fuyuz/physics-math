module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import PhysicsMath.ClassicalMechanics.Newtonian.Motion

/-!
# 例: 自由粒子

力を受けない質点の等速直線運動が第二法則を満たすことを示す。
`Motion` の仮定が空でないことの確認を兼ねる。
-/

@[expose] public section

namespace PhysicsMath.ClassicalMechanics.Newtonian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- 力を受けない(`V = 0`)質量 `m` の質点。 -/
def freeParticle (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : ℝ) (hm : 0 < m) : ConservativeSystem E where
  mass := m
  mass_pos := hm
  potential := fun _ => 0
  differentiable_potential := differentiable_const 0

/-- 自由粒子の等速直線運動 `x(t) = x₀ + t v₀`。 -/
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
