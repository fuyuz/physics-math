module

public import PhysicsMath.ClassicalMechanics.Newtonian.ConservativeSystem

/-!
# 運動の第二法則

保存力を受ける質点の運動を、第二法則 `m a = F` を満たす軌道として定義する。

## 物理的な仮定
- 運動の第二法則。`Motion` の構成要素 `second_law` として仮定する。

## 参考文献
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §5
-/

@[expose] public section

namespace PhysicsMath.ClassicalMechanics.Newtonian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- 系 `S` で実現する運動。すなわち第二法則 `m a = F(x)` を満たす軌道。 -/
structure Motion (S : ConservativeSystem E) where
  /-- 位置 `x(t)` -/
  position : ℝ → E
  /-- 速度 `v(t)` -/
  velocity : ℝ → E
  /-- 加速度 `a(t)` -/
  acceleration : ℝ → E
  hasDerivAt_position : ∀ t, HasDerivAt position (velocity t) t
  hasDerivAt_velocity : ∀ t, HasDerivAt velocity (acceleration t) t
  /-- ニュートンの運動の第二法則 -/
  second_law : ∀ t, S.mass • acceleration t = S.force (position t)

end PhysicsMath.ClassicalMechanics.Newtonian
