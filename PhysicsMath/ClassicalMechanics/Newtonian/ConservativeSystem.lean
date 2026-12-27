module

public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# 保存力を受ける質点

実内積空間 `E`(例: `EuclideanSpace ℝ (Fin 3)`)の中の質点と、それに働く保存力を定義する。

## 物理的な仮定
- 質量は正の定数。
- 力は時間に依存しないポテンシャル `V` から `F = -∇V` で決まる。

## 参考文献
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §5
-/

@[expose] public section

open scoped Gradient

namespace PhysicsMath.ClassicalMechanics.Newtonian

/-- ポテンシャル `V` の中の、質量 `m` の質点。 -/
structure ConservativeSystem (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- 質量 `m` -/
  mass : ℝ
  mass_pos : 0 < mass
  /-- ポテンシャルエネルギー `V(x)` -/
  potential : E → ℝ
  differentiable_potential : Differentiable ℝ potential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- 位置 `x` で質点が受ける力 `F(x) = -∇V(x)`。 -/
noncomputable def ConservativeSystem.force (S : ConservativeSystem E) (x : E) : E :=
  -∇ S.potential x

end PhysicsMath.ClassicalMechanics.Newtonian
