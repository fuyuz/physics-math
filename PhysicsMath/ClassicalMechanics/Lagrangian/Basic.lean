module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Lagrangians and the action

Defines Lagrangians `L(t, x, v)` on a configuration space `E`, the action of a path, and the
generalized momentum and force. Momenta and forces are covectors (elements of the dual of `E`),
so no inner product is needed.

This file only contains definitions. The physical postulate is in `Lagrangian/Postulates.lean`.

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §2, §7
-/

@[expose] public section

namespace PhysicsMath.ClassicalMechanics

/-- A twice continuously differentiable Lagrangian `L(t, x, v)` on the configuration space `E`. -/
structure Lagrangian (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The value `L(t, x, v)` at time `t`, position `x` and velocity `v`. -/
  toFun : ℝ → E → E → ℝ
  contDiff : ContDiff ℝ 2 fun p : ℝ × E × E => toFun p.1 p.2.1 p.2.2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Lagrangian

/-- The generalized momentum `∂L/∂v` at `(t, x, v)`. -/
noncomputable def momentum (L : Lagrangian E) (t : ℝ) (x v : E) : E →L[ℝ] ℝ :=
  fderiv ℝ (fun w => L.toFun t x w) v

/-- The generalized force `∂L/∂x` at `(t, x, v)`. -/
noncomputable def force (L : Lagrangian E) (t : ℝ) (x v : E) : E →L[ℝ] ℝ :=
  fderiv ℝ (fun y => L.toFun t y v) x

/-- The action `S[x] = ∫ L(t, x(t), x'(t)) dt` of the path `x` between the times `a` and `b`. -/
noncomputable def action (L : Lagrangian E) (a b : ℝ) (x : ℝ → E) : ℝ :=
  ∫ t in a..b, L.toFun t (x t) (deriv x t)

end Lagrangian

end PhysicsMath.ClassicalMechanics
