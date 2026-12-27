module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Lagrangians and the action

Defines Lagrangians `L(t, x, v)` on a configuration space `E`, the action of a path, and the
generalized momentum and force. Momenta and forces are covectors (elements of the dual of `E`),
so no inner product is needed.

A Lagrangian lives on an open `domain` of time, position and velocity, and is `C²` there. This
covers Lagrangians that are only defined for some states, such as potentials with a singularity.
`toFun` is a total function, but its values outside `domain` have no meaning, and no result depends
on them (`SolvesEulerLagrange.congr`, `IsStationary.congr`, `IsStationaryOn.congr`).

This file contains the definitions and the fact that the action between `a` and `b` only depends on
the path near `[a, b]`. The physical postulate is in `Lagrangian/Postulates.lean`.

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §2, §7
-/

@[expose] public section

namespace PhysicsMath.ClassicalMechanics

/-- A Lagrangian `L(t, x, v)` on the configuration space `E`, twice continuously differentiable on
an open domain. -/
structure Lagrangian (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The value `L(t, x, v)` at time `t`, position `x` and velocity `v`. -/
  toFun : ℝ → E → E → ℝ
  /-- The states `(t, x, v)` at which the system is described. -/
  domain : Set (ℝ × E × E)
  isOpen_domain : IsOpen domain
  contDiffOn : ContDiffOn ℝ 2 (fun p : ℝ × E × E => toFun p.1 p.2.1 p.2.2) domain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Lagrangian

/-- A Lagrangian that is twice continuously differentiable for all times, positions and
velocities. -/
def ofContDiff (f : ℝ → E → E → ℝ) (hf : ContDiff ℝ 2 fun p : ℝ × E × E => f p.1 p.2.1 p.2.2) :
    Lagrangian E where
  toFun := f
  domain := Set.univ
  isOpen_domain := isOpen_univ
  contDiffOn := hf.contDiffOn

/-- At a point of the domain, `L` is twice continuously differentiable in all variables. -/
theorem contDiffAt (L : Lagrangian E) {p : ℝ × E × E} (hp : p ∈ L.domain) :
    ContDiffAt ℝ 2 (fun p : ℝ × E × E => L.toFun p.1 p.2.1 p.2.2) p :=
  L.contDiffOn.contDiffAt (L.isOpen_domain.mem_nhds hp)

/-- The generalized momentum `∂L/∂v` at `(t, x, v)`. -/
noncomputable def momentum (L : Lagrangian E) (t : ℝ) (x v : E) : E →L[ℝ] ℝ :=
  fderiv ℝ (fun w => L.toFun t x w) v

/-- The generalized force `∂L/∂x` at `(t, x, v)`. -/
noncomputable def force (L : Lagrangian E) (t : ℝ) (x v : E) : E →L[ℝ] ℝ :=
  fderiv ℝ (fun y => L.toFun t y v) x

/-- The action `S[x] = ∫ L(t, x(t), x'(t)) dt` of the path `x` between the times `a` and `b`. -/
noncomputable def action (L : Lagrangian E) (a b : ℝ) (x : ℝ → E) : ℝ :=
  ∫ t in a..b, L.toFun t (x t) (deriv x t)

/-- The action between `a` and `b` only depends on the values of the path on an open set that
contains the interval. -/
theorem action_congr (L : Lagrangian E) {a b : ℝ} {x y : ℝ → E} {s : Set ℝ} (hs : IsOpen s)
    (hab : Set.uIcc a b ⊆ s) (h : Set.EqOn x y s) : L.action a b x = L.action a b y := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  simp only [h (hab ht), (h.eventuallyEq_of_mem (hs.mem_nhds (hab ht))).deriv_eq]

end Lagrangian

end PhysicsMath.ClassicalMechanics
