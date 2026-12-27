module

public import PhysicsMath.ClassicalMechanics.Lagrangian.Basic

/-!
# The Euler–Lagrange equation

Defines what it means for a path to solve `d/dt (∂L/∂v) = ∂L/∂x`. This is a definition, not a
postulate: the equation has to be derived from the principle of stationary action.

`SolvesEulerLagrangeOn` is the equation on an open set of times, for motions that are not described
at all times, and `SolvesEulerLagrange` is the equation at all times.

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §2
-/

@[expose] public section

namespace PhysicsMath.ClassicalMechanics.Lagrangian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The path `x` stays in the domain of `L` and solves the **Euler–Lagrange equation**
`d/dt (∂L/∂v) = ∂L/∂x`. -/
structure SolvesEulerLagrange (L : Lagrangian E) (x : ℝ → E) : Prop where
  contDiff : ContDiff ℝ 2 x
  /-- At every time the state of the path is one that `L` describes. -/
  mem_domain : ∀ t, (t, x t, deriv x t) ∈ L.domain
  equation : ∀ t, HasDerivAt (fun s => L.momentum s (x s) (deriv x s))
    (L.force t (x t) (deriv x t)) t

/-- During the open set `s` of times the path `x` stays in the domain of `L` and solves the
**Euler–Lagrange equation** `d/dt (∂L/∂v) = ∂L/∂x`. -/
structure SolvesEulerLagrangeOn (L : Lagrangian E) (s : Set ℝ) (x : ℝ → E) : Prop where
  /-- The set of times is open. -/
  isOpen : IsOpen s
  /-- During `s` the path is twice continuously differentiable. -/
  contDiffOn : ContDiffOn ℝ 2 x s
  /-- At every time in `s` the state of the path is one that `L` describes. -/
  mem_domain : ∀ t ∈ s, (t, x t, deriv x t) ∈ L.domain
  equation : ∀ t ∈ s, HasDerivAt (fun r => L.momentum r (x r) (deriv x r))
    (L.force t (x t) (deriv x t)) t

variable {L : Lagrangian E} {x : ℝ → E} {s u : Set ℝ}

/-- A solution on `s` is a solution on every smaller open set. -/
theorem SolvesEulerLagrangeOn.mono (hx : SolvesEulerLagrangeOn L s x) (hu : IsOpen u) (h : u ⊆ s) :
    SolvesEulerLagrangeOn L u x :=
  ⟨hu, hx.contDiffOn.mono h, fun t ht => hx.mem_domain t (h ht),
    fun t ht => hx.equation t (h ht)⟩

/-- A solution for all times is a solution on every open set of times. -/
theorem SolvesEulerLagrange.solvesEulerLagrangeOn (hx : SolvesEulerLagrange L x) (hs : IsOpen s) :
    SolvesEulerLagrangeOn L s x :=
  ⟨hs, hx.contDiff.contDiffOn, fun t _ => hx.mem_domain t, fun t _ => hx.equation t⟩

/-- `SolvesEulerLagrange` is the Euler–Lagrange equation on all times. -/
theorem solvesEulerLagrange_iff_solvesEulerLagrangeOn_univ :
    SolvesEulerLagrange L x ↔ SolvesEulerLagrangeOn L Set.univ x :=
  ⟨fun h => h.solvesEulerLagrangeOn isOpen_univ,
    fun h => ⟨contDiffOn_univ.1 h.contDiffOn, fun t => h.mem_domain t trivial,
      fun t => h.equation t trivial⟩⟩

end PhysicsMath.ClassicalMechanics.Lagrangian
