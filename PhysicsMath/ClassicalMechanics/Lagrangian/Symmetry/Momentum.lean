module

public import PhysicsMath.ClassicalMechanics.Lagrangian.Symmetry.FiniteSymmetry

/-!
# Translation symmetry and conservation of momentum

If `L` is invariant under translations along a vector `e`, the component `p(e)` of the
generalized momentum is conserved.

## Assumptions
- The path solves the Euler–Lagrange equation, at all times or during an open set of times.
- `L(t, x + s e, v) = L(t, x, v)` whenever both states are in the domain of `L`.

## Main results
- `Lagrangian.momentum_apply_eq_of_translation_invariant`: conservation of momentum
- `Lagrangian.SolvesEulerLagrangeOn.momentum_apply_eq_of_translation_invariant`: the same during an
  interval of times

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §7
-/

@[expose] public section

namespace PhysicsMath.ClassicalMechanics.Lagrangian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : Lagrangian E} {x : ℝ → E}

/-- **Conservation of momentum**: if `L` is invariant under translations along `e`, then `p(e)` is
the same at any two times along every solution. -/
theorem momentum_apply_eq_of_translation_invariant {e : E}
    (hL : ∀ (s t : ℝ) (y v : E), (t, y, v) ∈ L.domain → (t, y + s • e, v) ∈ L.domain →
      L.toFun t (y + s • e) v = L.toFun t y v)
    (hx : SolvesEulerLagrange L x) (t₁ t₂ : ℝ) :
    L.momentum t₁ (x t₁) (deriv x t₁) e = L.momentum t₂ (x t₂) (deriv x t₂) e :=
  momentum_apply_symmetry_eq (isInfinitesimalSymmetry_translation hL) hx t₁ t₂

/-- **Conservation of momentum** during an interval of times: if `L` is invariant under
translations along `e`, then `p(e)` is the same at any two times of a preconnected set `s` on which
the path solves the Euler–Lagrange equation. -/
theorem SolvesEulerLagrangeOn.momentum_apply_eq_of_translation_invariant {s : Set ℝ}
    (hx : SolvesEulerLagrangeOn L s x) {e : E}
    (hL : ∀ (r t : ℝ) (y v : E), (t, y, v) ∈ L.domain → (t, y + r • e, v) ∈ L.domain →
      L.toFun t (y + r • e) v = L.toFun t y v)
    (hs : IsPreconnected s) {t₁ t₂ : ℝ} (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s) :
    L.momentum t₁ (x t₁) (deriv x t₁) e = L.momentum t₂ (x t₂) (deriv x t₂) e :=
  hx.momentum_apply_symmetry_eq (isInfinitesimalSymmetry_translation hL) hs h₁ h₂

end PhysicsMath.ClassicalMechanics.Lagrangian
