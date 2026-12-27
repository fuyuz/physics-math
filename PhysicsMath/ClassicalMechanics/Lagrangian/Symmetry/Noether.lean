module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import PhysicsMath.ClassicalMechanics.Lagrangian.EulerLagrange

/-!
# Noether's theorem

A vector field `ξ` on the configuration space is an infinitesimal symmetry of `L` up to a total
time derivative if the first-order change of `L` under `x ↦ x + ε ξ(x)` is `ε dK/dt` for some
function `K(t, x)`. Along every solution of the Euler–Lagrange equation the Noether charge
`p(ξ(x)) - K(t, x)` is then constant. Strict invariance is the case `K = 0`.

## Assumptions
- The path solves the Euler–Lagrange equation.
- `ξ` is differentiable, and `K` is differentiable jointly in `(t, x)`.

## Main results
- `Lagrangian.hasDerivAt_noetherCharge`, `Lagrangian.noetherCharge_eq`: **Noether's theorem**
- `Lagrangian.momentum_apply_symmetry_eq`: the case of strict invariance

## References
- E. Noether, *Invariante Variationsprobleme* (1918)
- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, §20
-/

@[expose] public section

open Function

namespace PhysicsMath.ClassicalMechanics.Lagrangian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The vector field `ξ` is an **infinitesimal symmetry** of `L` up to the total time derivative
of `K`: for all `t`, `x`, `v`, the change `(∂L/∂x) ξ(x) + (∂L/∂v) (Dξ(x) v)` of `L` equals
`dK/dt = ∂K/∂t + DK(x) v`. The right-hand side is written as the derivative of `K` on `ℝ × E` in
the direction `(1, v)`. -/
structure IsInfinitesimalSymmetry (L : Lagrangian E) (ξ : E → E) (K : ℝ → E → ℝ) : Prop where
  differentiable : Differentiable ℝ ξ
  differentiable_boundary : Differentiable ℝ (uncurry K)
  invariance : ∀ t x v, L.force t x v (ξ x) + L.momentum t x v (fderiv ℝ ξ x v)
    = fderiv ℝ (uncurry K) (t, x) (1, v)

/-- The **Noether charge** `p(ξ(x)) - K(t, x)` at time `t` along the path `x`. -/
noncomputable def noetherCharge (L : Lagrangian E) (ξ : E → E) (K : ℝ → E → ℝ) (x : ℝ → E)
    (t : ℝ) : ℝ :=
  L.momentum t (x t) (deriv x t) (ξ (x t)) - K t (x t)

variable {L : Lagrangian E} {ξ : E → E} {K : ℝ → E → ℝ} {x : ℝ → E}

/-- **Noether's theorem**, differential form: the time derivative of the Noether charge of a
symmetry vanishes along every solution. -/
theorem hasDerivAt_noetherCharge (hξ : IsInfinitesimalSymmetry L ξ K)
    (hx : SolvesEulerLagrange L x) (t : ℝ) : HasDerivAt (L.noetherCharge ξ K x) 0 t := by
  have hpos : HasDerivAt x (deriv x t) t :=
    (hx.contDiff.differentiable two_ne_zero t).hasDerivAt
  have hfield := (hξ.differentiable (x t)).hasFDerivAt.comp_hasDerivAt t hpos
  have hboundary := (hξ.differentiable_boundary (t, x t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk hpos)
  have h := ((hx.equation t).clm_apply hfield).sub hboundary
  simp only [Function.comp_apply] at h
  rw [hξ.invariance, sub_self] at h
  exact h

/-- **Noether's theorem**: the Noether charge of a symmetry is the same at any two times. -/
theorem noetherCharge_eq (hξ : IsInfinitesimalSymmetry L ξ K) (hx : SolvesEulerLagrange L x)
    (t₁ t₂ : ℝ) : L.noetherCharge ξ K x t₁ = L.noetherCharge ξ K x t₂ :=
  is_const_of_deriv_eq_zero (fun t => (hasDerivAt_noetherCharge hξ hx t).differentiableAt)
    (fun t => (hasDerivAt_noetherCharge hξ hx t).deriv) t₁ t₂

/-- For a strict symmetry (`K = 0`), the momentum component `p(ξ(x))` is conserved. -/
theorem momentum_apply_symmetry_eq (hξ : IsInfinitesimalSymmetry L ξ 0)
    (hx : SolvesEulerLagrange L x) (t₁ t₂ : ℝ) :
    L.momentum t₁ (x t₁) (deriv x t₁) (ξ (x t₁))
      = L.momentum t₂ (x t₂) (deriv x t₂) (ξ (x t₂)) := by
  simpa [noetherCharge] using noetherCharge_eq hξ hx t₁ t₂

end PhysicsMath.ClassicalMechanics.Lagrangian
