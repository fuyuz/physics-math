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
- The path solves the Euler–Lagrange equation, at all times or during an open set `s` of times
  (by `isStationaryOn_iff_solvesEulerLagrangeOn`, this is the principle of stationary action on
  `s`).
- At the states in the domain of `L`, `ξ` is differentiable, `K` is differentiable jointly in
  `(t, x)`, and the invariance condition holds. Nothing is assumed outside the domain.

## Main results
- `Lagrangian.hasDerivAt_noetherCharge`, `Lagrangian.noetherCharge_eq`: **Noether's theorem**
- `Lagrangian.momentum_apply_symmetry_eq`: the case of strict invariance
- `Lagrangian.SolvesEulerLagrangeOn.hasDerivAt_noetherCharge`,
  `Lagrangian.SolvesEulerLagrangeOn.noetherCharge_eq`,
  `Lagrangian.SolvesEulerLagrangeOn.momentum_apply_symmetry_eq`: the same during an interval of
  times

## References
- E. Noether, *Invariante Variationsprobleme* (1918)
- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, §20
-/

@[expose] public section

open Function

namespace PhysicsMath.ClassicalMechanics.Lagrangian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The vector field `ξ` is an **infinitesimal symmetry** of `L` up to the total time derivative
of `K`: at every `(t, x, v)` in the domain of `L`, the change
`(∂L/∂x) ξ(x) + (∂L/∂v) (Dξ(x) v)` of `L` equals `dK/dt = ∂K/∂t + DK(x) v`. The right-hand side is
written as the derivative of `K` on `ℝ × E` in
the direction `(1, v)`. -/
structure IsInfinitesimalSymmetry (L : Lagrangian E) (ξ : E → E) (K : ℝ → E → ℝ) : Prop where
  differentiableAt : ∀ t x v, (t, x, v) ∈ L.domain → DifferentiableAt ℝ ξ x
  differentiableAt_boundary : ∀ t x v, (t, x, v) ∈ L.domain →
    DifferentiableAt ℝ (uncurry K) (t, x)
  invariance : ∀ t x v, (t, x, v) ∈ L.domain → L.force t x v (ξ x)
    + L.momentum t x v (fderiv ℝ ξ x v) = fderiv ℝ (uncurry K) (t, x) (1, v)

/-- The **Noether charge** `p(ξ(x)) - K(t, x)` at time `t` along the path `x`. -/
noncomputable def noetherCharge (L : Lagrangian E) (ξ : E → E) (K : ℝ → E → ℝ) (x : ℝ → E)
    (t : ℝ) : ℝ :=
  L.momentum t (x t) (deriv x t) (ξ (x t)) - K t (x t)

variable {L : Lagrangian E} {ξ : E → E} {K : ℝ → E → ℝ} {x : ℝ → E} {s : Set ℝ}

/-- **Noether's theorem**, differential form, on an open set `s` of times: the time derivative of
the Noether charge of a symmetry vanishes along every solution on `s`. -/
theorem SolvesEulerLagrangeOn.hasDerivAt_noetherCharge (hx : SolvesEulerLagrangeOn L s x)
    (hξ : IsInfinitesimalSymmetry L ξ K) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (L.noetherCharge ξ K x) 0 t := by
  have hpos : HasDerivAt x (deriv x t) t :=
    ((hx.contDiffOn.contDiffAt (hx.isOpen.mem_nhds ht)).differentiableAt two_ne_zero).hasDerivAt
  have hfield := (hξ.differentiableAt _ _ _ (hx.mem_domain t ht)).hasFDerivAt.comp_hasDerivAt t
    hpos
  have hboundary := (hξ.differentiableAt_boundary _ _ _ (hx.mem_domain t ht)).hasFDerivAt
    |>.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hpos)
  have h := ((hx.equation t ht).clm_apply hfield).sub hboundary
  simp only [Function.comp_apply] at h
  rw [hξ.invariance _ _ _ (hx.mem_domain t ht), sub_self] at h
  exact h

/-- **Noether's theorem** during an interval of times: the Noether charge of a symmetry is the same
at any two times of a preconnected set `s` on which the path solves the Euler–Lagrange equation. -/
theorem SolvesEulerLagrangeOn.noetherCharge_eq (hx : SolvesEulerLagrangeOn L s x)
    (hξ : IsInfinitesimalSymmetry L ξ K) (hs : IsPreconnected s) {t₁ t₂ : ℝ} (h₁ : t₁ ∈ s)
    (h₂ : t₂ ∈ s) : L.noetherCharge ξ K x t₁ = L.noetherCharge ξ K x t₂ :=
  hx.isOpen.is_const_of_deriv_eq_zero hs
    (fun _ ht => (hx.hasDerivAt_noetherCharge hξ ht).differentiableAt.differentiableWithinAt)
    (fun _ ht => (hx.hasDerivAt_noetherCharge hξ ht).deriv) h₁ h₂

/-- For a strict symmetry (`K = 0`), the momentum component `p(ξ(x))` is conserved during an
interval of times. -/
theorem SolvesEulerLagrangeOn.momentum_apply_symmetry_eq (hx : SolvesEulerLagrangeOn L s x)
    (hξ : IsInfinitesimalSymmetry L ξ 0) (hs : IsPreconnected s) {t₁ t₂ : ℝ} (h₁ : t₁ ∈ s)
    (h₂ : t₂ ∈ s) :
    L.momentum t₁ (x t₁) (deriv x t₁) (ξ (x t₁))
      = L.momentum t₂ (x t₂) (deriv x t₂) (ξ (x t₂)) := by
  simpa [noetherCharge] using hx.noetherCharge_eq hξ hs h₁ h₂

/-- **Noether's theorem**, differential form: the time derivative of the Noether charge of a
symmetry vanishes along every solution. -/
theorem hasDerivAt_noetherCharge (hξ : IsInfinitesimalSymmetry L ξ K)
    (hx : SolvesEulerLagrange L x) (t : ℝ) : HasDerivAt (L.noetherCharge ξ K x) 0 t :=
  (hx.solvesEulerLagrangeOn isOpen_univ).hasDerivAt_noetherCharge hξ (Set.mem_univ t)

/-- **Noether's theorem**: the Noether charge of a symmetry is the same at any two times. -/
theorem noetherCharge_eq (hξ : IsInfinitesimalSymmetry L ξ K) (hx : SolvesEulerLagrange L x)
    (t₁ t₂ : ℝ) : L.noetherCharge ξ K x t₁ = L.noetherCharge ξ K x t₂ :=
  (hx.solvesEulerLagrangeOn isOpen_univ).noetherCharge_eq hξ isPreconnected_univ
    (Set.mem_univ t₁) (Set.mem_univ t₂)

/-- For a strict symmetry (`K = 0`), the momentum component `p(ξ(x))` is conserved. -/
theorem momentum_apply_symmetry_eq (hξ : IsInfinitesimalSymmetry L ξ 0)
    (hx : SolvesEulerLagrange L x) (t₁ t₂ : ℝ) :
    L.momentum t₁ (x t₁) (deriv x t₁) (ξ (x t₁))
      = L.momentum t₂ (x t₂) (deriv x t₂) (ξ (x t₂)) := by
  simpa [noetherCharge] using noetherCharge_eq hξ hx t₁ t₂

end PhysicsMath.ClassicalMechanics.Lagrangian
