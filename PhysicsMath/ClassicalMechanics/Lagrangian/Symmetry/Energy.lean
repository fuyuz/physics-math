module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import PhysicsMath.ClassicalMechanics.Lagrangian.EulerLagrange
public import PhysicsMath.ClassicalMechanics.Lagrangian.Symmetry.ChainRule

/-!
# Time-translation symmetry and conservation of energy

Along a solution of the Euler–Lagrange equation the energy function `p(v) - L` changes at the rate
`-∂L/∂t`. It is therefore conserved if `L` does not depend on time.

## Assumptions
- The path solves the Euler–Lagrange equation, at all times or during an open set `s` of times
  (by `isStationaryOn_iff_solvesEulerLagrangeOn`, this is the principle of stationary action on
  `s`).
- For conservation, `L` does not depend on `t` on its domain.

## Main results
- `Lagrangian.hasDerivAt_energyFunction`: `dh/dt = -∂L/∂t`
- `Lagrangian.energyFunction_eq`: conservation of energy
- `Lagrangian.SolvesEulerLagrangeOn.hasDerivAt_energyFunction`,
  `Lagrangian.SolvesEulerLagrangeOn.energyFunction_eq`: the same during an interval of times

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §6
-/

@[expose] public section

open scoped Topology

namespace PhysicsMath.ClassicalMechanics.Lagrangian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **energy function** `p(v) - L(t, x, v)`, where `p = ∂L/∂v`. -/
noncomputable def energyFunction (L : Lagrangian E) (t : ℝ) (x v : E) : ℝ :=
  L.momentum t x v v - L.toFun t x v

variable {L : Lagrangian E} {x : ℝ → E} {s : Set ℝ}

/-- Along a solution on an open set `s` of times, the energy function changes at the rate
`-∂L/∂t`. -/
theorem SolvesEulerLagrangeOn.hasDerivAt_energyFunction (hx : SolvesEulerLagrangeOn L s x) {t : ℝ}
    (ht : t ∈ s) :
    HasDerivAt (fun r => L.energyFunction r (x r) (deriv x r))
      (-L.timeDerivative t (x t) (deriv x t)) t := by
  have hnhds := hx.isOpen.mem_nhds ht
  have hpos : HasDerivAt x (deriv x t) t :=
    ((hx.contDiffOn.contDiffAt hnhds).differentiableAt two_ne_zero).hasDerivAt
  have hv : ContDiffOn ℝ 1 (deriv x) s := hx.contDiffOn.deriv_of_isOpen hx.isOpen (by norm_num)
  have hvel : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
    ((hv.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have h := ((hx.equation t ht).clm_apply hvel).sub
    (L.hasDerivAt_toFun_comp (hasDerivAt_id t) hpos hvel (hx.mem_domain t ht))
  simp only [id_eq, mul_one] at h
  rw [add_sub_add_right_eq_sub, sub_add_cancel_right] at h
  exact h

/-- **Conservation of energy** during an interval of times: if `L` does not depend on time, the
energy function is the same at any two times of a preconnected set `s` on which the path solves the
Euler–Lagrange equation. -/
theorem SolvesEulerLagrangeOn.energyFunction_eq (hx : SolvesEulerLagrangeOn L s x)
    (hL : ∀ (r t : ℝ) (y v : E), (r, y, v) ∈ L.domain → (t, y, v) ∈ L.domain →
      L.toFun r y v = L.toFun t y v)
    (hs : IsPreconnected s) {t₁ t₂ : ℝ} (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s) :
    L.energyFunction t₁ (x t₁) (deriv x t₁) = L.energyFunction t₂ (x t₂) (deriv x t₂) := by
  have h : ∀ t ∈ s, HasDerivAt (fun r => L.energyFunction r (x r) (deriv x r)) 0 t := by
    intro t ht
    have htime : L.timeDerivative t (x t) (deriv x t) = 0 := by
      have hnhds : ∀ᶠ r in 𝓝 t, (r, x t, deriv x t) ∈ L.domain :=
        (L.isOpen_domain.preimage
          (by fun_prop : Continuous fun r : ℝ => (r, x t, deriv x t))).mem_nhds (hx.mem_domain t ht)
      have hconst : (fun r => L.toFun r (x t) (deriv x t))
          =ᶠ[𝓝 t] fun _ => L.toFun t (x t) (deriv x t) :=
        hnhds.mono fun r hr => hL r t _ _ hr (hx.mem_domain t ht)
      rw [timeDerivative, hconst.deriv_eq, deriv_const]
    simpa [htime] using hx.hasDerivAt_energyFunction ht
  exact hx.isOpen.is_const_of_deriv_eq_zero hs
    (fun t ht => (h t ht).differentiableAt.differentiableWithinAt) (fun t ht => (h t ht).deriv)
    h₁ h₂

/-- Along a solution, the energy function changes at the rate `-∂L/∂t`. -/
theorem hasDerivAt_energyFunction (hx : SolvesEulerLagrange L x) (t : ℝ) :
    HasDerivAt (fun s => L.energyFunction s (x s) (deriv x s))
      (-L.timeDerivative t (x t) (deriv x t)) t :=
  (hx.solvesEulerLagrangeOn isOpen_univ).hasDerivAt_energyFunction (Set.mem_univ t)

/-- **Conservation of energy**: if `L` does not depend on time, the energy function is the same at
any two times along every solution. Only times at which the state `(y, v)` is in the domain are
compared. -/
theorem energyFunction_eq
    (hL : ∀ (s t : ℝ) (y v : E), (s, y, v) ∈ L.domain → (t, y, v) ∈ L.domain →
      L.toFun s y v = L.toFun t y v)
    (hx : SolvesEulerLagrange L x) (t₁ t₂ : ℝ) :
    L.energyFunction t₁ (x t₁) (deriv x t₁) = L.energyFunction t₂ (x t₂) (deriv x t₂) :=
  (hx.solvesEulerLagrangeOn isOpen_univ).energyFunction_eq hL isPreconnected_univ
    (Set.mem_univ t₁) (Set.mem_univ t₂)

end PhysicsMath.ClassicalMechanics.Lagrangian
