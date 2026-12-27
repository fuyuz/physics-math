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
- The path solves the Euler–Lagrange equation.
- For conservation, `L` does not depend on `t` on its domain.

## Main results
- `Lagrangian.hasDerivAt_energyFunction`: `dh/dt = -∂L/∂t`
- `Lagrangian.energyFunction_eq`: conservation of energy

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

variable {L : Lagrangian E} {x : ℝ → E}

/-- Along a solution, the energy function changes at the rate `-∂L/∂t`. -/
theorem hasDerivAt_energyFunction (hx : SolvesEulerLagrange L x) (t : ℝ) :
    HasDerivAt (fun s => L.energyFunction s (x s) (deriv x s))
      (-L.timeDerivative t (x t) (deriv x t)) t := by
  have hpos : HasDerivAt x (deriv x t) t :=
    (hx.contDiff.differentiable two_ne_zero t).hasDerivAt
  have hvel : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
    (hx.contDiff.differentiable_deriv_two t).hasDerivAt
  have h := ((hx.equation t).clm_apply hvel).sub
    (L.hasDerivAt_toFun_comp (hasDerivAt_id t) hpos hvel (hx.mem_domain t))
  simp only [id_eq, mul_one] at h
  rw [add_sub_add_right_eq_sub, sub_add_cancel_right] at h
  exact h

/-- **Conservation of energy**: if `L` does not depend on time, the energy function is the same at
any two times along every solution. Only times at which the state `(y, v)` is in the domain are
compared. -/
theorem energyFunction_eq
    (hL : ∀ (s t : ℝ) (y v : E), (s, y, v) ∈ L.domain → (t, y, v) ∈ L.domain →
      L.toFun s y v = L.toFun t y v)
    (hx : SolvesEulerLagrange L x) (t₁ t₂ : ℝ) :
    L.energyFunction t₁ (x t₁) (deriv x t₁) = L.energyFunction t₂ (x t₂) (deriv x t₂) := by
  have h (t : ℝ) : HasDerivAt (fun s => L.energyFunction s (x s) (deriv x s)) 0 t := by
    have htime : L.timeDerivative t (x t) (deriv x t) = 0 := by
      have hnhds : ∀ᶠ s in 𝓝 t, (s, x t, deriv x t) ∈ L.domain :=
        (L.isOpen_domain.preimage
          (by fun_prop : Continuous fun s : ℝ => (s, x t, deriv x t))).mem_nhds (hx.mem_domain t)
      have hconst : (fun s => L.toFun s (x t) (deriv x t))
          =ᶠ[𝓝 t] fun _ => L.toFun t (x t) (deriv x t) :=
        hnhds.mono fun s hs => hL s t _ _ hs (hx.mem_domain t)
      rw [timeDerivative, hconst.deriv_eq, deriv_const]
    simpa [htime] using hasDerivAt_energyFunction hx t
  exact is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t₁ t₂

end PhysicsMath.ClassicalMechanics.Lagrangian
