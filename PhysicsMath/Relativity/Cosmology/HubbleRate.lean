module

public import PhysicsMath.Relativity.Cosmology.Friedmann

/-!
# The Hubble rate and its rate of change

`H = a'/a`, with `x⁰ = c · time` as the variable. The Friedmann equations give the first one as
`3 H² + 3 k/a² - Λ = κ ε`, and together `H' = -κ (ε + p)/2 + k/a²`.

## Physical assumptions
- Einstein's equation, through `FriedmannEquations` (`Cosmology/Friedmann.lean`).

## Inputs
The symmetric form of the metric and the matter.

## Main definitions
- `hubbleRate`

## Main results
- `FriedmannEquations.first_hubbleRate`
- `FriedmannEquations.hasDerivAt_hubbleRate`: `H' = -κ (ε + p)/2 + k/a²`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §112
-/

@[expose] public section

open scoped ContDiff

namespace PhysicsMath.Relativity.Cosmology

variable {a : ScaleFactor} {k Λ κ t : ℝ} {ε p : ℝ → ℝ}

/-- The **Hubble rate** `H = a'/a` with respect to `x⁰ = c · time`. -/
noncomputable def hubbleRate (a : ScaleFactor) (t : ℝ) : ℝ := deriv a.toFun t / a.toFun t

theorem contDiffOn_hubbleRate (a : ScaleFactor) : ContDiffOn ℝ ∞ (hubbleRate a) a.times :=
  a.contDiffOn_deriv.div a.smooth fun _ h => a.ne_zero h

theorem hasDerivAt_hubbleRate (a : ScaleFactor) (ht : t ∈ a.times) :
    HasDerivAt (hubbleRate a) (deriv (deriv a.toFun) t / a.toFun t - hubbleRate a t ^ 2) t := by
  have ha := a.ne_zero ht
  refine ((a.hasDerivAt_deriv ht).fun_div (a.hasDerivAt ht) ha).congr_deriv ?_
  rw [hubbleRate]
  field_simp

/-- The first Friedmann equation in terms of the Hubble rate: `3 H² + 3 k/a² - Λ = κ ε`. -/
theorem FriedmannEquations.first_hubbleRate (h : FriedmannEquations a k Λ κ ε p t) :
    3 * hubbleRate a t ^ 2 + 3 * k / a.toFun t ^ 2 - Λ = κ * ε t := by
  rw [← h.first, hubbleRate]
  ring

/-- **The rate of change of the Hubble rate**: `H' = -κ (ε + p)/2 + k/a²`. -/
theorem FriedmannEquations.hasDerivAt_hubbleRate (h : FriedmannEquations a k Λ κ ε p t)
    (ht : t ∈ a.times) :
    HasDerivAt (hubbleRate a) (-(κ * (ε t + p t)) / 2 + k / a.toFun t ^ 2) t := by
  refine (Cosmology.hasDerivAt_hubbleRate a ht).congr_deriv ?_
  rw [hubbleRate]
  linear_combination (1 / 2 : ℝ) * h.second - (1 / 2 : ℝ) * h.first

end PhysicsMath.Relativity.Cosmology
