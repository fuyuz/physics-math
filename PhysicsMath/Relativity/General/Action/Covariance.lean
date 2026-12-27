module

public import PhysicsMath.Mathematics.PseudoRiemannian.Variation.Covariance
public import PhysicsMath.Relativity.General.Action.Basic

/-!
# General covariance of the gravitational action

The gravitational action of a region does not depend on the coordinates: under a change of
coordinates that is injective on the region, the action of the region equals the action of its
image. No physical assumption is used.

## Main definitions
- `gravitationalAction`: the action `-(1/2κ) ∫_s (R + 2Λ) √|det g|` of a region

## Main results
- `gravitationalAction_pullback`

That the density `√|det g| (R + 2Λ)` picks up the factor `|det J|` is
`ChartMetric.hilbertDensity_pullback`.

## Not covered
Manifolds with several charts, boundary terms.

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §93
-/

@[expose] public section

open MeasureTheory PhysicsMath.Mathematics.PseudoRiemannian

namespace PhysicsMath.Relativity.General

variable {n : ℕ} (g : ChartMetric n)

/-- The gravitational action `-(1/2κ) ∫_s (R + 2Λ) √|det g| d^n x` of a region `s` of the chart. It
is meaningful if the integrand is integrable on `s`, for instance if `s` is compact and inside the
chart. -/
noncomputable def gravitationalAction (cosmologicalConstant coupling : ℝ)
    (s : Set (Fin n → ℝ)) : ℝ :=
  -(1 / (2 * coupling)) * ∫ x in s, g.hilbertDensity cosmologicalConstant x

/-- **General covariance**: the action of a region does not depend on the coordinates. -/
theorem gravitationalAction_pullback (φ : g.CoordChange) (Λ κ : ℝ) {s : Set (Fin n → ℝ)}
    (hs : MeasurableSet s) (hsφ : s ⊆ φ.domain) (hinj : Set.InjOn φ.toFun s) :
    gravitationalAction (g.pullback φ) Λ κ s = gravitationalAction g Λ κ (φ.toFun '' s) := by
  rw [gravitationalAction, gravitationalAction,
    g.setIntegral_hilbertDensity_pullback φ Λ hs hsφ hinj]

end PhysicsMath.Relativity.General
