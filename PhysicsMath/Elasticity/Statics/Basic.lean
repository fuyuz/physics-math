module

public import PhysicsMath.Elasticity.Linear.StationaryAction

/-!
# Equilibrium at a point

A body with a defect, a hole or a load at a point satisfies the equations of equilibrium only away
from the singularity. This file states the library's equation of Navier and Cauchy, without
acceleration and body force, at a single event, and connects it with `SolvesNavierCauchy`.

## Physical assumptions
- The equation of Navier and Cauchy `SolvesNavierCauchy` (it follows from stationary action,
  `Linear/StationaryAction.lean`) for a displacement that does not depend on the time.

## Main definitions
- `IsEquilibriumAt lam mu u x`
- `static U`: the displacement that does not depend on the time

## Main results
- `solvesNavierCauchy_iff_forall_isEquilibriumAt`: a static displacement solves the equation of
  motion without body force iff it is in equilibrium everywhere

## References
- L. D. Landau, E. M. Lifshitz, *Theory of Elasticity*, §7
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics PhysicsMath.Elasticity.Linear

namespace PhysicsMath.Elasticity.Statics

variable {u : VectorField} {ρ lam mu : ℝ} {x : Event}

/-- The displacement `u` is **in equilibrium at the event** `x`: it is twice continuously
differentiable there and the force of the stress per volume vanishes,
`(lam + mu) ∂_i (div u) + mu Δu_i = 0`. -/
structure IsEquilibriumAt (lam mu : ℝ) (u : VectorField) (x : Event) : Prop where
  contDiffAt : ContDiffAt ℝ 2 u x
  /-- The elastic forces on a volume element cancel. -/
  eq : ∀ i, (lam + mu) * partialDeriv i.succ (spatialDiv u) x
    + mu * spatialLaplacian (fun y => u y i) x = 0

/-- The displacement `U` of a body at rest, as a field on spacetime. -/
def static (U : (Fin 3 → ℝ) → Fin 3 → ℝ) : VectorField := fun x => U (Fin.tail x)

/-- A displacement that does not depend on the time solves the equation of motion without body
force iff it is in equilibrium at every event. -/
theorem solvesNavierCauchy_iff_forall_isEquilibriumAt (hu : ContDiff ℝ 2 u)
    (h0 : ∀ x i, partialDeriv 0 (partialDeriv 0 fun y => u y i) x = 0) :
    SolvesNavierCauchy ρ lam mu 0 u ↔ ∀ x, IsEquilibriumAt lam mu u x := by
  constructor
  · intro h x
    refine ⟨hu.contDiffAt, fun i => ?_⟩
    have := h.eq x i
    simpa [h0, eq_comm] using this
  · intro h
    refine ⟨hu, fun x i => ?_⟩
    simp [h0, (h x).eq i]

/-- The acceleration of a body at rest vanishes. -/
theorem partialDeriv_zero_static {U : (Fin 3 → ℝ) → Fin 3 → ℝ} (hU : ContDiff ℝ 2 U) (i : Fin 3)
    (x : Event) : partialDeriv 0 (partialDeriv 0 fun y => static U y i) x = 0 := by
  have h : ∀ y : Event, partialDeriv 0 (fun y => static U y i) y = 0 := by
    intro y
    have hd : DifferentiableAt ℝ (fun y => static U y i) y := by
      have : Differentiable ℝ fun y : Event => U (Fin.tail y) i :=
        (differentiable_pi.1 (hU.differentiable two_ne_zero) i).comp
          (differentiable_pi.2 fun k => differentiable_apply k.succ)
      exact this y
    have hline : HasDerivAt (fun s : ℝ => static U (y + s • Pi.single 0 1) i)
        (partialDeriv 0 (fun y => static U y i) y) 0 :=
      hd.hasFDerivAt.hasLineDerivAt (Pi.single 0 1)
    have hconst : (fun s : ℝ => static U (y + s • Pi.single 0 1) i)
        = fun _ => static U y i := by
      funext s
      have : Fin.tail (y + s • Pi.single 0 1 : Event) = Fin.tail y := by
        funext k
        simp [Fin.tail, Fin.succ_ne_zero]
      simp only [static, this]
    rw [hconst] at hline
    exact hline.unique (hasDerivAt_const 0 _)
  simp [funext h]

end PhysicsMath.Elasticity.Statics
