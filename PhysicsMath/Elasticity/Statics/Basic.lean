module

public import PhysicsMath.Elasticity.Linear.StationaryAction

/-!
# The equations of an elastic body at a point

A body with a surface, a defect, a hole or a load at a point satisfies the equations only inside the
body and away from the singularity. This file states the library's equation of Navier and Cauchy
without body force, with and without acceleration, at a single event, and connects it with
`SolvesNavierCauchy`.

## Physical assumptions
- The equation of Navier and Cauchy `SolvesNavierCauchy` (it follows from stationary action,
  `Linear/StationaryAction.lean`) for a displacement that does not depend on the time.

## Main definitions
- `IsEquilibriumAt lam mu u x`
- `IsSolutionAt ρ lam mu u x`: the equation of motion at one event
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

private theorem fderiv_tail (x : Event) :
    HasFDerivAt (fun y : Event => Fin.tail y)
      (ContinuousLinearMap.pi fun k : Fin 3 =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k.succ) x :=
  hasFDerivAt_pi.2 fun k => hasFDerivAt_apply k.succ x

/-- A field that does not depend on the time has no time derivative. -/
theorem partialDeriv_static_zero (g : (Fin 3 → ℝ) → ℝ) (x : Event) :
    partialDeriv 0 (fun y : Event => g (Fin.tail y)) x = 0 := by
  by_cases hd : DifferentiableAt ℝ (fun y : Event => g (Fin.tail y)) x
  swap
  · simp [partialDeriv, fderiv_zero_of_not_differentiableAt hd]
  have hline : HasDerivAt (fun s : ℝ => g (Fin.tail (x + s • Pi.single 0 1 : Event)))
      (partialDeriv 0 (fun y : Event => g (Fin.tail y)) x) 0 :=
    hd.hasFDerivAt.hasLineDerivAt (Pi.single 0 1)
  have hconst : (fun s : ℝ => g (Fin.tail (x + s • Pi.single 0 1 : Event)))
      = fun _ => g (Fin.tail x) := by
    funext s
    have : Fin.tail (x + s • Pi.single 0 1 : Event) = Fin.tail x := by
      funext k
      simp [Fin.tail, Fin.succ_ne_zero]
    rw [this]
  rw [hconst] at hline
  exact hline.unique (hasDerivAt_const 0 _)

/-- The spatial derivatives of a field that does not depend on the time. -/
theorem partialDeriv_static_succ {g : (Fin 3 → ℝ) → ℝ} {x : Event}
    (hg : DifferentiableAt ℝ g (Fin.tail x)) (j : Fin 3) :
    partialDeriv j.succ (fun y : Event => g (Fin.tail y)) x = partialDeriv j g (Fin.tail x) := by
  have h : HasFDerivAt (fun y : Event => g (Fin.tail y))
      ((fderiv ℝ g (Fin.tail x)).comp (ContinuousLinearMap.pi fun k : Fin 3 =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k.succ)) x :=
    hg.hasFDerivAt.comp x (fderiv_tail x)
  rw [partialDeriv, partialDeriv, h.fderiv, ContinuousLinearMap.comp_apply]
  congr 1
  funext k
  simp [Pi.single_apply, Fin.succ_inj]

/-- The acceleration of a body at rest vanishes. -/
theorem partialDeriv_zero_static (U : (Fin 3 → ℝ) → Fin 3 → ℝ) (i : Fin 3) (x : Event) :
    partialDeriv 0 (partialDeriv 0 fun y => static U y i) x = 0 := by
  have h : (partialDeriv 0 fun y => static U y i) = fun _ => 0 :=
    funext fun y => partialDeriv_static_zero (fun p => U p i) y
  rw [h]
  simp [partialDeriv]

/-- The displacement `u` satisfies the **equation of motion at the event** `x`, without body
force: `ρ ∂_t² u_i = (lam + mu) ∂_i (div u) + mu Δu_i`. It is the equation of `SolvesNavierCauchy`
at one event, for bodies with boundaries or defects. -/
structure IsSolutionAt (ρ lam mu : ℝ) (u : VectorField) (x : Event) : Prop where
  contDiffAt : ContDiffAt ℝ 2 u x
  /-- Mass times acceleration is the force of the stresses, per volume. -/
  eq : ∀ i, ρ * partialDeriv 0 (partialDeriv 0 fun y => u y i) x
    = (lam + mu) * partialDeriv i.succ (spatialDiv u) x + mu * spatialLaplacian (fun y => u y i) x

/-- A solution of the equation of motion without body force is a solution at every event. -/
theorem solvesNavierCauchy_iff_forall_isSolutionAt (hu : ContDiff ℝ 2 u) :
    SolvesNavierCauchy ρ lam mu 0 u ↔ ∀ x, IsSolutionAt ρ lam mu u x := by
  constructor
  · intro h x
    exact ⟨hu.contDiffAt, fun i => by simpa using h.eq x i⟩
  · intro h
    exact ⟨hu, fun x i => by simpa using (h x).eq i⟩

end PhysicsMath.Elasticity.Statics
