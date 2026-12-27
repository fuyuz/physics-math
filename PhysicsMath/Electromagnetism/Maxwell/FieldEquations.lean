module

public import PhysicsMath.Electromagnetism.Maxwell.Basic

/-!
# The inhomogeneous Maxwell equations

The equations `∂_μ F^μν = J^ν` as a predicate on the potential. This file only states them;
`StationaryAction.lean` derives them from stationary action.

## Main definitions
- `SolvesMaxwell J A`: the `C²` potential `A` satisfies `∂_μ F^μν = J^ν`

## Main results
- `SolvesMaxwell.continuous_current`: the current of a solution is continuous

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §30
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open scoped ContDiff

namespace PhysicsMath.Electromagnetism.Maxwell

/-- The potential `A` is `C²` and solves the inhomogeneous Maxwell equations
`∑_μ ∂_μ F^μν = J^ν`. -/
structure SolvesMaxwell (J : Current) (A : Potential) : Prop where
  contDiff : ContDiff ℝ 2 A
  equation : ∀ (x : FourVector) (ν : Fin 4),
    ∑ μ, partialDeriv μ (fun y => fieldStrengthUp A y μ ν) x = J x ν

/-- The left side of the field equations is continuous, so the current of a solution is. -/
theorem SolvesMaxwell.continuous_current {J : Current} {A : Potential} (h : SolvesMaxwell J A) :
    Continuous J := by
  refine continuous_pi fun ν => ?_
  have hsum : Continuous fun x => ∑ μ, partialDeriv μ (fun y => fieldStrengthUp A y μ ν) x :=
    continuous_finsetSum _ fun μ _ =>
      continuous_partialDeriv (contDiff_fieldStrengthUp (n := 1) h.contDiff μ ν)
  exact hsum.congr fun x => h.equation x ν

end PhysicsMath.Electromagnetism.Maxwell
