module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.StatisticalMechanics.SelfOrganization.ReactionNetworks.ComplexBalance

/-!
# Example: the isomerization `X ⇌ Y`

It satisfies the law of mass action (an explicit solution) and has a detailed balanced state, so
the assumptions of `ComplexBalance.lean` can be met.
-/

@[expose] public section

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

/-- `X ⇌ Y` with both rate constants `1`. -/
def isomerization : Network (Fin 2) (Fin 2) where
  reactant := ![![1, 0], ![0, 1]]
  product := ![![0, 1], ![1, 0]]
  rate _ := 1
  rate_pos _ := one_pos

/-- The concentrations relax to equality: `x = 1 + a e^{-2t}`, `y = 1 - a e^{-2t}`. -/
theorem obeysMassAction_isomerization (a : ℝ) : isomerization.ObeysMassAction
    fun t => ![1 + a * Real.exp (-2 * t), 1 - a * Real.exp (-2 * t)] := fun t _ => by
  have h : HasDerivAt (fun t : ℝ => a * Real.exp (-2 * t))
      (a * (Real.exp (-2 * t) * -2)) t := by
    have h := ((hasDerivAt_id t).const_mul (-2)).exp
    simpa using h.const_mul a
  refine (hasDerivAt_pi.mpr fun i => ?_).hasDerivWithinAt
  fin_cases i
  · refine (h.const_add 1).congr_deriv ?_
    simp [Network.massActionField, Network.massActionRate, Network.reactionVector, isomerization,
      Fin.sum_univ_two, Fin.prod_univ_two]
    ring
  · refine (h.const_sub 1).congr_deriv ?_
    simp [Network.massActionField, Network.massActionRate, Network.reactionVector, isomerization,
      Fin.sum_univ_two, Fin.prod_univ_two]
    ring

/-- The state `(1, 1)` is detailed balanced. -/
theorem isDetailedBalanced_isomerization : isomerization.IsDetailedBalanced ![1, 1] := by
  refine ⟨![1, 0], fun r => by fin_cases r <;> rfl, fun r => ?_⟩
  fin_cases r <;> refine ⟨rfl, rfl, ?_⟩ <;>
    simp [Network.massActionRate, isomerization, Fin.prod_univ_two]

end PhysicsMath.StatisticalMechanics.SelfOrganization
