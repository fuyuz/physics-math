module

public import PhysicsMath.QuantumMechanics.OpenSystems.Reversible
public import PhysicsMath.QuantumMechanics.OpenSystems.TwoLevel

/-!
# Example: a two-level system that emits its energy

The levels `0` and `1` and one jump operator `|0⟩⟨1|`. This satisfies the postulate
`IsMemorylessEvolution`, so the postulate is consistent, and it allows evolutions that are not
unitary: no physical operation can undo this one.

## Main results
- `exists_irreversible_evolution`

## References
- H.-P. Breuer, F. Petruccione, *The Theory of Open Quantum Systems* (2002), §3.4
-/

@[expose] public section

open InnerProductSpace
open scoped NNReal InnerProductSpace

namespace PhysicsMath.QuantumMechanics.OpenSystems

open Foundations MixedStates MixedStates.DensityOperator Channels

/-- **There is an evolution without memory that is not unitary**: spontaneous emission. After one
unit of time no physical operation recovers the initial state. -/
theorem exists_irreversible_evolution :
    ∃ f : ℝ≥0 → DensityOperator (EuclideanSpace ℂ (Fin 2)) →
        DensityOperator (EuclideanSpace ℂ (Fin 2)),
      IsMemorylessEvolution f ∧
        ¬∃ g, IsPhysicalOperation g ∧ ∀ ρ, g (f 1 ρ) = ρ := by
  set b := EuclideanSpace.basisFun (Fin 2) ℂ with hb
  set c : Fin 2 → Fin 2 → ℂ := fun i j => if i = 1 ∧ j = 0 then 1 else 0 with hc
  set E : Fin 2 → ℝ := ![0, 1]
  have hK : IsSelfAdjoint (levelHamiltonian b E : Op (EuclideanSpace ℂ (Fin 2))) :=
    (levelHamiltonian b E).2
  set f := lindbladEvolution _ hK (levelJumps b c)
  have hf : IsGenerator f (levelGenerator b E c) := isGenerator_lindbladEvolution hK _
  have hmem : IsMemorylessEvolution f := isMemorylessEvolution_lindbladEvolution hK _
  refine ⟨f, hmem, fun ⟨g, hg, h⟩ => ?_⟩
  obtain ⟨U, hU⟩ := exists_unitary_of_recovery (hmem.physical 1) hg h
  set ρ := ofState (⟨b 1, b.norm_eq_one 1⟩ : State (EuclideanSpace ℂ (Fin 2))) with hρ
  have hρop : ρ.op = rankOne ℂ (b 1) (b 1) := rfl
  -- a unitary image of a pure state is a projection
  have hidem : (f 1 ρ).op * (f 1 ρ).op = (f 1 ρ).op := by
    have h1 : ρ.op * ρ.op = ρ.op := by
      rw [hρop, ContinuousLinearMap.mul_def, rankOne_comp_rankOne, b.inner_eq_ite,
        ite_eq_left rfl, one_smul]
    have hUU : star (U : Op (EuclideanSpace ℂ (Fin 2))) * U = 1 := Unitary.coe_star_mul_self U
    rw [hU, show U * ρ.op * star (U : Op (EuclideanSpace ℂ (Fin 2))) * (U * ρ.op * star ↑U)
        = U * (ρ.op * (star ↑U * U) * ρ.op) * star ↑U by simp only [mul_assoc], hUU, mul_one,
      h1]
  -- but the excited population has decayed to `e⁻¹`
  have hdown : levelRates c 1 0 = 1 := by simp [levelRates, hc]
  have hpop : population b (f 1 ρ) 1 = Real.exp (-1) := by
    have h1 : population b ρ 1 = 1 := by
      simp [population, hρop, rankOne_apply]
    rw [spontaneousEmission b E c hf (by simp [levelRates, hc]), h1, hdown, NNReal.coe_one,
      one_mul, mul_one]
  have hcoh : ⟪b 1, (f 1 ρ).op (b 0)⟫_ℂ = 0 := by
    rw [twoLevel_coherence b E c hf, hρop, rankOne_apply, b.inner_eq_ite, ite_eq_right (by decide),
      zero_smul, inner_zero_right, mul_zero]
  have hdiag : ⟪b 1, (f 1 ρ).op (b 1)⟫_ℂ = (Real.exp (-1) : ℂ) := by
    rw [← hpop]
    exact Complex.eq_re_of_ofReal_le (r := 0)
      (by rw [Complex.ofReal_zero]; exact (f 1 ρ).isPositive.inner_nonneg_right (b 1))
  have hsq : ⟪b 1, ((f 1 ρ).op * (f 1 ρ).op) (b 1)⟫_ℂ
      = (Real.exp (-1) : ℂ) * Real.exp (-1) := by
    rw [mul_apply_eq_comp, ← (f 1 ρ).isPositive.isSymmetric.apply_clm,
      ← b.sum_inner_mul_inner, Fin.sum_univ_two]
    have h0 : ⟪(f 1 ρ).op (b 1), b 0⟫_ℂ = 0 := by
      rw [(f 1 ρ).isPositive.isSymmetric.apply_clm, hcoh]
    rw [h0, zero_mul, zero_add, (f 1 ρ).isPositive.isSymmetric.apply_clm, hdiag]
  rw [hidem, hdiag, ← Complex.ofReal_mul] at hsq
  have h1 := Complex.ofReal_injective hsq
  have h2 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  nlinarith [Real.exp_pos (-1)]

end PhysicsMath.QuantumMechanics.OpenSystems
