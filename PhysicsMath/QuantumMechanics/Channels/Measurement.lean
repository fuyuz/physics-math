module

public import PhysicsMath.Mathematics.ProportionalVectors
public import PhysicsMath.QuantumMechanics.Channels.Kraus

/-!
# Measurements are channels; no information without disturbance

The channel with the Kraus operators `P i` of a projective measurement is `ρ ↦ ∑ i, P i ρ P i`.
According to the Lüders rule it describes a measurement whose outcome is ignored. That rule is
neither derived nor assumed here: the theorems are about this channel. The main result is that a
channel that leaves every state unchanged can give no information: each of its Kraus operators is a
multiple of the identity, so the probabilities of its outcomes are the same for all states.

## Main definitions
- `dephasing M`: `X ↦ ∑ i, P i X P i`

## Main results
- `isChannel_dephasing`: a measurement with ignored outcome is a channel
- `exists_smul_one_of_krausMap_eq_id`: **no information without disturbance**, for the Kraus
  operators of any channel
- `dephasing_eq_id_iff`: a projective measurement leaves all states unchanged if and only if it is
  trivial

## Not covered
The state after a measurement *conditioned* on an outcome (the projection postulate). Nothing here
derives which Kraus operators a given apparatus has.

## References
- G. Lüders, *Über die Zustandsänderung durch den Meßprozeß*, Ann. Phys. 443, 322 (1950)
- P. Busch, M. Grabowski, P. Lahti, *Operational Quantum Physics* (1995), Ch. III
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct ComplexOrder

namespace PhysicsMath.QuantumMechanics.Channels

open Foundations Mathematics MixedStates MixedStates.DensityOperator InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {ι : Type*} [Fintype ι]

/-- **No information without disturbance**: if the map with Kraus operators `V k` leaves every
state unchanged, every `V k` is a multiple of the identity. -/
theorem exists_smul_one_of_krausMap_eq_id (V : ι → Op H)
    (h : ∀ ρ : DensityOperator H, krausMap V ρ.op = ρ.op) (k : ι) :
    ∃ c : ℂ, V k = c • 1 := by
  have hid : krausMap V = LinearMap.id := ext_densityOperator h
  have hv : ∀ v : H, ∃ c : ℂ, V k v = c • v := fun v => by
    refine exists_eq_smul_of_sum_rankOne_eq (fun j => V j v) v ?_ k
    have := LinearMap.congr_fun hid (rankOne ℂ v v)
    rw [krausMap_apply, LinearMap.id_apply] at this
    conv_rhs => rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [rankOne_comp, comp_rankOne, ContinuousLinearMap.adjoint_adjoint]
  obtain ⟨c, hc⟩ := exists_forall_eq_smul (V k : H →ₗ[ℂ] H) ⊤ fun v _ => hv v
  exact ⟨c, ContinuousLinearMap.ext fun v => hc v Submodule.mem_top⟩

/-! ### Projective measurements -/

/-- The change of the state by the measurement `M` when the outcome is ignored. -/
noncomputable def dephasing (M : ProjectiveMeasurement H ι) : SuperOp H H := krausMap M.proj

omit [FiniteDimensional ℂ H] in
/-- `dephasing M X = ∑ i, P i X P i`. -/
theorem dephasing_apply (M : ProjectiveMeasurement H ι) (X : Op H) :
    dephasing M X = ∑ i, M.proj i * X * M.proj i := by
  refine (krausMap_apply M.proj X).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [← ContinuousLinearMap.star_eq_adjoint, (M.isStarProjection i).isSelfAdjoint.star_eq]
  rfl

/-- **A measurement whose outcome is ignored is a channel.** -/
theorem isChannel_dephasing (M : ProjectiveMeasurement H ι) : IsChannel (dephasing M) := by
  refine isChannel_krausMap _ ?_
  conv_rhs => rw [← M.sum_proj]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ContinuousLinearMap.star_eq_adjoint, (M.isStarProjection i).isSelfAdjoint.star_eq]
  exact (M.isStarProjection i).isIdempotentElem.eq

/-- **A projective measurement does not disturb any state if and only if it is trivial**: every
projection is `0` or `1`, so the outcome is certain before the measurement. -/
theorem dephasing_eq_id_iff (M : ProjectiveMeasurement H ι) :
    (∀ ρ : DensityOperator H, dephasing M ρ.op = ρ.op) ↔ ∀ i, M.proj i = 0 ∨ M.proj i = 1 := by
  constructor
  · intro h i
    obtain ⟨c, hc⟩ := exists_smul_one_of_krausMap_eq_id M.proj h i
    cases subsingleton_or_nontrivial H
    · exact Or.inl (Subsingleton.elim _ _)
    have hidem := (M.isStarProjection i).isIdempotentElem.eq
    rw [hc, smul_mul_smul_comm, one_mul] at hidem
    have hc2 : c * c = c := smul_left_injective ℂ (one_ne_zero (α := Op H)) hidem
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp hc2 with rfl | rfl
    · exact Or.inl (by rw [hc, zero_smul])
    · exact Or.inr (by rw [hc, one_smul])
  · intro h ρ
    have hX : ∀ i, M.proj i * ρ.op * M.proj i = ρ.op * M.proj i := fun i => by
      rcases h i with h0 | h1
      · rw [h0, mul_zero, mul_zero]
      · rw [h1, one_mul]
    rw [dephasing_apply]
    simp only [hX, ← Finset.mul_sum, M.sum_proj, mul_one]

end PhysicsMath.QuantumMechanics.Channels
