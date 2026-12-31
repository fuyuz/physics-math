module

public import PhysicsMath.QuantumMechanics.Channels.ErrorCorrection

/-!
# One recovery for all combinations of the errors

If a channel `R` restores every code state after the noise with the Kraus operators `E a`, then the
same channel restores it after every noise whose Kraus operators act on the code as linear
combinations of the `E a` (discretization of errors).

## Physical assumptions
None beyond the postulates of quantum mechanics. The recovery is a perfect operation.

## Main results
- `recovery_of_linearCombinations`

## Not covered
Faulty recovery operations and errors that accumulate in time.

## References
- E. Knill, R. Laflamme, *Theory of quantum error-correcting codes*, Phys. Rev. A **55**, 900
  (1997), doi 10.1103/PhysRevA.55.900
- P. W. Shor, *Scheme for reducing decoherence in quantum computer memory*, Phys. Rev. A **52**,
  R2493 (1995), doi 10.1103/PhysRevA.52.R2493
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder ComplexConjugate

namespace PhysicsMath.QuantumMechanics.QuantumCodes

open Foundations Mathematics MixedStates MixedStates.DensityOperator InnerProductSpace Channels

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **One recovery for all linear combinations**: if `R` restores the code after the errors `E a`,
it restores it after every noise `K i` that acts on the code as linear combinations of the `E a` and
preserves the trace of code states. -/
theorem recovery_of_linearCombinations {P : Op H} (hP : IsStarProjection P) {E : ι → Op H}
    {R : SuperOp H H} (hR : IsChannel R)
    (hcorr : ∀ ρ : DensityOperator H, IsCodeState P ρ → R (krausMap E ρ.op) = ρ.op)
    {K : κ → Op H} (c : κ → ι → ℂ) (hK : ∀ i, K i * P = ∑ a, c i a • (E a * P))
    (htr : P * (∑ i, (K i).adjoint ∘L K i) * P = P) (ρ : DensityOperator H)
    (hρ : IsCodeState P ρ) : R (krausMap K ρ.op) = ρ.op := by
  obtain ⟨n, V, hV, rfl⟩ := (isChannel_iff_kraus R).mp hR
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have hPs : star P = P := hP.isSelfAdjoint.star_eq
  have hE := fun k a => exists_smul_of_recovery hP hcorr k a
  choose e he using hE
  set D : Fin n → κ → ℂ := fun k i => ∑ a, c i a * e k a with hD
  have hVK : ∀ k i, V k * K i * P = D k i • P := by
    intro k i
    rw [mul_assoc, hK, Finset.mul_sum, hD]
    simp only [mul_smul_comm, ← mul_assoc, he, smul_smul, Finset.sum_smul]
  have hρP : P * ρ.op = ρ.op := by
    conv_lhs => rw [← hρ]
    rw [← mul_assoc, ← mul_assoc, hPP]
    exact hρ
  have hPρ : ρ.op * P = ρ.op := by
    conv_lhs => rw [← hρ]
    rw [mul_assoc, hPP]
    exact hρ
  have hterm : ∀ k i, V k * (K i * ρ.op * star (K i)) * star (V k)
      = (D k i * conj (D k i)) • ρ.op := by
    intro k i
    have h : V k * (K i * ρ.op * star (K i)) * star (V k)
        = (V k * K i * P) * ρ.op * star (V k * K i * P) := by
      conv_lhs => rw [← hρ]
      simp only [star_mul, hPs, mul_assoc]
    rw [h, hVK, star_smul, hPs, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, hρP, hPρ,
      smul_smul]
    rfl
  have hsum : krausMap V (krausMap K ρ.op) = (∑ k, ∑ i, D k i * conj (D k i)) • ρ.op := by
    have h : krausMap V (krausMap K ρ.op)
        = ∑ k, ∑ i, V k * (K i * ρ.op * star (K i)) * star (V k) := by
      rw [krausMap_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
      rfl
    simp only [h, hterm, ← Finset.sum_smul]
  have hnorm : (∑ k, ∑ i, D k i * conj (D k i)) • P = P := by
    have hV' : ∑ k, star (V k) * V k = 1 := hV
    have h : ∀ i, ∑ k, star (V k * K i * P) * (V k * K i * P)
        = P * star (K i) * K i * P := fun i => by
      have : ∀ k, star (V k * K i * P) * (V k * K i * P)
          = P * star (K i) * (star (V k) * V k) * K i * P := fun k => by
        simp only [star_mul, hPs, mul_assoc]
      simp only [this, ← Finset.sum_mul, ← Finset.mul_sum, hV', mul_one]
    have h2 : ∀ k i, star (V k * K i * P) * (V k * K i * P) = (D k i * conj (D k i)) • P := by
      intro k i
      rw [hVK, star_smul, hPs, smul_mul_smul_comm, hPP, mul_comm]
      rfl
    calc (∑ k, ∑ i, D k i * conj (D k i)) • P
        = ∑ i, ∑ k, star (V k * K i * P) * (V k * K i * P) := by
          rw [Finset.sum_comm, Finset.sum_smul]
          exact Finset.sum_congr rfl fun i _ => by simp only [h2, Finset.sum_smul]
      _ = P * (∑ i, (K i).adjoint ∘L K i) * P := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [h, mul_assoc P]
          rfl
      _ = P := htr
  rw [hsum]
  by_cases hP0 : P = 0
  · have h0 : ρ.op = 0 := by rw [← hρ, hP0, zero_mul, zero_mul]
    rw [h0, smul_zero]
  · have h1 : (∑ k, ∑ i, D k i * conj (D k i)) = 1 := by
      have h : ((∑ k, ∑ i, D k i * conj (D k i)) - 1) • P = 0 := by
        rw [sub_smul, one_smul, hnorm, sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right hP0)
    rw [h1, one_smul]

end PhysicsMath.QuantumMechanics.QuantumCodes
