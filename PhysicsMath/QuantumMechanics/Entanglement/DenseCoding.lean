module

public import PhysicsMath.QuantumMechanics.Channels.Examples.Teleportation
public import PhysicsMath.QuantumMechanics.Information.HolevoBound

/-!
# Dense coding

One qubit of a Bell pair, on which one of the four operations `X^m₁ Z^m₂` acts, carries two bits:
the Bell measurement of the pair reads the message `m` with certainty. Without entanglement a
system of dimension `d` cannot do this: if `n` messages are encoded in its states, the mean
probability of guessing the message is at most `d/n`, for any measurement.

## Physical assumptions
None beyond the postulates of quantum mechanics and the composition postulate.

## Main definitions
- `denseState m`: the pair after the operation of the message `m` on the first qubit

## Main results
- `born_denseState`: **the Bell measurement reads the message with certainty**
- `mean_success_le`: `n` messages in states of a `d`-dimensional system are guessed with a mean
  probability of at most `d/n`

## Not covered
Noise in the pair or in the operations.

## References
- C. H. Bennett, S. J. Wiesner, *Communication via one- and two-particle operators on
  Einstein-Podolsky-Rosen states*, Phys. Rev. Lett. 69, 2881 (1992),
  doi 10.1103/PhysRevLett.69.2881
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct ComplexOrder

namespace PhysicsMath.QuantumMechanics.Entanglement

open Foundations Foundations.SpinHalf Composite MixedStates MixedStates.DensityOperator
  Channels.Teleportation Information InnerProductSpace

/-- The operation of the message `m` on the first qubit turns the Bell pair into the Bell vector
`m`. -/
theorem correction_rTensor_bellVec (m : Outcome) :
    (correction m).rTensor Spinor bellVec = bellBasis m := by
  have h0 : (!₂[1, 0] : Spinor) = e 0 := by
    ext i
    fin_cases i <;> simp
  have h1 : (!₂[0, 1] : Spinor) = e 1 := by
    ext i
    fin_cases i <;> simp
  rw [bellBasis_apply, bellVector, bellVec, h0, h1, map_smul, map_add, Fin.sum_univ_two,
    ContinuousLinearMap.rTensor_tmul, ContinuousLinearMap.rTensor_tmul]

/-- The state of the pair after the operation of the message `m`. -/
noncomputable def denseState (m : Outcome) : State (Spinor ⊗[ℂ] Spinor) :=
  ⟨(correction m).rTensor Spinor bell.vec, by
    change ‖(correction m).rTensor Spinor bellVec‖ = 1
    rw [correction_rTensor_bellVec, bellBasis.orthonormal.1]⟩

/-- **Dense coding**: the Bell measurement gives the message `m` with certainty. -/
theorem born_denseState (m : Outcome) {p : Outcome → ℝ}
    (hp : IsBornDistribution bellMeasurement (denseState m) p) (m' : Outcome) :
    p m' = if m' = m then 1 else 0 := by
  rw [hp.born]
  change ‖rankOne ℂ (bellBasis m') (bellBasis m') ((correction m).rTensor Spinor bellVec)‖ ^ 2 = _
  rw [correction_rTensor_bellVec, rankOne_apply, norm_smul, bellBasis.orthonormal.1, mul_one,
    bellBasis.inner_eq_ite]
  split_ifs <;> simp

/-! ### Without entanglement -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]

/-- A density operator is at most the identity: `⟨u, ρ u⟩ ≤ ‖u‖²`. -/
theorem re_inner_densityOperator_le (ρ : DensityOperator H) (u : H) :
    (⟪u, ρ.op u⟫_ℂ).re ≤ ‖u‖ ^ 2 := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  set v : H := (‖u‖ : ℂ)⁻¹ • u with hv
  have hn : ‖v‖ = 1 := by
    rw [hv, norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have h := ρ.expectation_nonneg
    (isStarProjection_rankOne_self (𝕜 := ℂ) hn).one_sub.nonneg
  have htr : tr (ρ.op * rankOne ℂ v v) = ⟪v, ρ.op v⟫_ℂ := tr_mul_rankOne _ _ _
  rw [expectation_sub, expectation_one, DensityOperator.expectation, htr] at h
  have hvv : ⟪v, ρ.op v⟫_ℂ = ((‖u‖⁻¹ ^ 2 : ℝ) : ℂ) * ⟪u, ρ.op u⟫_ℂ := by
    rw [hv, map_smul, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal]
    push_cast
    ring
  rw [hvv, Complex.re_ofReal_mul, sub_nonneg, inv_pow,
    inv_mul_le_one₀ (by positivity)] at h
  exact h

/-- The probability of an outcome is at most the trace of its effect. -/
theorem prob_le_re_tr_effect {μ : Type*} [Fintype μ] (M : EffectMeasurement H μ)
    (ρ : DensityOperator H) (y : μ) : M.prob ρ y ≤ (tr (M.effect y)).re := by
  obtain ⟨n, u, hu⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp (M.isPositive y)
  rw [EffectMeasurement.prob, hu, Finset.mul_sum, tr_sum, tr_sum, Complex.re_sum,
    Complex.re_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [tr_mul_rankOne, tr_rankOne, inner_self_eq_norm_sq_to_K]
  exact (re_inner_densityOperator_le ρ (u k)).trans_eq (by norm_cast)

/-- **Without entanglement** a system of dimension `d` cannot carry more than `d` messages
reliably: if the message `k` of `n` equally likely ones is encoded in the state `ρ k`, the mean
probability that a measurement names it is at most `d/n`. -/
theorem mean_success_le {κ : Type*} [Fintype κ] (ρ : κ → DensityOperator H)
    (M : EffectMeasurement H κ) :
    (∑ k, M.prob (ρ k) k) / Fintype.card κ ≤ Module.finrank ℂ H / Fintype.card κ := by
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum fun k _ => prob_le_re_tr_effect M (ρ k) k).trans_eq ?_
  have h1 : tr (1 : H →L[ℂ] H) = Module.finrank ℂ H := by
    change LinearMap.trace ℂ H LinearMap.id = _
    rw [LinearMap.trace_id]
  rw [← Complex.re_sum, ← tr_sum, M.sum_effect, h1, Complex.natCast_re]

end PhysicsMath.QuantumMechanics.Entanglement
