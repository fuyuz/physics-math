module

public import PhysicsMath.QuantumMechanics.Entanglement.SpinDirection

/-!
# Intercept and resend

In the key distribution of Bennett and Brassard the sender prepares one of the four states of spin
up or down along `z` or `x`, chosen at random, and the receiver measures along the same axis in the
runs that are kept. An eavesdropper who measures the spin along a direction `n` and sends on the
state that was found produces an error with the probability `1/2 - (n_x² + n_z²)/4 ≥ 1/4`, in the
mean over the two axes and the two bits.

## Physical assumptions
None beyond the postulates of quantum mechanics. The kind of attack is an input that describes the
eavesdropper.

## Main definitions
- `interceptError n χ m ψ`: the probability that the receiver obtains the wrong bit
- `meanError n χ`: its mean over the two axes and the two bits

## Main results
- `interceptError_eq`: it is `(1 - (n·m)²)/2`
- `meanError_eq`: **the mean probability of an error is `1/2 - (n_x² + n_z²)/4`**
- `one_quarter_le_meanError`, `meanError_eq_one_quarter_iff`: at least `1/4`, with equality exactly
  for `n_y = 0`
- `undetected_le`: in `k` independent rounds that are compared no error occurs with a
  probability of at most `(3/4)ᵏ`

## Not covered
Other attacks, in particular ones with a probe that is measured later, noise, and the security of
the key that is distilled.

## References
- C. H. Bennett, G. Brassard, *Quantum cryptography: Public key distribution and coin tossing*
  (1984), reprinted in Theor. Comput. Sci. 560, 7 (2014), doi 10.1016/j.tcs.2014.05.025
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.QuantumMechanics.Cryptography

open Foundations Foundations.SpinHalf Nonlocality Entanglement

/-- The axis `z` (basis `0`) or `x` (basis `1`) of the protocol. -/
noncomputable def bb84Axis (β : Fin 2) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single (if β = 0 then 2 else 0) 1

/-- The axes are unit vectors. -/
theorem norm_bb84Axis (β : Fin 2) : ‖bb84Axis β‖ = 1 := by
  simp [bb84Axis]

/-- The data of the protocol and of the attack: the eavesdropper measures along the unit vector
`n` and sends on the state `χ e` of the outcome `e`; the sender prepares the state `ψ β c` of the
bit `c` in the basis `β`. -/
structure IsInterceptResend (n : EuclideanSpace ℝ (Fin 3)) (χ : Fin 2 → State Spinor)
    (ψ : Fin 2 → Fin 2 → State Spinor) : Prop where
  /-- The eavesdropper sends on an eigenstate of her outcome. -/
  resend : ∀ e, spinOp n (χ e).vec = (sign e : ℂ) • (χ e).vec
  /-- The sender prepares an eigenstate of the spin along the axis of the basis. -/
  prepare : ∀ β c, spinOp (bb84Axis β) (ψ β c).vec = (sign c : ℂ) • (ψ β c).vec

/-- **The data of the attack exist** for every direction of the eavesdropper. -/
theorem exists_isInterceptResend {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    ∃ (χ : Fin 2 → State Spinor) (ψ : Fin 2 → Fin 2 → State Spinor),
      IsInterceptResend n χ ψ := by
  choose χ hχ using fun e => exists_spinOp_eigenstate hn e
  choose ψ hψ using fun β c => exists_spinOp_eigenstate (norm_bb84Axis β) c
  exact ⟨χ, ψ, hχ, hψ⟩

/-- The probability that the receiver, who measures along the unit vector `m`, obtains the other bit
than `c`, when the eavesdropper has measured the state `ψ` along `n`: the sum over her outcomes `e`
of the probability of `e` times the probability of the wrong outcome in `χ e`. -/
noncomputable def interceptError (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1)
    (χ : Fin 2 → State Spinor) (m : EuclideanSpace ℝ (Fin 3)) (hm : ‖m‖ = 1) (c : Fin 2)
    (ψ : State Spinor) : ℝ :=
  ∑ e, ‖(spinMeasurement n hn).proj e ψ.vec‖ ^ 2
    * ‖(spinMeasurement m hm).proj (1 - c) (χ e).vec‖ ^ 2

/-- The other bit has the opposite sign. -/
private theorem sign_one_sub (c : Fin 2) : sign (1 - c) = -sign c := by
  fin_cases c <;> simp

/-- **The probability of an error** for a state along `m` is `(1 - (n·m)²)/2`. -/
theorem interceptError_eq {n m : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    {χ : Fin 2 → State Spinor} (hχ : ∀ e, spinOp n (χ e).vec = (sign e : ℂ) • (χ e).vec)
    {c : Fin 2} {ψ : State Spinor} (hψ : spinOp m ψ.vec = (sign c : ℂ) • ψ.vec) :
    interceptError n hn χ m hm c ψ = (1 - ⟪n, m⟫_ℝ ^ 2) / 2 := by
  have hs : ∀ a : Fin 2, sign a ^ 2 = 1 := fun a => by rw [sq, sign_mul_self]
  have h1 : ∀ e, ‖(spinMeasurement n hn).proj e ψ.vec‖ ^ 2
      = (1 + sign e * (sign c * ⟪m, n⟫_ℝ)) / 2 := fun e => by
    rw [born_spinMeasurement, expectation_spinOp_of_eigen (hs c) hψ]
  have h2 : ∀ e, ‖(spinMeasurement m hm).proj (1 - c) (χ e).vec‖ ^ 2
      = (1 + -sign c * (sign e * ⟪n, m⟫_ℝ)) / 2 := fun e => by
    rw [born_spinMeasurement, expectation_spinOp_of_eigen (hs e) (hχ e), sign_one_sub]
  simp only [interceptError, h1, h2, Fin.sum_univ_two, sign_zero, sign_one, real_inner_comm n m]
  have hc := hs c
  linear_combination (-⟪n, m⟫_ℝ ^ 2 / 2) * hc

/-- The probability of an error in the mean over the two bases and the two bits. -/
noncomputable def meanError (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1)
    (χ : Fin 2 → State Spinor) (ψ : Fin 2 → Fin 2 → State Spinor) : ℝ :=
  (∑ β, ∑ c, interceptError n hn χ (bb84Axis β) (norm_bb84Axis β) c (ψ β c)) / 4

variable {n : EuclideanSpace ℝ (Fin 3)} {χ : Fin 2 → State Spinor}
  {ψ : Fin 2 → Fin 2 → State Spinor}

/-- **The mean probability of an error** is `1/2 - (n_x² + n_z²)/4`. -/
theorem meanError_eq (hn : ‖n‖ = 1) (h : IsInterceptResend n χ ψ) :
    meanError n hn χ ψ = 1 / 2 - (n 0 ^ 2 + n 2 ^ 2) / 4 := by
  have h1 : ∀ β c, interceptError n hn χ (bb84Axis β) (norm_bb84Axis β) c (ψ β c)
      = (1 - ⟪n, bb84Axis β⟫_ℝ ^ 2) / 2 := fun β c =>
    interceptError_eq hn _ h.resend (h.prepare β c)
  rw [meanError]
  simp only [h1, Fin.sum_univ_two]
  simp [bb84Axis, EuclideanSpace.inner_single_right]
  ring

/-- `n_x² + n_y² + n_z² = 1` for a unit vector. -/
private theorem sq_add_sq_add_sq (hn : ‖n‖ = 1) : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq n
  rw [hn, one_pow, Fin.sum_univ_three] at h
  exact h.symm

/-- **The eavesdropper produces an error with a probability of at least `1/4`.** -/
theorem one_quarter_le_meanError (hn : ‖n‖ = 1) (h : IsInterceptResend n χ ψ) :
    1 / 4 ≤ meanError n hn χ ψ := by
  rw [meanError_eq hn h]
  nlinarith [sq_add_sq_add_sq hn, sq_nonneg (n 1)]

/-- The error is `1/4` exactly if the direction of the eavesdropper has no component along `y`. -/
theorem meanError_eq_one_quarter_iff (hn : ‖n‖ = 1) (h : IsInterceptResend n χ ψ) :
    meanError n hn χ ψ = 1 / 4 ↔ n 1 = 0 := by
  rw [meanError_eq hn h]
  have hs := sq_add_sq_add_sq hn
  constructor
  · intro h1
    exact pow_eq_zero_iff two_ne_zero |>.mp (show n 1 ^ 2 = 0 by linarith)
  · intro h1
    rw [h1] at hs
    linarith

/-- **The eavesdropper stays undetected with a probability of at most `(3/4)ᵏ`**: in `k`
independent rounds, with a direction of measurement in each, the probability that the basis and the
bit drawn in each round with equal weights give no error in any round is the product of the single
probabilities, and at most `(3/4)ᵏ`. -/
theorem undetected_le {k : ℕ} (n : Fin k → EuclideanSpace ℝ (Fin 3)) (hn : ∀ i, ‖n i‖ = 1)
    (χ : Fin k → Fin 2 → State Spinor) (ψ : Fin 2 → Fin 2 → State Spinor)
    (h : ∀ i, IsInterceptResend (n i) (χ i) ψ) :
    ∑ r : Fin k → Fin 2 × Fin 2, ∏ i, (1 / 4 * (1 - interceptError (n i) (hn i) (χ i)
        (bb84Axis (r i).1) (norm_bb84Axis _) (r i).2 (ψ (r i).1 (r i).2)))
      = ∏ i, (1 - meanError (n i) (hn i) (χ i) ψ)
    ∧ ∏ i, (1 - meanError (n i) (hn i) (χ i) ψ) ≤ (3 / 4) ^ k := by
  have hsingle : ∀ i, ∑ s : Fin 2 × Fin 2, 1 / 4 * (1 - interceptError (n i) (hn i) (χ i)
        (bb84Axis s.1) (norm_bb84Axis _) s.2 (ψ s.1 s.2))
      = 1 - meanError (n i) (hn i) (χ i) ψ := fun i => by
    simp only [meanError, Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  have hle : ∀ i, 1 - meanError (n i) (hn i) (χ i) ψ ≤ 3 / 4 := fun i => by
    linarith [one_quarter_le_meanError (hn i) (h i)]
  have hnonneg : ∀ i, 0 ≤ 1 - meanError (n i) (hn i) (χ i) ψ := fun i => by
    rw [meanError_eq (hn i) (h i)]
    nlinarith [sq_nonneg (n i 0), sq_nonneg (n i 2)]
  refine ⟨?_, ?_⟩
  · simp only [← hsingle]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  · refine (Finset.prod_le_prod₀ (fun i _ => hnonneg i) fun i _ => hle i).trans_eq ?_
    rw [Finset.prod_const, Finset.card_fin]

end PhysicsMath.QuantumMechanics.Cryptography
