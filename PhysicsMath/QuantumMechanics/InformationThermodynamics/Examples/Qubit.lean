module

public import PhysicsMath.QuantumMechanics.InformationThermodynamics.Feedback

/-!
# Feedback on a qubit: when the bound is reached

A qubit with the Hamiltonian `0`, so that it starts maximally mixed, is measured, and the
Hamiltonian is then changed depending on the outcome.

* A **noisy** measurement with error probability `ε`: if the final Hamiltonian of each outcome is
  chosen such that the post-measurement state is its Gibbs state, then `W = ΔF - I / β` exactly,
  with `I = log 2 - H(ε)`.
* A **projective** measurement: `I = log 2`, and no choice of finitely many energies reaches the
  bound, because the post-measurement states are pure. Raising the empty level by `E` costs no work
  and the bound is approached as `E → ∞`.

The work extraction `log 2 / β` of Szilard's engine needs the slow return to the initial
Hamiltonian in contact with the bath; see
`StatisticalMechanics/InformationThermodynamics/Examples/Szilard`.

## References
- T. Sagawa, M. Ueda, *Second law of thermodynamics with discrete quantum feedback control*,
  Phys. Rev. Lett. **100**, 080403 (2008)
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder
open Real InnerProductSpace Filter

namespace PhysicsMath.QuantumMechanics.InformationThermodynamics

open Foundations MixedStates MixedStates.DensityOperator Entropy StatisticalMechanics.Canonical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {ι : Type*} [Fintype ι]

/-! ### Hamiltonians and operators that are diagonal in a basis -/

/-- The operator with eigenvectors `b i` and real eigenvalues `a i`. -/
noncomputable def diagonalOp (b : OrthonormalBasis ι ℂ H) (a : ι → ℝ) : H →L[ℂ] H :=
  ∑ i, (a i : ℂ) • rankOne ℂ (b i) (b i)

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
/-- `b j` is an eigenvector with eigenvalue `a j`. -/
theorem diagonalOp_apply (b : OrthonormalBasis ι ℂ H) (a : ι → ℝ) (j : ι) :
    diagonalOp b a (b j) = (a j : ℂ) • b j := by
  classical
  simp [diagonalOp, _root_.sum_apply, rankOne_apply, b.inner_eq_ite, ite_smul]

omit [FiniteDimensional ℂ H] in
/-- It is self-adjoint. -/
theorem isSelfAdjoint_diagonalOp (b : OrthonormalBasis ι ℂ H) (a : ι → ℝ) :
    IsSelfAdjoint (diagonalOp b a) := by
  refine isSelfAdjoint_sum _ fun i _ => IsSelfAdjoint.smul ?_ ?_
  · exact Complex.conj_ofReal _
  · exact (isPositive_rankOne_self (𝕜 := ℂ) (b i)).isSelfAdjoint

/-- The Hamiltonian with energy eigenstates `b i` and energies `E i`. -/
noncomputable def diagonalObservable (b : OrthonormalBasis ι ℂ H) (E : ι → ℝ) : Observable H :=
  ⟨diagonalOp b E, isSelfAdjoint_diagonalOp b E⟩

/-- **The Gibbs state of a diagonal Hamiltonian** has the canonical probabilities. -/
theorem gibbsState_diagonalObservable [Nontrivial H] [Nonempty ι] (b : OrthonormalBasis ι ℂ H)
    (E : ι → ℝ) (β : ℝ) :
    gibbsState (diagonalObservable b E) β
      = diagonal b (canonical E β) (isDistribution_canonical E β) := by
  set Ham := diagonalObservable b E with hHam
  have hexp : ∀ i, NormedSpace.exp ((-β : ℂ) • (Ham : H →L[ℂ] H)) (b i)
      = (Real.exp (-β * E i) : ℂ) • b i := fun i => by
    have hsa : IsSelfAdjoint ((-β : ℝ) • (Ham : H →L[ℂ] H)) := (IsSelfAdjoint.all _).smul Ham.2
    have h : ((-β : ℝ) • (Ham : H →L[ℂ] H)) (b i) = ((-β * E i : ℝ) : ℂ) • b i := by
      rw [smul_apply, hHam, diagonalObservable, diagonalOp_apply, ← Complex.coe_smul, smul_smul,
        ← Complex.ofReal_mul]
    rw [← Complex.ofReal_neg, Complex.coe_smul, ← CFC.real_exp_eq_normedSpace_exp,
      cfc_apply_eigenvector hsa h]
  set Z : ℝ := partitionFunction (energies Ham) β with hZdef
  have hZ : 0 < Z := partitionFunction_pos _ _
  have hg : ∀ i, (gibbsState Ham β).op (b i) = ((Real.exp (-β * E i) / Z : ℝ) : ℂ) • b i :=
    fun i => by
      rw [gibbsState_op_eq_exp, smul_apply, hexp, smul_smul, ← hZdef, Complex.ofReal_div,
        div_eq_inv_mul]
  have hsum : Z = partitionFunction E β := by
    have h := (isDistribution_of_apply (gibbsState Ham β) b _ hg).sum_eq_one
    rw [← Finset.sum_div, div_eq_one_iff_eq hZ.ne'] at h
    rw [partitionFunction]
    exact h.symm
  refine DensityOperator.ext (op_eq_of_apply b fun i => ?_)
  rw [hg, diagonal_apply, canonical, hsum]

/-! ### The qubit -/

/-- The Hilbert space of a qubit. -/
abbrev Qubit : Type := EuclideanSpace ℂ (Fin 2)

/-- Its basis `|0⟩`, `|1⟩`. -/
noncomputable def qubitBasis : OrthonormalBasis (Fin 2) ℂ Qubit :=
  EuclideanSpace.basisFun (Fin 2) ℂ

/-- The Hamiltonian before the measurement: both levels have energy `0`. -/
noncomputable def zeroHamiltonian : Observable Qubit := diagonalObservable qubitBasis 0

private theorem refl_symm_apply (v : Qubit) : (LinearIsometryEquiv.refl ℂ Qubit).symm v = v :=
  (LinearIsometryEquiv.symm_apply_eq _).mpr rfl

private theorem canonical_zero (β : ℝ) (i : Fin 2) : canonical (0 : Fin 2 → ℝ) β i = 1 / 2 := by
  simp [canonical, partitionFunction]

/-- The initial state is maximally mixed. -/
theorem measuredState_zeroHamiltonian (β : ℝ) (i : Fin 2) :
    (measuredState zeroHamiltonian β (LinearIsometryEquiv.refl ℂ Qubit)).op (qubitBasis i)
      = ((1 / 2 : ℝ) : ℂ) • qubitBasis i := by
  rw [measuredState, unitaryTransform_apply, zeroHamiltonian, gibbsState_diagonalObservable]
  rw [refl_symm_apply]
  rw [diagonal_apply, canonical_zero]
  simp only [LinearIsometryEquiv.coe_refl, id_eq]

/-- A measurement of the qubit that is diagonal in its basis: `c k i` is the probability of the
outcome `k` in the state `i`. -/
noncomputable def noisyMeasurement (c : Fin 2 → Fin 2 → ℝ) (hc : ∀ k i, 0 ≤ c k i)
    (hsum : ∀ i, ∑ k, c k i = 1) : KrausMeasurement Qubit (Fin 2) where
  op k := diagonalOp qubitBasis fun i => √(c k i)
  sum_star_mul := by
    refine op_eq_of_apply qubitBasis fun i => ?_
    have h : ∀ k, (star (diagonalOp qubitBasis fun i => √(c k i))
        * diagonalOp qubitBasis fun i => √(c k i)) (qubitBasis i)
        = (c k i : ℂ) • qubitBasis i := fun k => by
      rw [(isSelfAdjoint_diagonalOp _ _).star_eq, mul_apply_eq_comp, diagonalOp_apply, map_smul,
        diagonalOp_apply, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt (hc k i)]
    rw [_root_.sum_apply]
    simp only [h, ← Finset.sum_smul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one,
      one_apply_eq_self, one_smul]

section Noisy

variable (c : Fin 2 → Fin 2 → ℝ) (hc : ∀ k i, 0 ≤ c k i) (hsum : ∀ i, ∑ k, c k i = 1)
  (hsym : ∀ k, ∑ i, c k i = 1) (β : ℝ)

private theorem conditional_apply (k i : Fin 2) :
    conditionalOp (noisyMeasurement c hc hsum)
        (measuredState zeroHamiltonian β (LinearIsometryEquiv.refl ℂ Qubit)) k (qubitBasis i)
      = ((c k i / 2 : ℝ) : ℂ) • qubitBasis i := by
  have h : ((√(c k i) : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) * ((√(c k i) : ℝ) : ℂ))
      = ((c k i / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    rw [mul_left_comm, Real.mul_self_sqrt (hc k i)]
    ring
  simp only [conditionalOp, noisyMeasurement, (isSelfAdjoint_diagonalOp _ _).star_eq,
    mul_apply_eq_comp, diagonalOp_apply, map_smul, measuredState_zeroHamiltonian, smul_smul]
  rw [h]

include hsym

/-- With symmetric errors both outcomes have the probability `1 / 2`. -/
theorem prob_noisyMeasurement (k : Fin 2) :
    prob (noisyMeasurement c hc hsum)
      (measuredState zeroHamiltonian β (LinearIsometryEquiv.refl ℂ Qubit)) k = 1 / 2 := by
  have h : ∀ i, ⟪qubitBasis i, conditionalOp (noisyMeasurement c hc hsum)
      (measuredState zeroHamiltonian β (LinearIsometryEquiv.refl ℂ Qubit)) k (qubitBasis i)⟫_ℂ
      = ((c k i / 2 : ℝ) : ℂ) := fun i => by
    rw [conditional_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, qubitBasis.norm_eq_one]
    simp
  rw [prob, tr_eq_sum_inner qubitBasis]
  simp only [h]
  rw [← Complex.ofReal_sum, Complex.ofReal_re, ← Finset.sum_div, hsym]

/-- The state after the outcome `k` has the probabilities `c k i`. -/
theorem postState_noisyMeasurement_apply (k i : Fin 2) :
    (postState (noisyMeasurement c hc hsum)
        (measuredState zeroHamiltonian β (LinearIsometryEquiv.refl ℂ Qubit)) k).op (qubitBasis i)
      = (c k i : ℂ) • qubitBasis i := by
  have h := congrArg (fun T : Qubit →L[ℂ] Qubit => T (qubitBasis i))
    (prob_smul_postState (noisyMeasurement c hc hsum)
      (measuredState zeroHamiltonian β (LinearIsometryEquiv.refl ℂ Qubit)) k)
  simp only [smul_apply] at h
  rw [prob_noisyMeasurement c hc hsum hsym, ← conditionalOp, conditional_apply] at h
  have h2 : ((1 / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by norm_num)
  have h3 : ((c k i / 2 : ℝ) : ℂ) • qubitBasis i
      = ((1 / 2 : ℝ) : ℂ) • ((c k i : ℂ) • qubitBasis i) := by
    rw [smul_smul, ← Complex.ofReal_mul]
    congr 2
    ring
  exact smul_right_injective Qubit h2 (h.trans h3)

/-- The **information gain** of the noisy measurement: `I = log 2 - H(c k)`, the entropy of the
errors being the same for both outcomes. -/
theorem informationGain_noisyMeasurement (hent : ∀ k, entropy (c k) = entropy (c 0)) :
    informationGain (noisyMeasurement c hc hsum)
        (measuredState zeroHamiltonian β (LinearIsometryEquiv.refl ℂ Qubit))
      = log 2 - entropy (c 0) := by
  have h1 : vonNeumannEntropy
      (measuredState zeroHamiltonian β (LinearIsometryEquiv.refl ℂ Qubit)) = log 2 := by
    rw [vonNeumannEntropy_of_apply _ qubitBasis _ (measuredState_zeroHamiltonian β), entropy,
      Fin.sum_univ_two, negMulLog, one_div, log_inv]
    ring
  have h2 : ∀ k, vonNeumannEntropy (postState (noisyMeasurement c hc hsum)
      (measuredState zeroHamiltonian β (LinearIsometryEquiv.refl ℂ Qubit)) k) = entropy (c 0) :=
    fun k => by
      rw [vonNeumannEntropy_of_apply _ qubitBasis _
        (postState_noisyMeasurement_apply c hc hsum hsym β k), hent]
  rw [informationGain, h1]
  simp only [prob_noisyMeasurement c hc hsum hsym, h2, Fin.sum_univ_two]
  ring

/-- **The bound is reached**: if the final Hamiltonian of each outcome has the post-measurement
state as its Gibbs state, the work is exactly `ΔF - I / β`. -/
theorem feedbackWork_noisyMeasurement (hβ : 0 < β) (hpos : ∀ k i, 0 < c k i) :
    feedbackWork zeroHamiltonian
        (fun k => diagonalObservable qubitBasis fun i => -log (c k i) / β) β
        (LinearIsometryEquiv.refl ℂ Qubit) (noisyMeasurement c hc hsum)
        (fun _ => LinearIsometryEquiv.refl ℂ Qubit)
      = meanFreeEnergyDiff zeroHamiltonian
          (fun k => diagonalObservable qubitBasis fun i => -log (c k i) / β) β
          (LinearIsometryEquiv.refl ℂ Qubit) (noisyMeasurement c hc hsum)
        - informationGain (noisyMeasurement c hc hsum)
          (measuredState zeroHamiltonian β (LinearIsometryEquiv.refl ℂ Qubit)) / β := by
  rw [feedbackWork_eq_iff _ _ _ _ _ _ hβ]
  intro k _
  have hcan : ∀ i, canonical (fun i => -log (c k i) / β) β i = c k i := fun i => by
    have h : ∀ j, exp (-β * (-log (c k j) / β)) = c k j := fun j => by
      rw [show -β * (-log (c k j) / β) = log (c k j) by field_simp, exp_log (hpos k j)]
    simp only [canonical, partitionFunction, h, hsym, div_one]
  rw [gibbsState_diagonalObservable]
  refine DensityOperator.ext (op_eq_of_apply qubitBasis fun i => ?_)
  rw [finalState, unitaryTransform_apply]
  rw [refl_symm_apply]
  rw [postState_noisyMeasurement_apply c hc hsum hsym, diagonal_apply, hcan]
  simp only [LinearIsometryEquiv.coe_refl, id_eq]

end Noisy

/-! ### The projective measurement -/

/-- The error-free measurement of the qubit in its basis. -/
noncomputable def projectiveQubit : KrausMeasurement Qubit (Fin 2) :=
  noisyMeasurement (fun k i => if k = i then 1 else 0)
    (fun k i => by split_ifs <;> norm_num) (fun i => by simp)

private theorem sum_ite_row (k : Fin 2) : ∑ i : Fin 2, (if k = i then (1 : ℝ) else 0) = 1 := by
  simp

private theorem entropy_ite_row (k : Fin 2) :
    entropy (fun i : Fin 2 => if k = i then (1 : ℝ) else 0) = 0 :=
  Finset.sum_eq_zero fun i _ => by by_cases h : k = i <;> simp [h]

/-- The projective measurement gains the information `log 2`. -/
theorem informationGain_projectiveQubit (β : ℝ) :
    informationGain projectiveQubit
      (measuredState zeroHamiltonian β (LinearIsometryEquiv.refl ℂ Qubit)) = log 2 := by
  rw [projectiveQubit, informationGain_noisyMeasurement _ _ _ sum_ite_row, entropy_ite_row,
    sub_zero]
  intro k
  rw [entropy_ite_row, entropy_ite_row]

/-- The Hamiltonian after the outcome `k`: the level that is now empty is raised to `E`. -/
noncomputable def raisedHamiltonian (E : ℝ) (k : Fin 2) : Observable Qubit :=
  diagonalObservable qubitBasis fun i => if k = i then 0 else E

/-- Raising the empty level costs no work. -/
theorem feedbackWork_projectiveQubit (β E : ℝ) :
    feedbackWork zeroHamiltonian (raisedHamiltonian E) β (LinearIsometryEquiv.refl ℂ Qubit)
      projectiveQubit (fun _ => LinearIsometryEquiv.refl ℂ Qubit) = 0 := by
  have h0 : (gibbsState zeroHamiltonian β).expectation (zeroHamiltonian : Qubit →L[ℂ] Qubit)
      = 0 := by
    have : (zeroHamiltonian : Qubit →L[ℂ] Qubit) = 0 := by
      simp [zeroHamiltonian, diagonalObservable, diagonalOp]
    simp [DensityOperator.expectation, this, tr]
  have hk : ∀ k, (finalState zeroHamiltonian β (LinearIsometryEquiv.refl ℂ Qubit)
      projectiveQubit (fun _ => LinearIsometryEquiv.refl ℂ Qubit) k).expectation
      (raisedHamiltonian E k : Qubit →L[ℂ] Qubit) = 0 := fun k => by
    have hz : ∀ i, ⟪qubitBasis i, ((finalState zeroHamiltonian β
        (LinearIsometryEquiv.refl ℂ Qubit) projectiveQubit
        (fun _ => LinearIsometryEquiv.refl ℂ Qubit) k).op
          * (raisedHamiltonian E k : Qubit →L[ℂ] Qubit)) (qubitBasis i)⟫_ℂ = 0 := fun i => by
      have hf : (finalState zeroHamiltonian β (LinearIsometryEquiv.refl ℂ Qubit)
          projectiveQubit (fun _ => LinearIsometryEquiv.refl ℂ Qubit) k).op (qubitBasis i)
          = ((if k = i then 1 else 0 : ℝ) : ℂ) • qubitBasis i := by
        rw [finalState, unitaryTransform_apply]
        rw [refl_symm_apply]
        exact postState_noisyMeasurement_apply _ _ _ sum_ite_row β k i
      rw [mul_apply_eq_comp, raisedHamiltonian, diagonalObservable, diagonalOp_apply, map_smul,
        hf, smul_smul, ← Complex.ofReal_mul]
      split_ifs <;> simp
    rw [DensityOperator.expectation, tr_eq_sum_inner qubitBasis]
    simp only [hz, Finset.sum_const_zero, Complex.zero_re]
  rw [feedbackWork, h0]
  simp only [hk, mul_zero, Finset.sum_const_zero, sub_self]

/-- The free energy difference of the raised Hamiltonian is `(log 2 - log (1 + e^{-βE})) / β`. -/
theorem meanFreeEnergyDiff_projectiveQubit {β : ℝ} (hβ : β ≠ 0) (E : ℝ) :
    meanFreeEnergyDiff zeroHamiltonian (raisedHamiltonian E) β (LinearIsometryEquiv.refl ℂ Qubit)
      projectiveQubit = (log 2 - log (1 + exp (-β * E))) / β := by
  have hF : ∀ (E' : Fin 2 → ℝ), freeEnergy (diagonalObservable qubitBasis E') β
      (gibbsState (diagonalObservable qubitBasis E') β)
      = -log (partitionFunction E' β) / β := fun E' => by
    rw [freeEnergy, gibbsState_diagonalObservable,
      vonNeumannEntropy_diagonal, entropy_canonical, ← gibbsState_diagonalObservable]
    have h : (gibbsState (diagonalObservable qubitBasis E') β).expectation
        (diagonalObservable qubitBasis E' : Qubit →L[ℂ] Qubit)
        = meanEnergy E' (canonical E' β) := by
      rw [gibbsState_diagonalObservable, DensityOperator.expectation, tr_mul_comm,
        tr_eq_sum_inner qubitBasis, Complex.re_sum, meanEnergy]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_apply_eq_comp, diagonal_apply, map_smul, diagonalObservable, diagonalOp_apply,
        smul_smul, inner_smul_right, inner_self_eq_norm_sq_to_K, qubitBasis.norm_eq_one]
      simp
    rw [h]
    field_simp
    ring
  have hp : ∀ k, prob projectiveQubit
      (measuredState zeroHamiltonian β (LinearIsometryEquiv.refl ℂ Qubit)) k = 1 / 2 := fun k =>
    prob_noisyMeasurement _ _ _ sum_ite_row β k
  have hZ : ∀ k : Fin 2, partitionFunction (fun i => if k = i then 0 else E) β
      = 1 + exp (-β * E) := fun k => by
    fin_cases k <;> simp [partitionFunction, Fin.sum_univ_two, add_comm]
  have hZ0 : partitionFunction (0 : Fin 2 → ℝ) β = 2 := by
    simp [partitionFunction]
  simp only [meanFreeEnergyDiff, raisedHamiltonian, zeroHamiltonian, hF, hZ, hZ0,
    Fin.sum_univ_two]
  rw [← zeroHamiltonian, hp, hp]
  ring

/-- **The bound is approached but not reached** with the projective measurement: the difference
between the work and `ΔF - I / β` is `log (1 + e^{-βE}) / β`, which is positive and tends to `0`. -/
theorem tendsto_feedbackWork_projectiveQubit {β : ℝ} (hβ : 0 < β) :
    (∀ E, 0 < feedbackWork zeroHamiltonian (raisedHamiltonian E) β
          (LinearIsometryEquiv.refl ℂ Qubit) projectiveQubit
          (fun _ => LinearIsometryEquiv.refl ℂ Qubit)
        - (meanFreeEnergyDiff zeroHamiltonian (raisedHamiltonian E) β
            (LinearIsometryEquiv.refl ℂ Qubit) projectiveQubit
          - informationGain projectiveQubit
            (measuredState zeroHamiltonian β (LinearIsometryEquiv.refl ℂ Qubit)) / β)) ∧
      Tendsto (fun E => feedbackWork zeroHamiltonian (raisedHamiltonian E) β
          (LinearIsometryEquiv.refl ℂ Qubit) projectiveQubit
          (fun _ => LinearIsometryEquiv.refl ℂ Qubit)
        - (meanFreeEnergyDiff zeroHamiltonian (raisedHamiltonian E) β
            (LinearIsometryEquiv.refl ℂ Qubit) projectiveQubit
          - informationGain projectiveQubit
            (measuredState zeroHamiltonian β (LinearIsometryEquiv.refl ℂ Qubit)) / β))
        atTop (nhds 0) := by
  have h : ∀ E, feedbackWork zeroHamiltonian (raisedHamiltonian E) β
          (LinearIsometryEquiv.refl ℂ Qubit) projectiveQubit
          (fun _ => LinearIsometryEquiv.refl ℂ Qubit)
        - (meanFreeEnergyDiff zeroHamiltonian (raisedHamiltonian E) β
            (LinearIsometryEquiv.refl ℂ Qubit) projectiveQubit
          - informationGain projectiveQubit
            (measuredState zeroHamiltonian β (LinearIsometryEquiv.refl ℂ Qubit)) / β)
      = log (1 + exp (-β * E)) / β := fun E => by
    rw [feedbackWork_projectiveQubit, meanFreeEnergyDiff_projectiveQubit hβ.ne',
      informationGain_projectiveQubit]
    ring
  simp only [h]
  refine ⟨fun E => div_pos (log_pos (lt_add_of_pos_right _ (exp_pos _))) hβ, ?_⟩
  have h1 : Tendsto (fun E => exp (-β * E)) atTop (nhds 0) := by
    refine tendsto_exp_atBot.comp ?_
    exact tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hβ)
  have h2 : Tendsto (fun E => log (1 + exp (-β * E)) / β) atTop (nhds (log (1 + 0) / β)) :=
    ((h1.const_add 1).log (by norm_num)).div_const β
  rwa [add_zero, log_one, zero_div] at h2

end PhysicsMath.QuantumMechanics.InformationThermodynamics
