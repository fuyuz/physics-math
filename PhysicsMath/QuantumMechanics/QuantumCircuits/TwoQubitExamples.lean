module

public import PhysicsMath.QuantumMechanics.QuantumCircuits.TwoQubitGates

/-!
# Examples of dual-unitary circuits of qubits

The gate of the kicked Ising chain at its self-dual point is dual-unitary, and the dual-unitary
gates with one-qubit unitaries show different kinds of correlations on the edge of the light cone:
a quantity that is carried along unchanged, exponential decay, and correlations that vanish exactly
after finitely many steps. The gates are inputs that describe the system; no new physical
assumption is used.

## Main definitions
- `selfDualKick`, `kickedIsingGate`: the kicked Ising chain at its self-dual point

## Main results
- `isDualUnitary_kickedIsing`: **the self-dual kicked Ising chain is dual-unitary**
- `lightConeMap_localGate`: `M` with one-site unitaries
- `conserved_example`, `decay_example`, `nilpotent_example`: **a conserved quantity that moves,
  exponential decay, and correlations that vanish exactly from the second step on**

## Not covered
A classification of the gates by the spectrum of `M`. That two periods of the kicked chain
(couplings on all bonds, then kicks on all sites) are two layers of a brickwork circuit with this
gate: the couplings commute with each other, so they can be regrouped.

## References
- B. Bertini, P. Kos, T. Prosen, *Exact correlation functions for dual-unitary lattice models in
  1+1 dimensions*, Phys. Rev. Lett. **123**, 210601 (2019)
- B. Bertini, P. Kos, T. Prosen, *Entanglement spreading in a minimal model of maximal many-body
  quantum chaos*, Phys. Rev. X **9**, 021033 (2019)
-/

@[expose] public section

open Matrix Finset Real
open scoped Kronecker

namespace PhysicsMath.QuantumMechanics.QuantumCircuits

open Mathematics NormedSpace

private theorem two_mul_pi_div_four : 2 * (π / 4) = π / 2 := by ring

/-- `exp (i π/4 P)` for an involution `P`, in the form used for the kicked Ising chain. -/
private theorem rot_pi_div_four (k : Fin 3) :
    rot k (π / 4) = ((√2 / 2 : ℝ) : ℂ) • (1 + Complex.I • pauliPair k) := by
  rw [rot, Real.cos_pi_div_four, Real.sin_pi_div_four]
  module

/-- The kick `exp (i π/4 σ_x)` of one qubit. -/
noncomputable def selfDualKick : Matrix (Fin 2) (Fin 2) ℂ :=
  ((√2 / 2 : ℝ) : ℂ) • (1 + Complex.I • pauliSigma 0)

private theorem selfDualKick_mul_star :
    selfDualKick * star selfDualKick = 1 ∧ star selfDualKick * selfDualKick = 1 := by
  have hs : star selfDualKick = ((√2 / 2 : ℝ) : ℂ) • (1 - Complex.I • pauliSigma 0) := by
    rw [selfDualKick, star_smul, star_add, star_smul, star_one,
      star_eq_conjTranspose (pauliSigma 0), conjTranspose_pauliSigma]
    simp only [Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    module
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    rfl
  rw [hs, selfDualKick]
  constructor <;>
  · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add, sub_mul, mul_sub,
      Matrix.one_mul, Matrix.mul_one, pauliSigma_mul_self]
    match_scalars <;> ring_nf
    simp only [h2, Complex.I_sq]
    ring

/-- The kick turns `σ_z` into `σ_y`. -/
private theorem selfDualKick_conj :
    selfDualKick * pauliSigma 2 * star selfDualKick = pauliSigma 1 := by
  have h : selfDualKick * pauliSigma 2 = pauliSigma 1 * selfDualKick := by
    rw [selfDualKick, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, pauliSigma_zero_mul_two,
      pauliSigma_one_mul_zero, smul_neg, smul_neg, smul_smul, smul_smul, Complex.I_mul_I]
    module
  rw [h, Matrix.mul_assoc, selfDualKick_mul_star.1, Matrix.mul_one]

/-- The gate of the **kicked Ising chain at its self-dual point**: the Ising coupling
`exp (i π/4 σ_z ⊗ σ_z)`, the kicks `exp (i π/4 σ_x)`, and the coupling again. -/
noncomputable def kickedIsingGate : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  exp (Complex.I • ((π / 4 : ℝ) : ℂ) • pauliPair 2) * (selfDualKick ⊗ₖ selfDualKick)
    * exp (Complex.I • ((π / 4 : ℝ) : ℂ) • pauliPair 2)

/-- The gate of the kicked Ising chain is a gate `U(0, π/4, π/4)` after two kicks. -/
theorem kickedIsingGate_eq :
    kickedIsingGate = localGate 1 1 selfDualKick selfDualKick
      (qubitGate ![0, π / 4, π / 4]) := by
  have hZ : exp (Complex.I • ((π / 4 : ℝ) : ℂ) • pauliPair 2) = rot 2 (π / 4) :=
    exp_involution _ (pauliPair_mul_self 2) _
  have hK : selfDualKick ⊗ₖ selfDualKick ∈ unitaryGroup (Fin 2 × Fin 2) ℂ :=
    kronecker_mem_unitary (mem_unitaryGroup_iff.2 selfDualKick_mul_star.1)
      (mem_unitaryGroup_iff.2 selfDualKick_mul_star.1)
  have hP : (selfDualKick ⊗ₖ selfDualKick) * pauliPair 2
      = pauliPair 1 * (selfDualKick ⊗ₖ selfDualKick) := by
    have h : selfDualKick * pauliSigma 2 = pauliSigma 1 * selfDualKick := by
      conv_rhs => rw [← selfDualKick_conj]
      rw [Matrix.mul_assoc, selfDualKick_mul_star.2, Matrix.mul_one]
    rw [pauliPair, pauliPair, ← mul_kronecker_mul, ← mul_kronecker_mul, h]
  have hmove : (selfDualKick ⊗ₖ selfDualKick) * rot 2 (π / 4)
      = rot 1 (π / 4) * (selfDualKick ⊗ₖ selfDualKick) := by
    rw [rot, rot, mul_add, add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, hP]
  have hq : qubitGate ![0, π / 4, π / 4] = rot 2 (π / 4) * rot 1 (π / 4) := by
    rw [qubitGate_eq_rot _ 0]
    change rot 0 0 * rot 1 (π / 4) * rot 2 (π / 4) = _
    rw [rot_zero, Matrix.one_mul, (commute_rot 1 2 _ _).eq]
  rw [kickedIsingGate, hZ, localGate, one_kronecker_one, Matrix.one_mul, hq,
    Matrix.mul_assoc, hmove]
  simp only [Matrix.mul_assoc]

/-- **The self-dual kicked Ising chain is dual-unitary.** -/
theorem isDualUnitary_kickedIsing : IsDualUnitary kickedIsingGate := by
  have hk : selfDualKick ∈ unitaryGroup (Fin 2) ℂ :=
    mem_unitaryGroup_iff.2 selfDualKick_mul_star.1
  rw [kickedIsingGate_eq]
  refine isDualUnitary_localGate (one_mem _) (one_mem _) hk hk
    ((isDualUnitary_qubitGate_iff _).2 fun k => ?_)
  have h : Real.cos (2 * (π / 4)) = 0 := by rw [two_mul_pi_div_four, Real.cos_pi_div_two]
  fin_cases k
  · exact mul_eq_zero_of_left h _
  · exact mul_eq_zero_of_left h _
  · exact mul_eq_zero_of_right _ h

/-! ### The three types of correlations -/

/-- `M` with one-site unitaries: `M'(a) = w₂† M(v₁† a v₁) w₂`. -/
theorem lightConeMap_localGate {α : Type*} [Fintype α] [DecidableEq α]
    {v₁ v₂ w₁ w₂ : Matrix α α ℂ} (hv₂ : v₂ ∈ unitaryGroup α ℂ) (hw₁ : w₁ ∈ unitaryGroup α ℂ)
    (U : Matrix (α × α) (α × α) ℂ) (a : Matrix α α ℂ) :
    lightConeMap (localGate v₁ v₂ w₁ w₂ U) a
      = star w₂ * lightConeMap U (star v₁ * a * v₁) * w₂ := by
  rw [lightConeMap_apply, lightConeMap_apply, star_localGate_conj U hv₂,
    traceFst_conj_kronecker hw₁, Matrix.mul_smul, Matrix.smul_mul]

/-- The gate `U(π/4, π/4, J)`. -/
private noncomputable def partialSwap (J : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  qubitGate ![π / 4, π / 4, J]

private theorem isDualUnitary_partialSwap (J : ℝ) : IsDualUnitary (partialSwap J) := by
  refine (isDualUnitary_qubitGate_iff _).2 fun k => ?_
  have h : Real.cos (2 * (π / 4)) = 0 := by rw [two_mul_pi_div_four, Real.cos_pi_div_two]
  fin_cases k
  · exact mul_eq_zero_of_left h _
  · exact mul_eq_zero_of_right _ h
  · exact mul_eq_zero_of_left h _

private theorem lightConeMap_partialSwap (J : ℝ) :
    lightConeMap (partialSwap J) (pauliSigma 0) = (Real.sin (2 * J) : ℂ) • pauliSigma 0
      ∧ lightConeMap (partialSwap J) (pauliSigma 1) = (Real.sin (2 * J) : ℂ) • pauliSigma 1
      ∧ lightConeMap (partialSwap J) (pauliSigma 2) = pauliSigma 2 := by
  have h : Real.sin (2 * (π / 4)) = 1 := by rw [two_mul_pi_div_four, Real.sin_pi_div_two]
  refine ⟨?_, ?_, ?_⟩ <;> rw [partialSwap, lightConeMap_qubitGate]
  · change ((Real.sin (2 * (π / 4)) : ℂ) * Real.sin (2 * J)) • pauliSigma 0 = _
    rw [h, Complex.ofReal_one, one_mul]
  · change ((Real.sin (2 * J) : ℂ) * Real.sin (2 * (π / 4))) • pauliSigma 1 = _
    rw [h, Complex.ofReal_one, mul_one]
  · change ((Real.sin (2 * (π / 4)) : ℂ) * Real.sin (2 * (π / 4))) • pauliSigma 2 = _
    rw [h, Complex.ofReal_one, one_mul, one_smul]

/-- A one-qubit unitary that permutes the three Pauli matrices cyclically. -/
private noncomputable def cycleQubit : Matrix (Fin 2) (Fin 2) ℂ :=
  (2⁻¹ : ℂ) • !![1 + Complex.I, 1 + Complex.I; -1 + Complex.I, 1 - Complex.I]

private theorem cycleQubit_mem : cycleQubit ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cycleQubit, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

private theorem cycleQubit_conj (k : Fin 3) :
    star cycleQubit * pauliSigma k * cycleQubit = pauliSigma (k + 1) := by
  fin_cases k
  · change star cycleQubit * pauliSigma 0 * cycleQubit = pauliSigma 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cycleQubit, pauliSigma, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;>
      norm_num
  · change star cycleQubit * pauliSigma 1 * cycleQubit = pauliSigma 2
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cycleQubit, pauliSigma, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;>
      norm_num
  · change star cycleQubit * pauliSigma 2 * cycleQubit = pauliSigma 0
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cycleQubit, pauliSigma, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;>
      norm_num

/-- **A conserved quantity that moves**: a dual-unitary gate for which `σ_z` is carried along the
light cone unchanged, while `σ_x` and `σ_y` die at once. -/
theorem conserved_example : ∃ U, IsDualUnitary U
    ∧ lightConeMap U (pauliSigma 2) = pauliSigma 2
    ∧ lightConeMap U (pauliSigma 0) = 0 ∧ lightConeMap U (pauliSigma 1) = 0 := by
  obtain ⟨h0, h1, h2⟩ := lightConeMap_partialSwap 0
  rw [mul_zero, Real.sin_zero, Complex.ofReal_zero, zero_smul] at h0 h1
  exact ⟨_, isDualUnitary_partialSwap 0, h2, h0, h1⟩

/-- **Correlations that vanish exactly from the second step on**: a dual-unitary gate with
`M ≠ 0` and `M² = 0` on the traceless operators. -/
theorem nilpotent_example : ∃ U, IsDualUnitary U
    ∧ (∃ a : Matrix (Fin 2) (Fin 2) ℂ, a.trace = 0 ∧ lightConeMap U a ≠ 0)
    ∧ ∀ (a : Matrix (Fin 2) (Fin 2) ℂ), a.trace = 0 → ∀ t, 2 ≤ t → (lightConeMap U ^ t) a = 0 := by
  obtain ⟨h0, h1, h2⟩ := lightConeMap_partialSwap 0
  rw [mul_zero, Real.sin_zero, Complex.ofReal_zero, zero_smul] at h0 h1
  set U := localGate cycleQubit 1 1 1 (partialSwap 0) with hU
  have hM : ∀ a, lightConeMap U a
      = lightConeMap (partialSwap 0) (star cycleQubit * a * cycleQubit) := fun a => by
    rw [hU, lightConeMap_localGate (one_mem _) (one_mem _), star_one, Matrix.one_mul,
      Matrix.mul_one]
  have hx : lightConeMap U (pauliSigma 0) = 0 := by rw [hM, cycleQubit_conj]; exact h1
  have hy : lightConeMap U (pauliSigma 1) = pauliSigma 2 := by rw [hM, cycleQubit_conj]; exact h2
  have hz : lightConeMap U (pauliSigma 2) = 0 := by rw [hM, cycleQubit_conj]; exact h0
  refine ⟨U, isDualUnitary_localGate cycleQubit_mem (one_mem _) (one_mem _) (one_mem _)
    (isDualUnitary_partialSwap 0), ⟨pauliSigma 1, trace_pauliSigma 1, ?_⟩, fun a ha t ht => ?_⟩
  · rw [hy]
    intro h
    have := pauliSigma_mul_self 2
    rw [h, Matrix.zero_mul] at this
    exact zero_ne_one this
  · have h2' : (lightConeMap U ^ 2) a = 0 := by
      conv_lhs => rw [eq_sum_pauliSigma a]
      rw [ha, zero_div, zero_smul, zero_add]
      simp only [Fin.sum_univ_three, map_add, map_smul, pow_two, mul_apply_eq_comp, hx, hy, hz,
        map_zero, smul_zero, add_zero]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [pow_add, mul_apply_eq_comp, h2', map_zero]

/-- **Exponential decay**: a dual-unitary gate for which `M³` is the factor `s²` on the traceless
operators, `s = sin 2J`; for `0 < |s| < 1` all correlations decay, but none vanishes. -/
theorem decay_example (J : ℝ) : ∃ U, IsDualUnitary U
    ∧ ∀ a : Matrix (Fin 2) (Fin 2) ℂ, a.trace = 0 →
      (lightConeMap U ^ 3) a = (Real.sin (2 * J) : ℂ) ^ 2 • a := by
  obtain ⟨h0, h1, h2⟩ := lightConeMap_partialSwap J
  set s : ℂ := (Real.sin (2 * J) : ℂ) with hs
  set U := localGate cycleQubit 1 1 1 (partialSwap J) with hU
  have hM : ∀ a, lightConeMap U a
      = lightConeMap (partialSwap J) (star cycleQubit * a * cycleQubit) := fun a => by
    rw [hU, lightConeMap_localGate (one_mem _) (one_mem _), star_one, Matrix.one_mul,
      Matrix.mul_one]
  have hx : lightConeMap U (pauliSigma 0) = s • pauliSigma 1 := by
    rw [hM, cycleQubit_conj]; exact h1
  have hy : lightConeMap U (pauliSigma 1) = pauliSigma 2 := by rw [hM, cycleQubit_conj]; exact h2
  have hz : lightConeMap U (pauliSigma 2) = s • pauliSigma 0 := by
    rw [hM, cycleQubit_conj]; exact h0
  refine ⟨U, isDualUnitary_localGate cycleQubit_mem (one_mem _) (one_mem _) (one_mem _)
    (isDualUnitary_partialSwap J), fun a ha => ?_⟩
  have h3 : ∀ k, (lightConeMap U ^ 3) (pauliSigma k) = s ^ 2 • pauliSigma k := by
    intro k
    simp only [pow_succ, pow_zero, one_mul, mul_apply_eq_comp]
    fin_cases k
    · change lightConeMap U (lightConeMap U (lightConeMap U (pauliSigma 0))) = _ • pauliSigma 0
      simp only [hx, hy, hz, map_smul, smul_smul, ← sq]
    · change lightConeMap U (lightConeMap U (lightConeMap U (pauliSigma 1))) = _ • pauliSigma 1
      simp only [hx, hy, hz, map_smul, smul_smul, ← sq]
    · change lightConeMap U (lightConeMap U (lightConeMap U (pauliSigma 2))) = _ • pauliSigma 2
      simp only [hx, hy, hz, map_smul, smul_smul, ← sq]
  conv_lhs => rw [eq_sum_pauliSigma a]
  conv_rhs => rw [eq_sum_pauliSigma a]
  simp only [ha, zero_div, zero_smul, zero_add, map_sum, map_smul, h3, smul_sum,
    smul_comm (s ^ 2)]

end PhysicsMath.QuantumMechanics.QuantumCircuits
