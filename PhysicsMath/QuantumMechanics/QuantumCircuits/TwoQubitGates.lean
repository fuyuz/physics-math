module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PhysicsMath.Mathematics.PauliMatrices
public import PhysicsMath.QuantumMechanics.QuantumCircuits.LightConeChannel

/-!
# Dual-unitary gates of two qubits

The gate `U(J) = exp (i (J₁ σ_x ⊗ σ_x + J₂ σ_y ⊗ σ_y + J₃ σ_z ⊗ σ_z))`. A one-site operator
`σ_k ⊗ 1` keeps on its own site the amplitude `cos 2J_{k+1} cos 2J_{k+2}` and hands to the other
site the amplitude `sin 2J_{k+1} sin 2J_{k+2}`:

`tr₂ (U† (σ_k ⊗ 1) U) = 2 cos 2J_{k+1} cos 2J_{k+2} σ_k`,  `M(σ_k) = sin 2J_{k+1} sin 2J_{k+2} σ_k`.

So `U` is dual-unitary exactly if at least two of the three `cos 2J_k` vanish; one-site unitaries
before and after the gate do not change this. The couplings are inputs that describe the system;
no new physical assumption is used.

## Main definitions
- `qubitGate J`: the gate `U(J)`

## Main results
- `traceSnd_qubitGate_conj`, `lightConeMap_qubitGate`: the two partial traces
- `isDualUnitary_qubitGate_iff`: **the dual-unitary gates of this family**
- `not_isDualUnitary_qubitGate`: the gate with all couplings `π/8` is not dual-unitary

Examples of the three types of correlations and the kicked Ising chain are in `TwoQubitExamples`.

## Not covered
That every dual-unitary gate of two qubits has this form (Bertini, Kos, Prosen 2019).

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

private theorem add_one_ne (k : Fin 3) : k + 1 ≠ k := by revert k; decide

private theorem add_two_ne (k : Fin 3) : k + 2 ≠ k := by revert k; decide

/-- `σ_k ⊗ σ_k`. -/
def pauliPair (k : Fin 3) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  pauliSigma k ⊗ₖ pauliSigma k

/-- The gate `exp (i ∑ J_k σ_k ⊗ σ_k)` of two qubits. -/
noncomputable def qubitGate (J : Fin 3 → ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  exp (Complex.I • ∑ k, (J k : ℂ) • pauliPair k)

/-- `cos θ + i sin θ σ_k ⊗ σ_k`. -/
noncomputable def rot (k : Fin 3) (θ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • pauliPair k

/-- `(σ_k ⊗ σ_k)² = 1`. -/
theorem pauliPair_mul_self (k : Fin 3) : pauliPair k * pauliPair k = 1 := by
  rw [pauliPair, ← mul_kronecker_mul, pauliSigma_mul_self, one_kronecker_one]

private theorem conjTranspose_pauliPair (k : Fin 3) : (pauliPair k)ᴴ = pauliPair k := by
  rw [pauliPair, conjTranspose_kronecker, conjTranspose_pauliSigma]

private theorem pauliSigma_mul_of_ne {i j : Fin 3} (h : i ≠ j) :
    pauliSigma i * pauliSigma j = -(pauliSigma j * pauliSigma i) := by
  have := pauliSigma_anticomm i j
  rw [ite_eq_right h] at this
  exact eq_neg_of_add_eq_zero_left this

private theorem commute_pauliPair (i j : Fin 3) : Commute (pauliPair i) (pauliPair j) := by
  rcases eq_or_ne i j with rfl | h
  · exact Commute.refl _
  · rw [commute_iff_eq, pauliPair, pauliPair, ← mul_kronecker_mul, ← mul_kronecker_mul,
      pauliSigma_mul_of_ne h]
    ext a b
    simp only [kroneckerMap_apply, Matrix.neg_apply, neg_mul_neg]

open scoped Matrix.Norms.L2Operator in
/-- The exponential of an involution. -/
theorem exp_involution (P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hP : P * P = 1)
    (θ : ℝ) : exp (Complex.I • (θ : ℂ) • P)
      = (Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • P := by
  set E : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (2⁻¹ : ℂ) • (1 + P) with hE
  set F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (2⁻¹ : ℂ) • (1 - P) with hF
  have hEE : E * E = E := by
    rw [hE, Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add, mul_add, hP,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
    module
  have hFF : F * F = F := by
    rw [hF, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sub_mul, mul_sub, mul_sub, hP,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
    module
  have hEF : E * F = 0 := by
    rw [hE, hF, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_sub, mul_sub, hP,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
    module
  have hFE : F * E = 0 := by
    rw [hE, hF, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_add, mul_add, hP,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
    module
  let φ : ℂ × ℂ →+* Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    { toFun := fun p => p.1 • E + p.2 • F
      map_one' := by
        simp only [Prod.fst_one, Prod.snd_one, one_smul, hE, hF]
        module
      map_mul' := fun p q => by
        simp only [Prod.fst_mul, Prod.snd_mul, add_mul, mul_add, Matrix.smul_mul,
          Matrix.mul_smul, hEE, hFF, hEF, hFE, smul_zero, add_zero, zero_add, smul_smul,
          mul_comm]
      map_zero' := by simp
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, add_smul]
        abel }
  have hφ : Continuous φ := by
    change Continuous fun p : ℂ × ℂ => p.1 • E + p.2 • F
    fun_prop
  have h := map_exp φ hφ (Complex.I * θ, -(Complex.I * θ))
  have h1 : φ (Complex.I * θ, -(Complex.I * θ)) = Complex.I • (θ : ℂ) • P := by
    change (Complex.I * θ) • E + (-(Complex.I * θ)) • F = _
    rw [hE, hF]
    module
  have h2 : exp ((Complex.I * θ, -(Complex.I * θ)) : ℂ × ℂ)
      = (Complex.exp (Complex.I * θ), Complex.exp (-(Complex.I * θ))) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_exp, Complex.exp_eq_exp_ℂ]
    · rw [Prod.snd_exp, Complex.exp_eq_exp_ℂ]
  rw [h1, h2] at h
  rw [← h]
  change Complex.exp (Complex.I * θ) • E + Complex.exp (-(Complex.I * θ)) • F = _
  have e1 : Complex.exp (Complex.I * θ) = Real.cos θ + Real.sin θ * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have e2 : Complex.exp (-(Complex.I * θ)) = Real.cos θ - Real.sin θ * Complex.I := by
    rw [mul_comm, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_cos, Complex.ofReal_sin, neg_mul, ← sub_eq_add_neg]
  rw [e1, e2, hE, hF]
  module

/-- The rotations about the three pairs commute. -/
theorem commute_rot (i j : Fin 3) (a b : ℝ) : Commute (rot i a) (rot j b) := by
  have h := ((commute_pauliPair i j).smul_left (Complex.I * Real.sin a)).smul_right
    (Complex.I * Real.sin b)
  exact ((Commute.one_left _).smul_left _).add_left
    (((Commute.one_right _).smul_right _).add_right h)

/-- The gate is the product of three commuting rotations. -/
theorem qubitGate_eq_rot (J : Fin 3 → ℝ) (k : Fin 3) :
    qubitGate J = rot k (J k) * rot (k + 1) (J (k + 1)) * rot (k + 2) (J (k + 2)) := by
  have h : ∀ i, exp (Complex.I • (J i : ℂ) • pauliPair i) = rot i (J i) := fun i =>
    exp_involution _ (pauliPair_mul_self i) _
  have hc : ∀ i j : Fin 3, Commute (Complex.I • (J i : ℂ) • pauliPair i)
      (Complex.I • (J j : ℂ) • pauliPair j) := fun i j =>
    ((((commute_pauliPair i j).smul_left _).smul_left _).smul_right _).smul_right _
  have hs : ∑ i, (J i : ℂ) • pauliPair i = (J k : ℂ) • pauliPair k
      + (J (k + 1) : ℂ) • pauliPair (k + 1) + (J (k + 2) : ℂ) • pauliPair (k + 2) := by
    rw [Fin.sum_univ_three]
    fin_cases k
    · rfl
    · change _ = (J 1 : ℂ) • pauliPair 1 + (J 2 : ℂ) • pauliPair 2 + (J 0 : ℂ) • pauliPair 0
      abel
    · change _ = (J 2 : ℂ) • pauliPair 2 + (J 0 : ℂ) • pauliPair 0 + (J 1 : ℂ) • pauliPair 1
      abel
  rw [qubitGate, hs, smul_add, smul_add,
    Matrix.exp_add_of_commute _ _ ((hc _ _).add_left (hc _ _)),
    Matrix.exp_add_of_commute _ _ (hc _ _), h, h, h]

private theorem star_rot (k : Fin 3) (θ : ℝ) : star (rot k θ) = rot k (-θ) := by
  rw [rot, rot, star_add, star_smul, star_smul, star_one, star_eq_conjTranspose (pauliPair k),
    conjTranspose_pauliPair, star_mul']
  simp only [Complex.star_def, Complex.conj_ofReal, Complex.conj_I, Real.cos_neg, Real.sin_neg]
  push_cast
  module

private theorem rot_mul_rot (k : Fin 3) (a b : ℝ) : rot k a * rot k b = rot k (a + b) := by
  simp only [rot, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, pauliPair_mul_self, Real.cos_add, Real.sin_add]
  push_cast
  match_scalars
  · linear_combination (Complex.sin a * Complex.sin b) * Complex.I_sq
  · ring

/-- The rotation by zero. -/
theorem rot_zero (k : Fin 3) : rot k 0 = 1 := by simp [rot]

/-- The gate of two qubits is unitary. -/
theorem qubitGate_mem_unitaryGroup (J : Fin 3 → ℝ) :
    qubitGate J ∈ unitaryGroup (Fin 2 × Fin 2) ℂ := by
  have h : ∀ k θ, rot k θ ∈ unitaryGroup (Fin 2 × Fin 2) ℂ := fun k θ => by
    rw [mem_unitaryGroup_iff', star_rot, rot_mul_rot, neg_add_cancel, rot_zero]
  rw [qubitGate_eq_rot J 0]
  exact mul_mem (mul_mem (h _ _) (h _ _)) (h _ _)

/-- `U† (σ_k ⊗ 1) U`: the rotation about `σ_k ⊗ σ_k` drops out, the other two act twice. -/
private theorem star_qubitGate_conj (J : Fin 3 → ℝ) (k : Fin 3) :
    star (qubitGate J) * (pauliSigma k ⊗ₖ 1) * qubitGate J
      = (pauliSigma k ⊗ₖ 1) * rot (k + 1) (2 * J (k + 1)) * rot (k + 2) (2 * J (k + 2)) := by
  set A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pauliSigma k ⊗ₖ 1 with hA
  have hk : ∀ θ, rot k (-θ) * A * rot k θ = A := by
    intro θ
    have hc : Commute A (pauliPair k) := by
      rw [commute_iff_eq, hA, pauliPair, ← mul_kronecker_mul, ← mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one]
    have hc' : Commute A (rot k (-θ)) :=
      ((Commute.one_right _).smul_right _).add_right (hc.smul_right _)
    rw [← hc'.eq, Matrix.mul_assoc, rot_mul_rot, neg_add_cancel, rot_zero, Matrix.mul_one]
  have ha : ∀ i, i ≠ k → ∀ θ, rot i (-θ) * A = A * rot i θ := by
    intro i hi θ
    have hc : pauliPair i * A = -(A * pauliPair i) := by
      rw [hA, pauliPair, ← mul_kronecker_mul, ← mul_kronecker_mul, pauliSigma_mul_of_ne hi,
        Matrix.mul_one, Matrix.one_mul]
      ext a b
      simp only [kroneckerMap_apply, Matrix.neg_apply, neg_mul]
    rw [rot, rot, Real.cos_neg, Real.sin_neg, add_mul, mul_add, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hc]
    push_cast
    module
  have h1 := add_one_ne k
  have h2 := add_two_ne k
  rw [qubitGate_eq_rot J k, star_mul, star_mul, star_rot, star_rot, star_rot]
  set i := k + 1
  set j := k + 2
  calc rot j (-J j) * (rot i (-J i) * rot k (-J k)) * A * (rot k (J k) * rot i (J i)
        * rot j (J j))
      = rot j (-J j) * (rot i (-J i) * (rot k (-J k) * A * rot k (J k)) * rot i (J i))
        * rot j (J j) := by simp only [Matrix.mul_assoc]
    _ = rot j (-J j) * A * (rot i (J i) * rot i (J i)) * rot j (J j) := by
        rw [hk, ha i h1]
        simp only [Matrix.mul_assoc]
    _ = A * (rot j (J j) * rot i (2 * J i)) * rot j (J j) := by
        rw [ha j h2, rot_mul_rot, ← two_mul]
        simp only [Matrix.mul_assoc]
    _ = A * rot i (2 * J i) * rot j (2 * J j) := by
        rw [(commute_rot j i _ _).eq, two_mul (J j), ← rot_mul_rot j]
        simp only [Matrix.mul_assoc]

/-- The Pauli matrices are traceless. -/
theorem trace_pauliSigma (k : Fin 3) : (pauliSigma k).trace = 0 := by
  fin_cases k <;> simp [pauliSigma, Matrix.trace, Fin.sum_univ_two]

private theorem pauliSigma_mul_succ (k : Fin 3) :
    pauliSigma (k + 1) * pauliSigma (k + 2) = Complex.I • pauliSigma k := by
  fin_cases k
  · exact pauliSigma_one_mul_two
  · exact pauliSigma_two_mul_zero
  · exact pauliSigma_zero_mul_one

/-- `U† (σ_k ⊗ 1) U` as a sum of four products. -/
private theorem star_qubitGate_conj_expand (J : Fin 3 → ℝ) (k : Fin 3) :
    star (qubitGate J) * (pauliSigma k ⊗ₖ 1) * qubitGate J
      = ((Real.cos (2 * J (k + 1)) : ℂ) * Real.cos (2 * J (k + 2))) • (pauliSigma k ⊗ₖ 1)
        + ((Complex.I * Real.sin (2 * J (k + 1))) * Real.cos (2 * J (k + 2)))
          • ((pauliSigma k * pauliSigma (k + 1)) ⊗ₖ pauliSigma (k + 1))
        + ((Real.cos (2 * J (k + 1)) : ℂ) * (Complex.I * Real.sin (2 * J (k + 2))))
          • ((pauliSigma k * pauliSigma (k + 2)) ⊗ₖ pauliSigma (k + 2))
        + ((Real.sin (2 * J (k + 1)) : ℂ) * Real.sin (2 * J (k + 2)))
          • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliSigma k) := by
  have hP : ∀ i, (pauliSigma k ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * pauliPair i
      = (pauliSigma k * pauliSigma i) ⊗ₖ pauliSigma i := fun i => by
    rw [pauliPair, ← mul_kronecker_mul, Matrix.one_mul]
  have hPP : ((pauliSigma k * pauliSigma (k + 1)) ⊗ₖ pauliSigma (k + 1)) * pauliPair (k + 2)
      = -((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliSigma k) := by
    rw [pauliPair, ← mul_kronecker_mul, Matrix.mul_assoc, pauliSigma_mul_succ, Matrix.mul_smul,
      pauliSigma_mul_self, smul_kronecker, kronecker_smul, smul_smul, Complex.I_mul_I,
      neg_one_smul]
  rw [star_qubitGate_conj]
  simp only [rot, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hP, hPP]
  push_cast
  match_scalars
  · ring
  · ring
  · ring
  · linear_combination -(Complex.sin (2 * (J (k + 1) : ℂ))
      * Complex.sin (2 * (J (k + 2) : ℂ))) * Complex.I_sq

/-- **What stays**: `tr₂ (U† (σ_k ⊗ 1) U) = 2 cos 2J_{k+1} cos 2J_{k+2} σ_k`. -/
theorem traceSnd_qubitGate_conj (J : Fin 3 → ℝ) (k : Fin 3) :
    traceSnd (star (qubitGate J) * (pauliSigma k ⊗ₖ 1) * qubitGate J)
      = (2 * Real.cos (2 * J (k + 1)) * Real.cos (2 * J (k + 2)) : ℂ) • pauliSigma k := by
  rw [star_qubitGate_conj_expand]
  simp only [traceSnd_add, traceSnd_smul, traceSnd_kronecker, trace_one, trace_pauliSigma,
    zero_smul, smul_zero, add_zero, Fintype.card_fin, smul_smul]
  congr 1
  push_cast
  ring

/-- **What moves on**: `M(σ_k) = sin 2J_{k+1} sin 2J_{k+2} σ_k`. -/
theorem lightConeMap_qubitGate (J : Fin 3 → ℝ) (k : Fin 3) :
    lightConeMap (qubitGate J) (pauliSigma k)
      = (Real.sin (2 * J (k + 1)) * Real.sin (2 * J (k + 2)) : ℂ) • pauliSigma k := by
  have h : ∀ i, (pauliSigma k * pauliSigma i).trace = 0 ∨ i = k := fun i => by
    rcases eq_or_ne i k with h | h
    · exact Or.inr h
    · left
      have h1 := congrArg Matrix.trace (pauliSigma_mul_of_ne h.symm)
      rw [trace_neg, trace_mul_comm (pauliSigma i)] at h1
      exact CharZero.eq_neg_self_iff.1 h1
  have h1 : (pauliSigma k * pauliSigma (k + 1)).trace = 0 :=
    (h _).resolve_right (add_one_ne k)
  have h2 : (pauliSigma k * pauliSigma (k + 2)).trace = 0 :=
    (h _).resolve_right (add_two_ne k)
  rw [lightConeMap_apply, star_qubitGate_conj_expand]
  simp only [traceFst_add, traceFst_smul, traceFst_kronecker, trace_one, trace_pauliSigma,
    h1, h2, zero_smul, smul_zero, zero_add, Fintype.card_fin, smul_smul]
  congr 1
  push_cast
  ring

/-- The Pauli matrices and the identity span the operators of a qubit. -/
theorem eq_sum_pauliSigma (a : Matrix (Fin 2) (Fin 2) ℂ) :
    a = (a.trace / 2) • 1 + ∑ k, ((pauliSigma k * a).trace / 2) • pauliSigma k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliSigma, Fin.sum_univ_three, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- **The dual-unitary gates of this family**: at least two of the three `cos 2J_k` vanish. -/
theorem isDualUnitary_qubitGate_iff (J : Fin 3 → ℝ) :
    IsDualUnitary (qubitGate J) ↔ ∀ k : Fin 3,
      Real.cos (2 * J (k + 1)) * Real.cos (2 * J (k + 2)) = 0 := by
  have hU := qubitGate_mem_unitaryGroup J
  rw [isDualUnitary_iff _ hU]
  constructor
  · intro h k
    have h1 := h (pauliSigma k)
    rw [traceSnd_qubitGate_conj, trace_pauliSigma, zero_smul, smul_eq_zero] at h1
    have h0 : pauliSigma k ≠ 0 := fun h0 => by
      have := pauliSigma_mul_self k
      rw [h0, Matrix.zero_mul] at this
      exact zero_ne_one this
    have h2 := h1.resolve_right h0
    rw [mul_assoc, mul_eq_zero] at h2
    exact_mod_cast h2.resolve_left two_ne_zero
  · intro h a
    set f : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
      { toFun := fun x => traceSnd (star (qubitGate J) * (x ⊗ₖ 1) * qubitGate J)
        map_add' := fun x y => by
          rw [add_kronecker, mul_add, add_mul]
          ext i j
          simp only [traceSnd_apply, Matrix.add_apply, sum_add_distrib]
        map_smul' := fun c x => by
          rw [smul_kronecker, Matrix.mul_smul, Matrix.smul_mul]
          ext i j
          simp only [traceSnd_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum] }
      with hf
    have h1 : f 1 = (2 : ℂ) • 1 := by
      change traceSnd (star (qubitGate J) * (1 ⊗ₖ 1) * qubitGate J) = _
      rw [one_kronecker_one, Matrix.mul_one, mem_unitaryGroup_iff'.1 hU, ← one_kronecker_one,
        traceSnd_kronecker, trace_one, Fintype.card_fin, Nat.cast_ofNat]
    have h2 : ∀ k, f (pauliSigma k) = 0 := fun k => by
      change traceSnd (star (qubitGate J) * (pauliSigma k ⊗ₖ 1) * qubitGate J) = 0
      have hk : (Real.cos (2 * J (k + 1)) : ℂ) * Real.cos (2 * J (k + 2)) = 0 := by
        exact_mod_cast h k
      rw [traceSnd_qubitGate_conj, mul_assoc, hk, mul_zero, zero_smul]
    change f a = a.trace • 1
    conv_lhs => rw [eq_sum_pauliSigma a]
    simp only [map_add, map_sum, map_smul, h1, h2, smul_zero, sum_const_zero, add_zero,
      smul_smul, div_mul_cancel₀ _ (two_ne_zero' ℂ)]

/-- **Not every gate of this family is dual-unitary**: not the one with all couplings `π/8`. -/
theorem not_isDualUnitary_qubitGate : ¬IsDualUnitary (qubitGate fun _ => π / 8) := by
  rw [isDualUnitary_qubitGate_iff, not_forall]
  refine ⟨0, ?_⟩
  have h : 2 * (π / 8) = π / 4 := by ring
  rw [h, Real.cos_pi_div_four]
  have : (0 : ℝ) < √2 := by positivity
  positivity

end PhysicsMath.QuantumMechanics.QuantumCircuits
