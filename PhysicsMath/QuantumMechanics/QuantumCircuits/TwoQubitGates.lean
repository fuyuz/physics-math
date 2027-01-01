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
- `not_isDualUnitary_qubitGate`: a typical gate is not dual-unitary
- `isDualUnitary_kickedIsing`: the gate of the kicked Ising chain at its self-dual point
- `lightConeMap_localGate`: `M` with one-site unitaries
- `conserved_example`, `decay_example`, `nilpotent_example`: **a conserved quantity that moves,
  exponential decay, and correlations that vanish exactly from the second step on**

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
private noncomputable def rot (k : Fin 3) (θ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • pauliPair k

private theorem pauliPair_mul_self (k : Fin 3) : pauliPair k * pauliPair k = 1 := by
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
private theorem exp_involution (P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hP : P * P = 1)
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

private theorem commute_rot (i j : Fin 3) (a b : ℝ) : Commute (rot i a) (rot j b) := by
  have h := ((commute_pauliPair i j).smul_left (Complex.I * Real.sin a)).smul_right
    (Complex.I * Real.sin b)
  exact ((Commute.one_left _).smul_left _).add_left
    (((Commute.one_right _).smul_right _).add_right h)

/-- The gate is the product of three commuting rotations. -/
private theorem qubitGate_eq_rot (J : Fin 3 → ℝ) (k : Fin 3) :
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

private theorem rot_zero (k : Fin 3) : rot k 0 = 1 := by simp [rot]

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

private theorem trace_pauliSigma (k : Fin 3) : (pauliSigma k).trace = 0 := by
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

private theorem traceSnd_add_smul (a b c d : ℂ) (A B C D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    traceSnd (a • A + b • B + c • C + d • D)
      = a • traceSnd A + b • traceSnd B + c • traceSnd C + d • traceSnd D := by
  ext i j
  simp only [traceSnd_apply, Matrix.add_apply, Matrix.smul_apply, sum_add_distrib, smul_eq_mul,
    mul_sum]

private theorem traceFst_add_smul (a b c d : ℂ) (A B C D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    traceFst (a • A + b • B + c • C + d • D)
      = a • traceFst A + b • traceFst B + c • traceFst C + d • traceFst D := by
  ext i j
  simp only [traceFst_apply, Matrix.add_apply, Matrix.smul_apply, sum_add_distrib, smul_eq_mul,
    mul_sum]

/-- **What stays**: `tr₂ (U† (σ_k ⊗ 1) U) = 2 cos 2J_{k+1} cos 2J_{k+2} σ_k`. -/
theorem traceSnd_qubitGate_conj (J : Fin 3 → ℝ) (k : Fin 3) :
    traceSnd (star (qubitGate J) * (pauliSigma k ⊗ₖ 1) * qubitGate J)
      = (2 * Real.cos (2 * J (k + 1)) * Real.cos (2 * J (k + 2)) : ℂ) • pauliSigma k := by
  rw [star_qubitGate_conj_expand, traceSnd_add_smul]
  simp only [traceSnd_kronecker, trace_one, trace_pauliSigma, zero_smul, smul_zero, add_zero,
    Fintype.card_fin, smul_smul]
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
  rw [lightConeMap_apply, star_qubitGate_conj_expand, traceFst_add_smul]
  simp only [traceFst_kronecker, trace_one, trace_pauliSigma, h1, h2, zero_smul, smul_zero,
    zero_add, Fintype.card_fin, smul_smul]
  congr 1
  push_cast
  ring

/-- The Pauli matrices and the identity span the operators of a qubit. -/
private theorem eq_sum_pauliSigma (a : Matrix (Fin 2) (Fin 2) ℂ) :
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

/-- **A typical gate is not dual-unitary**, for example all couplings equal to `π/8`. -/
theorem not_isDualUnitary_qubitGate : ¬IsDualUnitary (qubitGate fun _ => π / 8) := by
  rw [isDualUnitary_qubitGate_iff, not_forall]
  refine ⟨0, ?_⟩
  have h : 2 * (π / 8) = π / 4 := by ring
  rw [h, Real.cos_pi_div_four]
  have : (0 : ℝ) < √2 := by positivity
  positivity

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
