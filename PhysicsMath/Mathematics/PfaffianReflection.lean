module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import PhysicsMath.Mathematics.ChernFrames
public import PhysicsMath.Mathematics.Pfaffian
public import PhysicsMath.Mathematics.QuaternionicStructure

/-!
# The Pfaffian of a reflected antisymmetric matrix

Let `v` be an antisymmetric unitary matrix and `q` a Hermitian involution such that `q v` is
antisymmetric too. Then `q` has an even number `N` of eigenvalues `-1`, and
`Pf (q v) = (-1)^{N/2} Pf v`. Pure mathematics; no physical assumption is used.

## Main results
- `det_one_add_smul_idempotent`: `det (1 + c E) = (1 + c)^{tr E}`
- `pfaffian_involution_mul`
-/

@[expose] public section

open Matrix Complex

namespace PhysicsMath.Mathematics

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `det (1 + c E) = (1 + c)^N` for an idempotent `E` of trace `N`. -/
theorem det_one_add_smul_idempotent {E : Matrix n n ℂ} (hE : E * E = E) {N : ℕ}
    (hN : E.trace = N) (c : ℂ) : (1 + c • E).det = (1 + c) ^ N := by
  obtain ⟨r, V, W, h1, h2, h3⟩ := exists_factorization_of_idempotent hE
  have : r = N := by exact_mod_cast h3.symm.trans hN
  subst this
  have e : (1 : Matrix (Fin r) (Fin r) ℂ) + W * (c • V) = (1 + c) • 1 := by
    rw [Matrix.mul_smul, h2, add_smul, one_smul]
  rw [← h1, ← Matrix.smul_mul, det_one_add_mul_comm, e, det_smul, det_one, mul_one,
    Fintype.card_fin]

/-- **`Pf (q v) = (-1)^{N/2} Pf v`** for an antisymmetric unitary `v` and a Hermitian involution
`q` with `q v` antisymmetric, where `N` is the number of eigenvalues `-1` of `q`. This number is
even. -/
theorem pfaffian_involution_mul {r : ℕ} {q v : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ}
    (hq : qᴴ = q) (hq2 : q * q = 1) (hv : vᴴ * v = 1) (hva : vᵀ = -v)
    (hqv : (q * v)ᵀ = -(q * v)) {N : ℕ}
    (hN : ((2 : ℂ)⁻¹ • (1 - q)).trace = N) :
    Even N ∧ pfaffian (q * v) = (-1) ^ (N / 2) * pfaffian v ∧ q.det = 1 := by
  set E : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ := (2 : ℂ)⁻¹ • (1 - q) with hE
  have hqE : q = 1 - (2 : ℂ) • E := by
    rw [hE, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, sub_sub_cancel]
  have hEE : E * E = E := by
    have h : (1 - q) * (1 - q) = (2 : ℂ) • (1 - q) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hq2, Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_one, two_smul]
      abel
    rw [hE, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, smul_smul]
    congr 1
    norm_num
  clear_value E
  -- `q v = v qᵀ`, hence `E v = v Eᵀ`
  have hcomm : q * v = v * qᵀ := by
    rw [transpose_mul, hva, Matrix.neg_mul] at hqv
    exact (neg_injective hqv).symm
  have hEv : E * v = v * Eᵀ := by
    rw [hE, transpose_smul, transpose_sub, transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hcomm]
  have heven : Even N := by
    have hsq : v * v.map (starRingEnd ℂ) = -1 := by
      have h : v.map (starRingEnd ℂ) = -vᴴ := by
        have h : v.map (starRingEnd ℂ) = (vᵀ)ᴴ := by
          ext i j
          simp
        rw [h, hva, conjTranspose_neg]
      rw [h, Matrix.mul_neg, mul_eq_one_comm.1 hv]
    have hEc : E.map (starRingEnd ℂ) = Eᵀ := by
      have hEh : Eᴴ = E := by
        rw [hE, conjTranspose_smul, conjTranspose_sub, conjTranspose_one, hq, star_inv₀,
          star_ofNat]
      conv_rhs => rw [← hEh]
      ext i j
      simp
    obtain ⟨m, hm⟩ := exists_trace_eq_two_mul_of_idempotent hv hsq hEE (by rw [hEc, hEv])
    have : N = 2 * m := by exact_mod_cast hN.symm.trans hm
    exact ⟨m, this.trans (two_mul m)⟩
  obtain ⟨m, hm⟩ := heven
  refine ⟨⟨m, hm⟩, ?_, ?_⟩
  · set h : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ := 1 + (I - 1) • E with hh
    have hhv : v * hᵀ = h * v := by
      rw [hh, transpose_add, transpose_one, transpose_smul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, hEv]
    have hh2 : h * h = q := by
      have hc : (I - 1) + (I - 1) + (I - 1) * (I - 1) = -2 := by
        linear_combination I_mul_I
      rw [hh, hqE, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul,
        Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hEE, smul_smul]
      conv_rhs => rw [sub_eq_add_neg, ← neg_smul, ← hc, add_smul, add_smul]
      abel
    have hdet : h.det = (-1) ^ m := by
      have hI : (1 : ℂ) + (I - 1) = I := by ring
      rw [hh, det_one_add_smul_idempotent hEE hN, hI, hm, ← two_mul, pow_mul, I_sq]
    have e : h * v * hᵀ = q * v := by rw [Matrix.mul_assoc, hhv, ← Matrix.mul_assoc, hh2]
    have hm2 : N / 2 = m := by omega
    rw [← e, pfaffian_mul_mul_transpose, hdet, hm2]
  · have h1 : q = 1 + (-2 : ℂ) • E := by rw [neg_smul, ← sub_eq_add_neg, ← hqE]
    have h2 : (1 : ℂ) + -2 = -1 := by norm_num
    rw [h1, det_one_add_smul_idempotent hEE hN, h2, hm, ← two_mul, pow_mul, neg_one_sq,
      one_pow]

end PhysicsMath.Mathematics
