module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecificLimits.Basic
public import PhysicsMath.Mathematics.FermionModes
public import PhysicsMath.Mathematics.TracePower

/-!
# Traces with two operators that exchange the two parity sectors

Let `V` be positive definite, `P` a Hermitian involution that commutes with `V`, and `S`, `T`
Hermitian involutions that anticommute with `P`. If the eigenvalues of `V` are at most `Λ` on the
even vectors and at most `B` on the odd ones, then

`tr (S V^m T V^k) ≤ B^m tr (V^k) + size · B^k Λ^m`.

Hence, if `B < Λ` and `Λ` is an eigenvalue of `V`, the ratio `tr (S V^m T V^k) / tr (V^(m+k))`
is in the limit `k → ∞` at most `(B / Λ)^m`, whatever the multiplicities of the eigenvalues are.
Pure mathematics; no physical assumption is used.

## Main results
- `re_trace_sector_le`: the bound
- `le_pow_of_mul_trace_le`: its consequence for large `k`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Finset Filter Complex
open scoped ComplexOrder ComplexConjugate Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The squared length of a vector. -/
private def lengthSq (v : n → ℂ) : ℝ := ∑ i, normSq (v i)

omit [DecidableEq n] in
private theorem star_dotProduct_self (v : n → ℂ) : star v ⬝ᵥ v = (lengthSq v : ℂ) := by
  rw [lengthSq, ofReal_sum]
  exact sum_congr rfl fun i _ => by
    rw [Pi.star_apply, Complex.star_def, normSq_eq_conj_mul_self]

private theorem lengthSq_mulVec_of_unitary {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) (v : n → ℂ) :
    lengthSq (U *ᵥ v) = lengthSq v := by
  have h : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec]
  rw [star_dotProduct_self, star_dotProduct_self] at h
  exact_mod_cast h

/-- A matrix element of `V^m` between `u` and a vector `w` of the sector `P w = τ w`, in which the
eigenvalues are at most `B`. -/
private theorem re_form_pow_le {V P : Matrix n n ℂ} (hV : V.PosDef) (hP : P.IsHermitian)
    (hP2 : P * P = 1) (hPV : Commute P V) {τ B : ℝ} (hτ : τ * τ = 1) (hB0 : 0 ≤ B)
    (hB : ∀ (r : ℝ) (φ : n → ℂ), φ ≠ 0 → P *ᵥ φ = (τ : ℂ) • φ → V *ᵥ φ = (r : ℂ) • φ → r ≤ B)
    (u w : n → ℂ) (hw : P *ᵥ w = (τ : ℂ) • w) (m : ℕ) :
    (star u ⬝ᵥ (V ^ m *ᵥ w)).re ≤ B ^ m * ((lengthSq u + lengthSq w) / 2) := by
  have hH := hV.isHermitian
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUU : Uᴴ * U = 1 := by
    rw [hU, ← star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
  have hUU' : U * Uᴴ = 1 := by
    rw [hU, ← star_eq_conjTranspose]
    exact Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
  set e : n → n → ℂ := fun j => ⇑(hH.eigenvectorBasis j) with he
  have hcol : ∀ (x : n → ℂ) (j : n), (Uᴴ *ᵥ x) j = star (e j) ⬝ᵥ x := fun x j => by
    simp only [mulVec, dotProduct, conjTranspose_apply, hU, IsHermitian.eigenvectorUnitary_apply,
      he, Pi.star_apply]
  -- only eigenvalues of at most `B` occur in `w`
  have hocc : ∀ j, (Uᴴ *ᵥ w) j ≠ 0 → hH.eigenvalues j ≤ B := by
    intro j hj
    have hVe : V *ᵥ e j = (hH.eigenvalues j : ℂ) • e j := by
      rw [he, hH.mulVec_eigenvectorBasis, Complex.coe_smul]
    set f : n → ℂ := e j + (τ : ℂ) • (P *ᵥ e j) with hf
    have hτ' : (τ : ℂ) * τ = 1 := by exact_mod_cast hτ
    have hPf : P *ᵥ f = (τ : ℂ) • f := by
      rw [hf, mulVec_add, mulVec_smul, mulVec_mulVec, hP2, one_mulVec, smul_add, smul_smul, hτ',
        one_smul, add_comm]
    have hVf : V *ᵥ f = (hH.eigenvalues j : ℂ) • f := by
      rw [hf, mulVec_add, mulVec_smul, mulVec_mulVec, ← hPV.eq, ← mulVec_mulVec, hVe,
        mulVec_smul, smul_add, smul_comm (τ : ℂ)]
    refine hB _ f (fun h0 => hj ?_) hPf hVf
    have h : star f ⬝ᵥ w = 2 * (star (e j) ⬝ᵥ w) := by
      rw [hf, star_add, star_smul, star_mulVec, hP.eq, add_dotProduct, smul_dotProduct,
        ← dotProduct_mulVec, hw, dotProduct_smul, smul_smul, Complex.star_def, conj_ofReal, hτ',
        one_smul, two_mul]
    rw [h0, star_zero, zero_dotProduct] at h
    rw [hcol]
    exact (mul_eq_zero.mp h.symm).resolve_left two_ne_zero
  have hpow : ∀ j, V ^ m *ᵥ e j = ((hH.eigenvalues j ^ m : ℝ) : ℂ) • e j := by
    intro j
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mulVec_mulVec, he, hH.mulVec_eigenvectorBasis, ← Complex.coe_smul,
        mulVec_smul, ← he, ih, smul_smul, ← ofReal_mul, ← pow_succ']
  have hdiag : Uᴴ *ᵥ (V ^ m *ᵥ w)
      = fun j => ((hH.eigenvalues j ^ m : ℝ) : ℂ) * (Uᴴ *ᵥ w) j := by
    funext j
    have hVm : (V ^ m)ᴴ = V ^ m := by rw [conjTranspose_pow, hH.eq]
    rw [hcol, hcol, dotProduct_mulVec, ← hVm, ← star_mulVec, hpow, star_smul, smul_dotProduct,
      Complex.star_def, conj_ofReal, smul_eq_mul]
  have hform : star u ⬝ᵥ (V ^ m *ᵥ w)
      = ∑ j, star ((Uᴴ *ᵥ u) j) * (((hH.eigenvalues j ^ m : ℝ) : ℂ) * (Uᴴ *ᵥ w) j) := by
    have h : star u ⬝ᵥ (V ^ m *ᵥ w) = star (Uᴴ *ᵥ u) ⬝ᵥ (Uᴴ *ᵥ (V ^ m *ᵥ w)) := by
      rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec _ U, hUU',
        one_mulVec]
    rw [h, hdiag]
    simp only [dotProduct, Pi.star_apply]
  have hlen : ∀ x : n → ℂ, lengthSq (Uᴴ *ᵥ x) = lengthSq x := fun x =>
    lengthSq_mulVec_of_unitary (by rw [conjTranspose_conjTranspose, hUU']) x
  rw [hform, re_sum, ← hlen u, ← hlen w, lengthSq, lengthSq, ← sum_add_distrib, sum_div, mul_sum]
  refine sum_le_sum fun j _ => ?_
  set x := (Uᴴ *ᵥ u) j with hx
  set y := (Uᴴ *ᵥ w) j with hy
  have h0 : 0 ≤ B ^ m * ((normSq x + normSq y) / 2) :=
    mul_nonneg (pow_nonneg hB0 _)
      (div_nonneg (add_nonneg (normSq_nonneg _) (normSq_nonneg _)) two_pos.le)
  by_cases hy0 : y = 0
  · rw [hy0] at h0 ⊢
    rwa [mul_zero, mul_zero, zero_re]
  have hre : (star x * y).re ≤ (normSq x + normSq y) / 2 := by
    have h := normSq_nonneg (x - y)
    rw [normSq_sub] at h
    have h' : (star x * y).re = (x * conj y).re := by
      rw [Complex.star_def, mul_re, mul_re, conj_re, conj_im, conj_re, conj_im]
      ring
    rw [h']
    linarith
  rw [mul_left_comm, re_ofReal_mul]
  refine (mul_le_mul_of_nonneg_left hre (pow_nonneg (hV.eigenvalues_pos j).le _)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (hV.eigenvalues_pos j).le (hocc j hy0) _)
    (div_nonneg (add_nonneg (normSq_nonneg _) (normSq_nonneg _)) two_pos.le)

variable {V P S T : Matrix n n ℂ} {B Λ : ℝ}

/-- The trace in an orthonormal basis of eigenvectors of `V`. -/
private theorem trace_mul_pow_eq (hV : V.IsHermitian) (A : Matrix n n ℂ) (k : ℕ) :
    (A * V ^ k).trace = ∑ i, ((hV.eigenvalues i ^ k : ℝ) : ℂ)
      * (star (⇑(hV.eigenvectorBasis i)) ⬝ᵥ (A *ᵥ ⇑(hV.eigenvectorBasis i))) := by
  set U : Matrix n n ℂ := (hV.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUU' : U * Uᴴ = 1 := by
    rw [hU, ← star_eq_conjTranspose]
    exact Unitary.mul_star_self_of_mem hV.eigenvectorUnitary.2
  have hpow : ∀ i, V ^ k *ᵥ ⇑(hV.eigenvectorBasis i)
      = ((hV.eigenvalues i ^ k : ℝ) : ℂ) • ⇑(hV.eigenvectorBasis i) := by
    intro i
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mulVec_mulVec, hV.mulVec_eigenvectorBasis, ← Complex.coe_smul,
        mulVec_smul, ih, smul_smul, ← ofReal_mul, ← pow_succ']
  have h : (A * V ^ k).trace = (Uᴴ * (A * V ^ k) * U).trace := by
    rw [trace_mul_cycle, hUU', Matrix.one_mul]
  rw [h, trace]
  refine sum_congr rfl fun i _ => ?_
  have hentry : ∀ M : Matrix n n ℂ, (Uᴴ * M * U) i i
      = star (⇑(hV.eigenvectorBasis i)) ⬝ᵥ (M *ᵥ ⇑(hV.eigenvectorBasis i)) := by
    intro M
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, conjTranspose_apply, hU, IsHermitian.eigenvectorUnitary_apply,
      dotProduct, mulVec, Pi.star_apply]
  rw [diag_apply, hentry, ← mulVec_mulVec, hpow, mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- **Two operators that exchange the parity sectors**: `tr (S V^m T V^k)` is at most
`B^m tr (V^k) + size · B^k Λ^m` if the eigenvalues are at most `Λ` on the even vectors and at most
`B` on the odd ones. -/
theorem re_trace_sector_le (hV : V.PosDef) (hP : P.IsHermitian) (hP2 : P * P = 1)
    (hPV : Commute P V) (hS : S.IsHermitian) (hS2 : S * S = 1) (hSP : S * P = -(P * S))
    (hT : T.IsHermitian) (hT2 : T * T = 1) (hTP : T * P = -(P * T)) (hB0 : 0 ≤ B) (hΛ0 : 0 ≤ Λ)
    (heven : ∀ (r : ℝ) (φ : n → ℂ), φ ≠ 0 → P *ᵥ φ = φ → V *ᵥ φ = (r : ℂ) • φ → r ≤ Λ)
    (hodd : ∀ (r : ℝ) (φ : n → ℂ), φ ≠ 0 → P *ᵥ φ = -φ → V *ᵥ φ = (r : ℂ) • φ → r ≤ B)
    (m k : ℕ) :
    (S * V ^ m * T * V ^ k).trace.re
      ≤ B ^ m * (V ^ k).trace.re + Fintype.card n * (B ^ k * Λ ^ m) := by
  have hH := hV.isHermitian
  have htr : (V ^ k).trace.re = ∑ i, hH.eigenvalues i ^ k := by
    rw [trace_pow_eq_sum_eigenvalues hH, re_sum]
    exact sum_congr rfl fun i _ => by rw [← ofReal_pow, ofReal_re]
  have hsum : ∑ i : n, (B ^ m * hH.eigenvalues i ^ k + B ^ k * Λ ^ m)
      = B ^ m * (V ^ k).trace.re + Fintype.card n * (B ^ k * Λ ^ m) := by
    rw [htr, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  rw [trace_mul_pow_eq hH, re_sum, ← hsum]
  refine sum_le_sum fun i _ => ?_
  rw [re_ofReal_mul]
  set v : n → ℂ := ⇑(hH.eigenvectorBasis i) with hv
  set lam := hH.eigenvalues i with hlam
  have hlam0 : 0 < lam := hV.eigenvalues_pos i
  have hVv : V *ᵥ v = (lam : ℂ) • v := by
    rw [hv, hH.mulVec_eigenvectorBasis, Complex.coe_smul]
  have hv1 : lengthSq v = 1 := by
    have h : star v ⬝ᵥ v = 1 := by
      have h := hH.eigenvectorBasis.orthonormal.1 i
      rw [hv, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
        inner_self_eq_norm_sq_to_K, h]
      norm_num
    rw [star_dotProduct_self] at h
    exact_mod_cast h
  -- the even and the odd part of the eigenvector
  set p : n → ℂ := (2 : ℂ)⁻¹ • (v + P *ᵥ v) with hp
  set q : n → ℂ := (2 : ℂ)⁻¹ • (v - P *ᵥ v) with hq
  have hPP : P *ᵥ (P *ᵥ v) = v := by rw [mulVec_mulVec, hP2, one_mulVec]
  have hPp : P *ᵥ p = p := by rw [hp, mulVec_smul, mulVec_add, hPP, add_comm]
  have hPq : P *ᵥ q = -q := by rw [hq, mulVec_smul, mulVec_sub, hPP, ← smul_neg, neg_sub]
  have hpq : p + q = v := by
    rw [hp, hq]
    module
  -- even and odd vectors are orthogonal
  have horth : ∀ x y : n → ℂ, P *ᵥ x = x → P *ᵥ y = -y → star x ⬝ᵥ y = 0 := by
    intro x y hx hy
    have h : star x ⬝ᵥ (P *ᵥ y) = star x ⬝ᵥ y := by
      conv_rhs => rw [← hx]
      rw [star_mulVec, hP.eq, ← dotProduct_mulVec]
    rw [hy, dotProduct_neg] at h
    exact self_eq_neg.mp h.symm
  have horth' : ∀ x y : n → ℂ, P *ᵥ x = -x → P *ᵥ y = y → star x ⬝ᵥ y = 0 := by
    intro x y hx hy
    rw [star_dotProduct, horth y x hy hx, star_zero]
  have hlen : lengthSq p + lengthSq q = 1 := by
    have h : star v ⬝ᵥ v = star p ⬝ᵥ p + star q ⬝ᵥ q := by
      rw [← hpq, star_add, add_dotProduct, dotProduct_add, dotProduct_add, horth p q hPp hPq,
        horth' q p hPq hPp, add_zero, zero_add]
    rw [star_dotProduct_self, star_dotProduct_self, star_dotProduct_self, hv1] at h
    exact_mod_cast h.symm
  have hp0 : 0 ≤ lengthSq p := sum_nonneg fun _ _ => normSq_nonneg _
  have hq0 : 0 ≤ lengthSq q := sum_nonneg fun _ _ => normSq_nonneg _
  -- `S` and `T` exchange the sectors, `V^m` preserves them
  have hflip : ∀ X : Matrix n n ℂ, X * P = -(P * X) → ∀ (x : n → ℂ) (τ : ℂ), P *ᵥ x = τ • x →
      P *ᵥ (X *ᵥ x) = (-τ) • (X *ᵥ x) := by
    intro X hX x τ hx
    rw [mulVec_mulVec, ← neg_neg (P * X), ← hX, neg_mulVec, ← mulVec_mulVec, hx, mulVec_smul,
      neg_smul]
  have hSp := hflip S hSP p 1 (by rw [hPp, one_smul])
  have hSq := hflip S hSP q (-1) (by rw [hPq, neg_one_smul])
  have hTp := hflip T hTP p 1 (by rw [hPp, one_smul])
  have hTq := hflip T hTP q (-1) (by rw [hPq, neg_one_smul])
  rw [neg_one_smul] at hSp hTp
  rw [neg_neg, one_smul] at hSq hTq
  have hPm : ∀ (x : n → ℂ) (τ : ℂ), P *ᵥ x = τ • x → P *ᵥ (V ^ m *ᵥ x) = τ • (V ^ m *ᵥ x) := by
    intro x τ hx
    rw [mulVec_mulVec, (hPV.pow_right m).eq, ← mulVec_mulVec, hx, mulVec_smul]
  have hTp' := hPm _ (-1) (by rw [hTp, neg_one_smul])
  have hTq' := hPm _ 1 (by rw [hTq, one_smul])
  rw [neg_one_smul] at hTp'
  rw [one_smul] at hTq'
  have hform : star v ⬝ᵥ ((S * V ^ m * T) *ᵥ v)
      = star (S *ᵥ p) ⬝ᵥ (V ^ m *ᵥ (T *ᵥ p)) + star (S *ᵥ q) ⬝ᵥ (V ^ m *ᵥ (T *ᵥ q)) := by
    have h : star v ⬝ᵥ ((S * V ^ m * T) *ᵥ v) = star (S *ᵥ v) ⬝ᵥ (V ^ m *ᵥ (T *ᵥ v)) := by
      rw [star_mulVec, hS.eq, ← dotProduct_mulVec]
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    rw [h, ← hpq]
    simp only [mulVec_add, star_add, add_dotProduct, dotProduct_add]
    rw [horth' _ _ hSp hTq', horth _ _ hSq hTp', add_zero, zero_add]
  have hSlen : ∀ x, lengthSq (S *ᵥ x) = lengthSq x := fun x =>
    lengthSq_mulVec_of_unitary (by rw [hS.eq, hS2]) x
  have hTlen : ∀ x, lengthSq (T *ᵥ x) = lengthSq x := fun x =>
    lengthSq_mulVec_of_unitary (by rw [hT.eq, hT2]) x
  have h1 := re_form_pow_le hV hP hP2 hPV (τ := -1) (B := B) (by ring) hB0
    (fun r φ h0 hPφ hVφ => hodd r φ h0 (by rw [hPφ, ofReal_neg, ofReal_one, neg_one_smul]) hVφ)
    (S *ᵥ p) (T *ᵥ p) (by rw [hTp, ofReal_neg, ofReal_one, neg_one_smul]) m
  have h2 := re_form_pow_le hV hP hP2 hPV (τ := 1) (B := Λ) (by ring) hΛ0
    (fun r φ h0 hPφ hVφ => heven r φ h0 (by rw [hPφ, ofReal_one, one_smul]) hVφ)
    (S *ᵥ q) (T *ᵥ q) (by rw [hTq, ofReal_one, one_smul]) m
  rw [hSlen, hTlen, add_self_div_two] at h1 h2
  -- the odd part comes with a small eigenvalue
  have hsmall : lam ^ k * lengthSq q ≤ B ^ k := by
    by_cases h : q = 0
    · have h0 : lengthSq q = 0 := by simp [lengthSq, h]
      rw [h0, mul_zero]
      exact pow_nonneg hB0 _
    have hVq : V *ᵥ q = (lam : ℂ) • q := by
      rw [hq, mulVec_smul, mulVec_sub, mulVec_mulVec, ← hPV.eq, ← mulVec_mulVec, hVv,
        mulVec_smul, ← smul_sub, smul_comm]
    exact (mul_le_of_le_one_right (pow_nonneg hlam0.le _) (by linarith)).trans
      (pow_le_pow_left₀ hlam0.le (hodd lam q h hPq hVq) k)
  have hfirst : lam ^ k * (B ^ m * lengthSq p) ≤ B ^ m * lam ^ k := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (pow_nonneg hlam0.le _) (by linarith)) (pow_nonneg hB0 _)
  have hsecond : lam ^ k * (Λ ^ m * lengthSq q) ≤ B ^ k * Λ ^ m := by
    rw [mul_left_comm, mul_comm (B ^ k)]
    exact mul_le_mul_of_nonneg_left hsmall (pow_nonneg hΛ0 _)
  rw [hform, add_re]
  refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (pow_nonneg hlam0.le _)).trans ?_
  rw [mul_add]
  exact add_le_add hfirst hsecond

/-- **The limit of large `k`**: if the odd eigenvalues lie below the largest eigenvalue `Λ`, and
`x tr (V^(m+k)) ≤ tr (S V^m T V^k)` for all large `k`, then `x ≤ (B / Λ)^m`. -/
theorem le_pow_of_mul_trace_le (hV : V.PosDef) (hP : P.IsHermitian) (hP2 : P * P = 1)
    (hPV : Commute P V) (hS : S.IsHermitian) (hS2 : S * S = 1) (hSP : S * P = -(P * S))
    (hT : T.IsHermitian) (hT2 : T * T = 1) (hTP : T * P = -(P * T)) (hB0 : 0 ≤ B) (hBΛ : B < Λ)
    (hmax : ∀ (r : ℝ) (φ : n → ℂ), φ ≠ 0 → V *ᵥ φ = (r : ℂ) • φ → r ≤ Λ)
    (htop : ∃ φ : n → ℂ, φ ≠ 0 ∧ V *ᵥ φ = (Λ : ℂ) • φ)
    (hodd : ∀ (r : ℝ) (φ : n → ℂ), φ ≠ 0 → P *ᵥ φ = -φ → V *ᵥ φ = (r : ℂ) • φ → r ≤ B)
    {x : ℝ} {m : ℕ}
    (hx : ∀ᶠ k in atTop, x * (V ^ (m + k)).trace.re ≤ (S * V ^ m * T * V ^ k).trace.re) :
    x ≤ (B / Λ) ^ m := by
  have hΛ : 0 < Λ := hB0.trans_lt hBΛ
  have hH := hV.isHermitian
  have hle : ∀ i, hH.eigenvalues i ≤ Λ := fun i =>
    hmax _ _ (fun h0 => hH.eigenvectorBasis.orthonormal.ne_zero i ((WithLp.ofLp_eq_zero 2).mp h0))
      (by rw [hH.mulVec_eigenvectorBasis, Complex.coe_smul])
  -- `tr V^k / Λ^k` tends to the multiplicity of `Λ`
  set z : ℕ → ℝ := fun k => (V ^ k).trace.re / Λ ^ k with hz
  have htr : ∀ k, (V ^ k).trace.re = ∑ i, hH.eigenvalues i ^ k := fun k => by
    rw [trace_pow_eq_sum_eigenvalues hH, re_sum]
    exact sum_congr rfl fun i _ => by rw [← ofReal_pow, ofReal_re]
  set C : ℝ := ∑ i, if hH.eigenvalues i = Λ then 1 else 0 with hC
  have hzlim : Tendsto z atTop (𝓝 C) := by
    have h : z = fun k => ∑ i, (hH.eigenvalues i / Λ) ^ k := by
      funext k
      simp only [hz, htr, sum_div, div_pow]
    rw [h]
    refine tendsto_finsetSum _ fun i _ => ?_
    split_ifs with hi
    · exact tendsto_const_nhds.congr fun k => by rw [hi, div_self hΛ.ne', one_pow]
    · exact tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (hV.eigenvalues_pos i).le hΛ.le)
        ((div_lt_one hΛ).mpr (lt_of_le_of_ne (hle i) hi))
  have hCpos : 0 < C := by
    obtain ⟨φ, hφ0, hVφ⟩ := htop
    obtain ⟨i, hi⟩ := exists_eigenvalues_eq hH hφ0 hVφ
    refine sum_pos' (fun j _ => by split_ifs <;> norm_num) ⟨i, mem_univ _, ?_⟩
    rw [ite_eq_left hi]
    exact one_pos
  set q := B / Λ with hq
  have hq0 : 0 ≤ q := div_nonneg hB0 hΛ.le
  have hq1 : q < 1 := (div_lt_one hΛ).mpr hBΛ
  have hlim1 : Tendsto (fun k => x * z (m + k)) atTop (𝓝 (x * C)) := by
    have h := (tendsto_add_atTop_iff_nat m).mpr hzlim
    simp only [add_comm _ m] at h
    exact h.const_mul x
  have hlim2 : Tendsto (fun k => q ^ m * z k + Fintype.card n * q ^ k) atTop
      (𝓝 (q ^ m * C)) := by
    have h := (hzlim.const_mul (q ^ m)).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (Fintype.card n : ℝ))
    rwa [mul_zero, add_zero] at h
  refine le_of_mul_le_mul_right (le_of_tendsto_of_tendsto hlim1 hlim2 ?_) hCpos
  filter_upwards [hx] with k hk
  have hb := hk.trans (re_trace_sector_le hV hP hP2 hPV hS hS2 hSP hT hT2 hTP hB0 hΛ.le
    (fun r φ h0 _ h => hmax r φ h0 h) hodd m k)
  have h1 : x * z (m + k) = x * (V ^ (m + k)).trace.re / Λ ^ (m + k) := by
    rw [hz, mul_div_assoc]
  have h2 : q ^ m * z k + Fintype.card n * q ^ k
      = (B ^ m * (V ^ k).trace.re + Fintype.card n * (B ^ k * Λ ^ m)) / Λ ^ (m + k) := by
    have hm := pow_ne_zero m hΛ.ne'
    have hk' := pow_ne_zero k hΛ.ne'
    rw [hz, hq]
    simp only [div_pow, pow_add]
    field_simp
  rw [h1, h2]
  exact div_le_div_of_nonneg_right hb (pow_nonneg hΛ.le _)

end PhysicsMath.Mathematics
