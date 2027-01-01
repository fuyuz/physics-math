module

public import PhysicsMath.Mathematics.ApolarContraction
public import PhysicsMath.Mathematics.ZerosLeNegOne

/-!
# The zeros of a convolution of zonal polynomials on the sphere of `ℝ³`

Let `f` and `g` be real polynomials whose zeros are all real and at most `-1`. Then the same holds
for their convolution `f ⋆ g` over the unit sphere of `ℝ³`, that is for `δ = 1`.

Write `2t = p² + p⁻²` with `Re p > 0`, which is possible for every complex `t` outside
`(-∞, -1]`. For `f = ∏ (t + x)` and `g = ∏ (t + y)` of degrees with the sum `M`, the number
`(M+1)! (f ⋆ g)(t)` is the contraction of `ApolarContraction.lean` for the matrices
`[[x, p⁻¹], [p, x]]` and `[[y, p], [p⁻¹, y]]`. For `x, y ≥ 1` they map the closed right half-plane
into the open one, so that the contraction does not vanish. Pure mathematics; no physical
assumption is used.

## Main results
- `halfForm_mulVec_pos`: the matrices map the closed half-plane into the open one
- `diagonalPairing_eq_zonalConv`: the convolution as a contraction
- `aeval_zonalConv_one_ne_zero`: `∏ (X + x) ⋆ ∏ (X + y)` has no zero outside `(-∞, -1]`
- `ZerosLeNegOne.zonalConv_one`: **if all zeros of `f` and `g` are real and at most `-1`, then the
  same holds for `f ⋆ g` on the sphere of `ℝ³`**

## Not covered
- The spheres of `ℝᴺ` with `N ≥ 4`. A theorem of D'Ambrosio on means over spheres of every
  dimension is claimed to give the same statement for all `N ≥ 2` (Damböck), which contains
  Conjecture 4.11 of Tomar for `N = 4`. Here `N = 3` has a proof by Grace's classical theorem.

## References
- T. S. Tomar, *Positive correlation of bond energies in the O(3) and O(4) models*, preprint
  (November 2026, version 5), Conjecture 4.11,
  https://www.alphaxiv.org/abs/2612.bond-energy-correlation-o3-o4
- I. D'Ambrosio, *Partition function zeros of ferromagnetic classical rotors with any number of
  components are purely imaginary*, preprint (December 2026, version 2), Theorem 4.1,
  https://hexagonmath.org/abs/2612.05780v2
- J. Damböck, *Series closure for all entire inputs via the sphere contraction theorem, in every
  dimension at least two*, public note (December 2026),
  https://github.com/OpenRSI-Foundation/physics-commons/issues/10434
- J. H. Grace, *The zeros of a polynomial*, Proc. Cambridge Philos. Soc. **11**, 352 (1902)
-/

@[expose] public section

open Polynomial Matrix Finset
open scoped Nat

namespace PhysicsMath.Mathematics

/-- Every complex number outside `(-∞, -1]` is `(p² + p⁻²)/2` with `Re p > 0`. -/
theorem exists_half_sq_add_inv_sq {t : ℂ} (ht : ¬(t.im = 0 ∧ t.re ≤ -1)) :
    ∃ p : ℂ, 0 < p.re ∧ 2 * t = p ^ 2 + p⁻¹ ^ 2 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (t ^ 2 - 1) two_pos
  obtain ⟨p, hp⟩ := IsAlgClosed.exists_pow_nat_eq (t + r) two_pos
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact one_ne_zero (by linear_combination (r - t) * hp + hr : (1 : ℂ) = 0)
  have hinv : p⁻¹ ^ 2 = t - r := by
    rw [inv_pow, hp]
    exact inv_eq_of_mul_eq_one_right (by linear_combination -hr)
  have h2t : 2 * t = p ^ 2 + p⁻¹ ^ 2 := by rw [hinv, hp]; ring
  rcases lt_trichotomy p.re 0 with h | h | h
  · exact ⟨-p, by simpa using h, by rw [h2t, inv_neg]; ring⟩
  · refine absurd ?_ ht
    have him : p.im ≠ 0 := fun h' => hp0 (Complex.ext h h')
    have e1 : p = p.im * Complex.I := Complex.ext (by simp [h]) (by simp)
    have e2 : 2 * t = ((-(p.im ^ 2 + (p.im ^ 2)⁻¹) : ℝ) : ℂ) := by
      rw [h2t, e1]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re,
        mul_one, mul_zero, add_zero, mul_inv, mul_pow, Complex.I_sq, inv_pow]
      push_cast
      ring
    have hre := congrArg Complex.re e2
    have hi := congrArg Complex.im e2
    rw [Complex.ofReal_re] at hre
    rw [Complex.ofReal_im] at hi
    simp at hre hi
    refine ⟨hi, ?_⟩
    have hsq : 0 < p.im ^ 2 := by positivity
    have h3 : 2 ≤ p.im ^ 2 + (p.im ^ 2)⁻¹ := by
      have h4 : p.im ^ 2 * (p.im ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hsq.ne'
      nlinarith [sq_nonneg (p.im ^ 2 - 1), inv_pos.2 hsq, sq_nonneg (p.im ^ 2 - (p.im ^ 2)⁻¹)]
    linarith
  · exact ⟨p, h, h2t⟩

/-- For `p q = 1`, `Re p > 0` and `x ≥ 1` the matrix `[[x, q], [p, x]]` maps the closed right
half-plane with the point at infinity into the open half-plane. -/
theorem halfForm_mulVec_pos {p q : ℂ} (hpq : p * q = 1) (hp : 0 < p.re) {x : ℝ} (hx : 1 ≤ x)
    {v : Fin 2 → ℂ} (hv0 : v ≠ 0) (hv : 0 ≤ halfForm v) :
    0 < halfForm (!![(x : ℂ), q; p, x] *ᵥ v) := by
  have hp0 : p ≠ 0 := left_ne_zero_of_mul_eq_one hpq
  have hP : 0 < Complex.normSq p := Complex.normSq_pos.2 hp0
  have hq : q * (Complex.normSq p : ℂ) = (starRingEnd ℂ) p := by
    rw [← Complex.mul_conj]
    linear_combination (starRingEnd ℂ) p * hpq
  have hqr := congrArg Complex.re hq
  have hqi := congrArg Complex.im hq
  rw [Complex.re_mul_ofReal, Complex.conj_re] at hqr
  rw [Complex.im_mul_ofReal, Complex.conj_im] at hqi
  have hne : p * v 0 + v 1 ≠ 0 := by
    intro h
    have h1 : v 1 = -(p * v 0) := by linear_combination h
    have h2 : halfForm v = -(p.re * Complex.normSq (v 0)) := by
      rw [halfForm_eq, h1, Complex.normSq_apply]
      simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im]
      ring
    have h3 : v 0 = 0 := by
      by_contra h3
      linarith [mul_pos hp (Complex.normSq_pos.2 h3)]
    exact hv0 (funext (Fin.forall_fin_two.2 ⟨h3, by simp [h1, h3]⟩))
  have key : Complex.normSq p * halfForm (!![(x : ℂ), q; p, x] *ᵥ v)
      = p.re * Complex.normSq (p * v 0 + v 1)
        + (x - 1) * (p.re * (Complex.normSq p * Complex.normSq (v 0) + Complex.normSq (v 1)))
        + (x ^ 2 - 1) * (Complex.normSq p * halfForm v) := by
    have e1 : (!![(x : ℂ), q; p, x] *ᵥ v) 0 = x * v 0 + q * v 1 := by
      simp [mulVec, dotProduct, Fin.sum_univ_two]
    have e2 : (!![(x : ℂ), q; p, x] *ᵥ v) 1 = p * v 0 + x * v 1 := by
      simp [mulVec, dotProduct, Fin.sum_univ_two]
    rw [halfForm_eq, halfForm_eq, e1, e2]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.normSq_apply, zero_mul, sub_zero, add_zero] at hqr hqi ⊢
    linear_combination ((v 1).re * (p.re * (v 0).re - p.im * (v 0).im + x * (v 1).re)
      + (v 1).im * (p.re * (v 0).im + p.im * (v 0).re + x * (v 1).im)) * hqr
      - ((v 1).im * (p.re * (v 0).re - p.im * (v 0).im + x * (v 1).re)
      - (v 1).re * (p.re * (v 0).im + p.im * (v 0).re + x * (v 1).im)) * hqi
  have h1 : 0 < p.re * Complex.normSq (p * v 0 + v 1) := mul_pos hp (Complex.normSq_pos.2 hne)
  have h2 : 0 ≤ (x - 1) * (p.re * (Complex.normSq p * Complex.normSq (v 0)
      + Complex.normSq (v 1))) := mul_nonneg (by linarith) (mul_nonneg hp.le (add_nonneg
    (mul_nonneg hP.le (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)))
  have h3 : 0 ≤ (x ^ 2 - 1) * (Complex.normSq p * halfForm v) :=
    mul_nonneg (by nlinarith) (mul_nonneg hP.le hv)
  exact pos_of_mul_pos_right (by rw [key]; linarith) hP.le

/-! ## The convolution as a contraction -/

theorem natDegree_bilinearFactor_le (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (bilinearFactor A).natDegree ≤ 1 := by
  rw [bilinearFactor, mul_comm]
  exact natDegree_linear_le

/-- The identity matrix acts on the contraction as the number `M + 2`. -/
theorem diagonalPairing_bilinearFactor_one_mul {M : ℕ} {G : ℂ[X][X]} (hG : G.natDegree ≤ M) :
    diagonalPairing (M + 1) (bilinearFactor 1 * G) = (M + 2) * diagonalPairing M G := by
  have h0 : bilinearFactor 1 = X * C X + 1 := by
    simp [bilinearFactor, linearFactor]
  have h1 : G.coeff (M + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  simp only [diagonalPairing, LinearMap.coe_mk, AddHom.coe_mk, h0, add_mul, one_mul, coeff_add,
    mul_add, sum_add_distrib]
  rw [sum_range_succ', sum_range_succ (fun a => _ * (G.coeff a).coeff a), h1, mul_assoc,
    coeff_X_mul_zero]
  simp only [coeff_zero, mul_zero, add_zero, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  have ha' : a ≤ M := Nat.lt_succ_iff.1 (mem_range.1 ha)
  rw [mul_assoc, coeff_X_mul, coeff_C_mul, coeff_X_mul, show M + 1 - (a + 1) = M - a by omega,
    show M + 1 - a = M - a + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  push_cast [Nat.cast_sub ha']
  ring

/-- The coefficients of a power of a linear form. -/
theorem coeff_linearFactor_pow (w : Fin 2 → ℂ) (n k : ℕ) :
    (linearFactor w ^ n).coeff k = n.choose k * w 0 ^ k * w 1 ^ (n - k) := by
  have h : linearFactor w ^ n
      = ∑ i ∈ range (n + 1), C (n.choose i * w 0 ^ i * w 1 ^ (n - i)) * X ^ i := by
    rw [linearFactor, add_pow]
    refine sum_congr rfl fun i _ => ?_
    simp only [C_mul, C_pow, map_natCast, mul_pow]
    ring
  rw [h, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq, ite_eq_left_iff]
  intro hk
  rw [Nat.choose_eq_zero_of_lt (by simpa using hk)]
  simp

/-- The pairing with the `M`-th power of a linear form is a value of the other polynomial. -/
theorem fischerPairing_pow_prod (v : Fin 2 → ℂ) (W : Multiset (Fin 2 → ℂ)) :
    fischerPairing W.card (linearFactor v ^ W.card) (W.map linearFactor).prod
      = W.card ! * (W.map fun w => w ⬝ᵥ v).prod := by
  have h1 : ∀ (M : ℕ) (p : ℂ[X]), fischerPairing M (linearFactor v ^ M) p
      = M ! * ∑ a ∈ range (M + 1), p.coeff a * (v 0 ^ a * v 1 ^ (M - a)) := fun M p => by
    rw [fischerPairing, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    have ha' : a ≤ M := Nat.lt_succ_iff.1 (mem_range.1 ha)
    rw [coeff_linearFactor_pow, ← Nat.choose_mul_factorial_mul_factorial ha']
    push_cast
    ring
  rw [h1]
  congr 1
  induction W using Multiset.induction_on with
  | empty => simp
  | cons w W ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.map_cons,
      Multiset.prod_cons, ← ih]
    set p := (W.map linearFactor).prod with hp
    have h2 : p.coeff (W.card + 1) = 0 := coeff_eq_zero_of_natDegree_lt
      (Nat.lt_succ_of_le (natDegree_prod_linearFactor_le W))
    have h3 : ∀ a, (linearFactor w * p).coeff a = w 0 * (X * p).coeff a + w 1 * p.coeff a :=
      fun a => by rw [linearFactor, add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_C_mul]
    simp only [h3, add_mul, sum_add_distrib]
    rw [sum_range_succ', sum_range_succ (fun a => w 1 * p.coeff a * _), h2, coeff_X_mul_zero]
    simp only [mul_zero, zero_mul, add_zero, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    have ha' : a ≤ W.card := Nat.lt_succ_iff.1 (mem_range.1 ha)
    rw [coeff_X_mul, show W.card + 1 - (a + 1) = W.card - a by omega,
      show W.card + 1 - a = W.card - a + 1 by omega, dotProduct, Fin.sum_univ_two]
    ring

/-- The pairing of two products of powers of two linear forms. -/
theorem fischerPairing_pow_mul_pow (z z' w w' : Fin 2 → ℂ) (m n : ℕ) :
    fischerPairing (m + n) (linearFactor z ^ m * linearFactor z' ^ n)
        (linearFactor w ^ m * linearFactor w' ^ n)
      = m ! * n ! * ∑ k ∈ range (m + 1), (n.choose k * (w' ⬝ᵥ z) ^ k * (w' ⬝ᵥ z') ^ (n - k))
        * (m.choose k * (w ⬝ᵥ z) ^ (m - k) * (w ⬝ᵥ z') ^ k) := by
  set P := linearFactor w ^ m * linearFactor w' ^ n with hP
  -- a generating function in `s`
  have h1 : ∀ s : ℂ, ∑ a ∈ range (m + n + 1), s ^ a * ((m + n).choose a
      * fischerPairing (m + n) (linearFactor z ^ a * linearFactor z' ^ (m + n - a)) P)
      = (m + n)! * ((s * (w ⬝ᵥ z) + w ⬝ᵥ z') ^ m * (s * (w' ⬝ᵥ z) + w' ⬝ᵥ z') ^ n) := by
    intro s
    have h2 := fischerPairing_pow_prod (s • z + z')
      (Multiset.replicate m w + Multiset.replicate n w')
    simp only [Multiset.card_add, Multiset.card_replicate, Multiset.map_add,
      Multiset.map_replicate, Multiset.prod_add, Multiset.prod_replicate, dotProduct_add,
      dotProduct_smul, smul_eq_mul] at h2
    rw [← h2, ← hP]
    have h3 : linearFactor (s • z + z') = C s * linearFactor z + linearFactor z' := by
      simp only [linearFactor, Pi.add_apply, Pi.smul_apply, smul_eq_mul, C_add, C_mul]
      ring
    rw [h3, add_pow]
    simp only [fischerPairing, finsetSum_coeff, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    rw [show (C s * linearFactor z) ^ a * linearFactor z' ^ (m + n - a) * ((m + n).choose a : ℂ[X])
        = C (s ^ a * (m + n).choose a) * (linearFactor z ^ a * linearFactor z' ^ (m + n - a)) by
      simp only [C_mul, C_pow, map_natCast]; ring, coeff_C_mul]
    ring
  have h2 : ∑ a ∈ range (m + n + 1), C ((m + n).choose a
      * fischerPairing (m + n) (linearFactor z ^ a * linearFactor z' ^ (m + n - a)) P) * X ^ a
      = C ((m + n)! : ℂ) * (linearFactor ![w' ⬝ᵥ z, w' ⬝ᵥ z'] ^ n
        * linearFactor ![w ⬝ᵥ z, w ⬝ᵥ z'] ^ m) := by
    refine Polynomial.funext fun s => ?_
    have h3 := h1 s
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, linearFactor, eval_add,
      cons_val_zero, cons_val_one]
    rw [mul_comm ((w' ⬝ᵥ z * s + w' ⬝ᵥ z') ^ n), mul_comm (w ⬝ᵥ z) s, mul_comm (w' ⬝ᵥ z) s, ← h3]
    exact sum_congr rfl fun a _ => mul_comm _ _
  have h3 := congrArg (fun p : ℂ[X] => p.coeff m) h2
  simp only [finsetSum_coeff, coeff_C_mul_X_pow] at h3
  rw [coeff_C_mul, sum_ite_eq, ite_eq_left_iff.2 (fun h => absurd (mem_range.2 (by omega)) h),
    Nat.add_sub_cancel_left, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h3
  have h4 : ((m + n).choose m : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right m n)).ne'
  refine mul_left_cancel₀ h4 (h3.trans ?_)
  rw [← mul_assoc, ← mul_assoc, show ((m + n).choose m * m ! * n ! : ℂ) = ((m + n)! : ℂ) by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m n)
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hk)
  simp only [coeff_linearFactor_pow, cons_val_zero, cons_val_one]
  rw [Nat.choose_symm hk', Nat.sub_sub_self hk']

/-- The convolution of powers of `1 + X` on the sphere of `ℝ³` as a contraction. -/
private theorem diagonalPairing_pow_mul_pow {p q t : ℂ} (hpq : p * q = 1)
    (ht : 2 * t = p ^ 2 + q ^ 2) (m n : ℕ) :
    diagonalPairing (m + n) (bilinearFactor !![1, q; p, 1] ^ m * bilinearFactor !![1, p; q, 1] ^ n)
      = (m + n + 1)! * aeval t (zonalConv 1 ((1 + X) ^ m) ((1 + X) ^ n)) := by
  have e1 : !![1, q; p, 1] = vecMulVec ![1, p] ![1, q] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply, hpq]
  have e2 : !![1, p; q, 1] = vecMulVec ![1, q] ![1, p] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply, mul_comm q p, hpq]
  have h1 : bilinearFactor !![1, q; p, 1] ^ m * bilinearFactor !![1, p; q, 1] ^ n
      = (linearFactor ![1, p] ^ m * linearFactor ![1, q] ^ n).map C
        * C (linearFactor ![1, q] ^ m * linearFactor ![1, p] ^ n) := by
    rw [e1, e2, bilinearFactor_vecMulVec, bilinearFactor_vecMulVec]
    simp only [Polynomial.map_mul, Polynomial.map_pow, C_mul, C_pow]
    ring
  rw [h1, diagonalPairing_map_mul_C, fischerPairing_pow_mul_pow, zonalConv_pow_pow, map_sum,
    mul_sum, mul_sum]
  symm
  refine sum_subset_zero_on_sdiff (range_mono (by omega)) (fun k hk => ?_) fun k hk => ?_
  · simp only [mem_sdiff, mem_range] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega : n < k)]
    simp
  · rw [mem_range, Nat.lt_succ_iff, le_min_iff] at hk
    have h2 : (![1, p] ⬝ᵥ ![1, p]) * (![1, q] ⬝ᵥ ![1, q]) = 2 * (1 + t) := by
      simp only [dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one]
      linear_combination (p * q + 1) * hpq - ht
    have h3 : ![1, p] ⬝ᵥ ![1, q] = (2 : ℂ) := by
      simp only [dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one]
      linear_combination hpq
    have h4 : ![1, q] ⬝ᵥ ![1, p] = (2 : ℂ) := by rw [dotProduct_comm, h3]
    have h5 : ((m + n + 1)! : ℂ) ≠ 0 := by exact_mod_cast (m + n + 1).factorial_ne_zero
    have h6 : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    rw [h3, h4, zonalCoeff, mul_one, risingFactorial_two]
    simp only [risingFactorial_one, map_mul, map_pow, map_add, map_one, aeval_X, aeval_C,
      Complex.coe_algebraMap]
    push_cast
    have h8 : (2 : ℂ) ^ (m + n) = 2 ^ k * 2 ^ k * (2 ^ (m - k) * 2 ^ (n - k)) := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega
    have h9 : (![1, p] ⬝ᵥ ![1, p]) ^ k * (![1, q] ⬝ᵥ ![1, q]) ^ k = 2 ^ k * (1 + t) ^ k := by
      rw [← mul_pow, h2, mul_pow]
    rw [h8]
    field_simp
    linear_combination (-((n.choose k) * (m.choose k)) : ℂ) * h9

/-- Taking a factor `x - 1` out of one matrix. -/
private theorem diagonalPairing_step {M : ℕ} {G : ℂ[X][X]} (hG : G.natDegree ≤ M) (p q x : ℂ) :
    diagonalPairing (M + 1) (bilinearFactor !![x, q; p, x] * G)
      = diagonalPairing (M + 1) (bilinearFactor !![1, q; p, 1] * G)
        + (x - 1) * ((M + 2) * diagonalPairing M G) := by
  have h : bilinearFactor !![x, q; p, x]
      = bilinearFactor !![1, q; p, 1] + (x - 1) • bilinearFactor 1 := by
    simp only [bilinearFactor_eq, of_apply, cons_val_zero, cons_val_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne (zero_ne_one : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (one_ne_zero : (1 : Fin 2) ≠ 0)]
    module
  rw [h, add_mul, smul_mul_assoc, map_add, map_smul, diagonalPairing_bilinearFactor_one_mul hG,
    smul_eq_mul]

private theorem natDegree_prod_bilinearFactor_le (S : Multiset ℝ)
    (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ) :
    (S.map fun r => bilinearFactor (A r)).prod.natDegree ≤ S.card := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons r S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_comm]
    exact natDegree_mul_le_of_le (natDegree_bilinearFactor_le _) ih

/-- **The convolution on the sphere of `ℝ³` as a contraction**: for `f = ∏ (X + x)` and
`g = ∏ (X + y)` of degrees with the sum `M`, and `2t = p² + q²` with `p q = 1`, the contraction of
the matrices `[[x, q], [p, x]]` and `[[y, p], [q, y]]` is `(M+1)! (f ⋆ g)(t)`. -/
theorem diagonalPairing_eq_zonalConv {p q t : ℂ} (hpq : p * q = 1)
    (ht : 2 * t = p ^ 2 + q ^ 2) (x y : Multiset ℝ) :
    diagonalPairing (x.card + y.card)
        ((x.map fun r : ℝ => bilinearFactor !![(r : ℂ), q; p, r]).prod
          * (y.map fun r : ℝ => bilinearFactor !![(r : ℂ), p; q, r]).prod)
      = (x.card + y.card + 1)! * aeval t (zonalConv 1 (x.map fun r => X + C r).prod
          (y.map fun r => X + C r).prod) := by
  set A : ℂ[X][X] := bilinearFactor !![1, q; p, 1] with hA
  set B : ℂ[X][X] := bilinearFactor !![1, p; q, 1] with hB
  set F : Multiset ℝ → ℂ[X][X] := fun x =>
    (x.map fun r : ℝ => bilinearFactor !![(r : ℂ), q; p, r]).prod with hF
  set G : Multiset ℝ → ℂ[X][X] := fun y =>
    (y.map fun r : ℝ => bilinearFactor !![(r : ℂ), p; q, r]).prod with hG
  set f : Multiset ℝ → ℝ[X] := fun x => (x.map fun r => X + C r).prod with hf
  have hdeg : ∀ (x y : Multiset ℝ) (m n : ℕ),
      (F x * G y * (A ^ m * B ^ n)).natDegree ≤ x.card + y.card + (m + n) := fun x y m n =>
    natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_prod_bilinearFactor_le x _)
      (natDegree_prod_bilinearFactor_le y _)) (natDegree_mul_le_of_le
      (by simpa using natDegree_pow_le_of_le m (natDegree_bilinearFactor_le _))
      (by simpa using natDegree_pow_le_of_le n (natDegree_bilinearFactor_le _)))
  have hlin : ∀ (r : ℝ) (h : ℝ[X]), (X + C r) * h = (1 + X) * h + (r - 1) • h := fun r h => by
    rw [smul_eq_C_mul, C_sub, C_1]
    ring
  have key : ∀ (x y : Multiset ℝ) (m n : ℕ),
      diagonalPairing (x.card + y.card + (m + n)) (F x * G y * (A ^ m * B ^ n))
        = (x.card + y.card + (m + n) + 1)!
          * aeval t (zonalConv 1 (f x * (1 + X) ^ m) (f y * (1 + X) ^ n)) := by
    intro x
    induction x using Multiset.induction_on with
    | empty =>
      intro y
      induction y using Multiset.induction_on with
      | empty =>
        intro m n
        simpa [hF, hG, hf] using diagonalPairing_pow_mul_pow hpq ht m n
      | cons r y ih =>
        intro m n
        have h1 := ih m (n + 1)
        have h2 := ih m n
        have h3 := diagonalPairing_step (hdeg 0 y m n) q p r
        have e1 : F 0 * G (r ::ₘ y) * (A ^ m * B ^ n)
            = bilinearFactor !![(r : ℂ), p; q, r] * (F 0 * G y * (A ^ m * B ^ n)) := by
          simp only [hG, Multiset.map_cons, Multiset.prod_cons]
          ring
        have e2 : B * (F 0 * G y * (A ^ m * B ^ n)) = F 0 * G y * (A ^ m * B ^ (n + 1)) := by ring
        have e3 : f (r ::ₘ y) * (1 + X) ^ n
            = f y * (1 + X) ^ (n + 1) + (r - 1) • (f y * (1 + X) ^ n) := by
          simp only [hf, Multiset.map_cons, Multiset.prod_cons]
          rw [mul_assoc, hlin]
          ring
        have e4 : Multiset.card (0 : Multiset ℝ) + (r ::ₘ y).card + (m + n)
            = Multiset.card (0 : Multiset ℝ) + y.card + (m + n) + 1 := by
          rw [Multiset.card_cons]; ring
        have e5 : Multiset.card (0 : Multiset ℝ) + y.card + (m + (n + 1))
            = Multiset.card (0 : Multiset ℝ) + y.card + (m + n) + 1 := by ring
        rw [e5] at h1
        rw [e1, e3, e4, h3, ← hB, e2, h1, h2, map_add, map_smul, map_add, map_smul,
          Nat.factorial_succ (_ + 1), Complex.real_smul]
        push_cast
        ring
    | cons r x ih =>
      intro y m n
      have h1 := ih y (m + 1) n
      have h2 := ih y m n
      have h3 := diagonalPairing_step (hdeg x y m n) p q r
      have e1 : F (r ::ₘ x) * G y * (A ^ m * B ^ n)
          = bilinearFactor !![(r : ℂ), q; p, r] * (F x * G y * (A ^ m * B ^ n)) := by
        simp only [hF, Multiset.map_cons, Multiset.prod_cons]
        ring
      have e2 : A * (F x * G y * (A ^ m * B ^ n)) = F x * G y * (A ^ (m + 1) * B ^ n) := by ring
      have e3 : f (r ::ₘ x) * (1 + X) ^ m
          = f x * (1 + X) ^ (m + 1) + (r - 1) • (f x * (1 + X) ^ m) := by
        simp only [hf, Multiset.map_cons, Multiset.prod_cons]
        rw [mul_assoc, hlin]
        ring
      have e4 : (r ::ₘ x).card + y.card + (m + n) = x.card + y.card + (m + n) + 1 := by
        rw [Multiset.card_cons]; ring
      have e5 : x.card + y.card + (m + 1 + n) = x.card + y.card + (m + n) + 1 := by ring
      rw [e5] at h1
      rw [e1, e3, e4, h3, ← hA, e2, h1, h2, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, map_add, map_smul, Nat.factorial_succ (_ + 1), Complex.real_smul]
      push_cast
      ring
  simpa using key x y 0 0

/-- **The convolution on the sphere of `ℝ³` keeps the zeros on `(-∞, -1]`**: for products
`f = ∏ (X + x)` and `g = ∏ (X + y)` with all `x, y ≥ 1`, the polynomial `f ⋆ g` has no complex
zero outside `(-∞, -1]`. -/
theorem aeval_zonalConv_one_ne_zero {x y : Multiset ℝ} (hx : ∀ r ∈ x, 1 ≤ r) (hy : ∀ r ∈ y, 1 ≤ r)
    {t : ℂ} (ht : ¬(t.im = 0 ∧ t.re ≤ -1)) :
    aeval t (zonalConv 1 (x.map fun r => X + C r).prod (y.map fun r => X + C r).prod) ≠ 0 := by
  obtain ⟨p, hp, h2t⟩ := exists_half_sq_add_inv_sq ht
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  have hpq : p * p⁻¹ = 1 := mul_inv_cancel₀ hp0
  have hq : 0 < p⁻¹.re := by
    rw [Complex.inv_re]
    exact div_pos hp (Complex.normSq_pos.2 hp0)
  have h := diagonalPairing_prod_ne_zero
    (S := (x.map fun r : ℝ => !![(r : ℂ), p⁻¹; p, r]) + y.map fun r : ℝ => !![(r : ℂ), p; p⁻¹, r])
    (by
      intro A hA v hv0 hv
      rcases Multiset.mem_add.1 hA with h | h
      · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 h
        exact halfForm_mulVec_pos hpq hp (hx r hr) hv0 hv
      · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 h
        exact halfForm_mulVec_pos (by rw [mul_comm, hpq]) hq (hy r hr) hv0 hv)
  rw [Multiset.map_add, Multiset.prod_add, Multiset.map_map, Multiset.map_map, Multiset.card_add,
    Multiset.card_map, Multiset.card_map] at h
  simp only [Function.comp_def] at h
  rw [diagonalPairing_eq_zonalConv hpq h2t] at h
  exact right_ne_zero_of_mul h

/-- **The convolution on the sphere of `ℝ³` preserves the polynomials with real zeros at most
`-1`.** -/
theorem ZerosLeNegOne.zonalConv_one {f g : ℝ[X]} (hf : ZerosLeNegOne f) (hg : ZerosLeNegOne g) :
    ZerosLeNegOne (zonalConv 1 f g) :=
  zonalConv_of_prod one_pos (fun _ _ hx hy _ ht => aeval_zonalConv_one_ne_zero hx hy ht) hf hg

end PhysicsMath.Mathematics
