module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.LinearCombination
public import PhysicsMath.Mathematics.CyclicSums

/-!
# Determinants of cyclic tridiagonal matrices

A cyclic tridiagonal matrix on `N ≥ 3` sites has the entries `d i` at `(i, i)`, `α i` at
`(i, i + 1)` and `β i` at `(i + 1, i)`, with indices modulo `N`. In the Leibniz formula only the
two shifts go around the cycle; every other permutation uses each bond equally often in both
directions. So `det - (-1)^(N-1) (∏ α + ∏ β)` depends only on `d` and on the products `α i β i`.

Pure mathematics; no physical assumption is used.

## Main definitions
- `cyclicTridiagonal d α β`

## Main results
- `cyclicTridiagonal_mulVec`
- `det_cyclicTridiagonal_sub`: **the determinants of two such matrices with the same diagonal and
  the same products `α i β i`**
- `det_cyclicTridiagonal_upper`, `det_cyclicTridiagonal_lower`: cyclic bidiagonal matrices
- `det_cyclicTridiagonal_of_factor`, `det_cyclicTridiagonal_of_factor'`: products of two cyclic
  bidiagonal matrices
-/

@[expose] public section

open Equiv Finset

namespace PhysicsMath.Mathematics

variable {N : ℕ} {R : Type*} [CommRing R]

/-- The cyclic tridiagonal matrix with the diagonal `d`, the entries `α i` at `(i, i + 1)` and
`β i` at `(i + 1, i)`. -/
def cyclicTridiagonal (d α β : ZMod N → R) : Matrix (ZMod N) (ZMod N) R := .of fun i j =>
  if j = i then d i else if j = i + 1 then α i else if i = j + 1 then β j else 0

theorem cyclicTridiagonal_apply (d α β : ZMod N → R) (i j : ZMod N) : cyclicTridiagonal d α β i j
    = if j = i then d i else if j = i + 1 then α i else if i = j + 1 then β j else 0 := rfl

/-- Adding a number to the diagonal. -/
theorem scalar_add_cyclicTridiagonal [DecidableEq (ZMod N)] [Fintype (ZMod N)] (x : R)
    (d α β : ZMod N → R) :
    Matrix.scalar (ZMod N) x + cyclicTridiagonal d α β
      = cyclicTridiagonal (fun i => x + d i) α β := by
  ext i j
  rw [Matrix.add_apply, Matrix.scalar_apply, Matrix.diagonal_apply, cyclicTridiagonal_apply,
    cyclicTridiagonal_apply]
  rcases eq_or_ne j i with rfl | h
  · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right h.symm, ite_eq_right h, ite_eq_right h, zero_add]

theorem smul_cyclicTridiagonal (r : R) (d α β : ZMod N → R) :
    r • cyclicTridiagonal d α β
      = cyclicTridiagonal (fun i => r * d i) (fun i => r * α i) fun i => r * β i := by
  ext i j
  simp only [Matrix.smul_apply, cyclicTridiagonal_apply, smul_eq_mul, mul_ite, mul_zero]

/-- For `N ≥ 3` the sites `i`, `i + 1` and `i + 2` are different. -/
theorem cyclic_add_one_ne (hN : 3 ≤ N) (i : ZMod N) : i + 1 ≠ i := fun h => by
  have h1 : ((1 : ℕ) : ZMod N) = 0 := by
    push_cast
    linear_combination h
  have := Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff _ _).1 h1)
  omega

theorem cyclic_add_two_ne (hN : 3 ≤ N) (i : ZMod N) : i + 1 + 1 ≠ i := fun h => by
  have h2 : ((2 : ℕ) : ZMod N) = 0 := by
    push_cast
    linear_combination h
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff _ _).1 h2)
  omega

section entries

variable (hN : 3 ≤ N) (d α β : ZMod N → R) (i : ZMod N)

theorem cyclicTridiagonal_self : cyclicTridiagonal d α β i i = d i := by
  rw [cyclicTridiagonal_apply, ite_eq_left rfl]

include hN

theorem cyclicTridiagonal_add_one : cyclicTridiagonal d α β i (i + 1) = α i := by
  rw [cyclicTridiagonal_apply, ite_eq_right (cyclic_add_one_ne hN i), ite_eq_left rfl]

theorem cyclicTridiagonal_add_one_left : cyclicTridiagonal d α β (i + 1) i = β i := by
  rw [cyclicTridiagonal_apply, ite_eq_right (cyclic_add_one_ne hN i).symm,
    ite_eq_right (cyclic_add_two_ne hN i).symm, ite_eq_left rfl]

omit hN in
theorem cyclicTridiagonal_eq_zero {i j : ZMod N} (h1 : j ≠ i) (h2 : j ≠ i + 1) (h3 : i ≠ j + 1) :
    cyclicTridiagonal d α β i j = 0 := by
  rw [cyclicTridiagonal_apply, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

/-- The transposed matrix. -/
theorem cyclicTridiagonal_swap (j : ZMod N) :
    cyclicTridiagonal d α β j i = cyclicTridiagonal d β α i j := by
  rw [cyclicTridiagonal_apply, cyclicTridiagonal_apply]
  by_cases h1 : j = i
  · rw [h1, ite_eq_left rfl, ite_eq_left rfl]
  rw [ite_eq_right h1, ite_eq_right (Ne.symm h1)]
  by_cases h2 : j = i + 1
  · have h3 : i ≠ j + 1 := fun h => cyclic_add_two_ne hN i (by rw [← h2, ← h])
    rw [ite_eq_left h2, ite_eq_right h3, ite_eq_left h2]
  · rw [ite_eq_right h2, ite_eq_right h2]

/-- The matrix acts on a vector through the values at a site and its two neighbours. -/
theorem cyclicTridiagonal_mulVec [NeZero N] (v : ZMod N → R) :
    (cyclicTridiagonal d α β).mulVec v (i + 1)
      = β i * v i + d (i + 1) * v (i + 1) + α (i + 1) * v (i + 1 + 1) := by
  have h1 := cyclic_add_one_ne hN i
  have h2 := cyclic_add_two_ne hN i
  have h3 := cyclic_add_one_ne hN (i + 1)
  rw [Matrix.mulVec, dotProduct, ← sum_subset (subset_univ {i, i + 1, i + 1 + 1})
    fun j _ hj => ?_]
  · rw [sum_insert (by simp [h1.symm, h2.symm]), sum_insert (by simp [h3.symm]), sum_singleton,
      cyclicTridiagonal_add_one_left hN, cyclicTridiagonal_self, cyclicTridiagonal_add_one hN]
    ring
  · simp only [mem_insert, mem_singleton, not_or] at hj
    rw [cyclicTridiagonal_eq_zero d α β hj.2.1 hj.2.2 fun h => hj.1 (add_right_cancel h).symm,
      zero_mul]

/-- The sum of a column. -/
theorem sum_cyclicTridiagonal_col [NeZero N] :
    ∑ j, cyclicTridiagonal d α β j (i + 1) = α i + d (i + 1) + β (i + 1) := by
  have h := cyclicTridiagonal_mulVec hN d β α i fun _ => 1
  rw [Matrix.mulVec, dotProduct] at h
  simp only [mul_one] at h
  rw [← h]
  exact sum_congr rfl fun j _ => cyclicTridiagonal_swap hN d α β (i + 1) j

end entries

section permutations

variable [NeZero N]

/-- A permutation that only makes steps to neighbours and moves `i` to `i + 1`, but not `i + 1` to
`i`, is the shift. -/
private theorem eq_shift (hN : 3 ≤ N) {σ : Perm (ZMod N)}
    (hσ : ∀ i, σ i = i ∨ σ i = i + 1 ∨ i = σ i + 1) {i₀ : ZMod N} (h1 : σ i₀ = i₀ + 1)
    (h2 : σ (i₀ + 1) ≠ i₀) (i : ZMod N) : σ i = i + 1 :=
  (forall_of_cyclic_step (P := fun i => σ i = i + 1 ∧ σ (i + 1) ≠ i) ⟨h1, h2⟩ (fun i hi => by
    have h3 : σ (i + 1) = i + 1 + 1 := by
      rcases hσ (i + 1) with h | h | h
      · exact absurd (σ.injective (h.trans hi.1.symm)) (cyclic_add_one_ne hN i)
      · exact h
      · exact absurd (add_right_cancel h).symm hi.2
    refine ⟨h3, fun h => ?_⟩
    exact cyclic_add_two_ne hN i (σ.injective (h.trans hi.1.symm))) i).1

/-- The same for the shift in the other direction. -/
private theorem eq_shift_back (hN : 3 ≤ N) {σ : Perm (ZMod N)}
    (hσ : ∀ i, σ i = i ∨ σ i = i + 1 ∨ i = σ i + 1) {i₀ : ZMod N} (h1 : σ (i₀ + 1) = i₀)
    (h2 : σ i₀ ≠ i₀ + 1) (i : ZMod N) : σ (i + 1) = i :=
  (forall_of_cyclic_step_back (P := fun i => σ (i + 1) = i ∧ σ i ≠ i + 1) ⟨h1, h2⟩ (fun i hi => by
    have h3 : σ (i + 1) = i := by
      rcases hσ (i + 1) with h | h | h
      · exact absurd (σ.injective (h.trans hi.1.symm)).symm (cyclic_add_one_ne hN (i + 1))
      · exact absurd h hi.2
      · exact (add_right_cancel h).symm
    refine ⟨h3, fun h => ?_⟩
    exact cyclic_add_two_ne hN i (σ.injective (h.trans hi.1.symm)).symm) i).1

/-- The term of every other permutation depends only on the products `α i β i`. -/
private theorem prod_entries_eq (hN : 3 ≤ N) {d α β α' β' : ZMod N → R}
    (h : ∀ i, α i * β i = α' i * β' i) {σ : Perm (ZMod N)} (h1 : ¬∀ i, σ i = i + 1)
    (h2 : ¬∀ i, σ (i + 1) = i) :
    ∏ i, cyclicTridiagonal d α β (σ i) i = ∏ i, cyclicTridiagonal d α' β' (σ i) i := by
  by_cases hσ : ∀ i, σ i = i ∨ σ i = i + 1 ∨ i = σ i + 1
  · have hiff : ∀ i, σ i = i + 1 ↔ σ (i + 1) = i := fun i => by
      constructor
      · exact fun h3 => by_contra fun h4 => h1 (eq_shift hN hσ h3 h4)
      · exact fun h3 => by_contra fun h4 => h2 (eq_shift_back hN hσ h3 h4)
    have key : ∀ α β : ZMod N → R, ∏ i, cyclicTridiagonal d α β (σ i) i
        = (∏ i, if σ i = i then d i else 1) * ∏ i, if σ i = i + 1 then α i * β i else 1 := by
      intro α β
      have e1 : ∀ i, cyclicTridiagonal d α β (σ (i + 1)) (i + 1)
          = (if σ (i + 1) = i + 1 then d (i + 1) else 1)
            * ((if σ (i + 1) = i + 1 + 1 then β (i + 1) else 1)
            * if σ i = i + 1 then α i else 1) := fun i => by
        have n1 := cyclic_add_one_ne hN i
        have n2 := cyclic_add_two_ne hN i
        have n3 := cyclic_add_one_ne hN (i + 1)
        rcases hσ (i + 1) with h3 | h3 | h3
        · rw [if_congr (hiff i) rfl rfl, h3, cyclicTridiagonal_self, ite_eq_left rfl,
            ite_eq_right n3.symm, ite_eq_right n1, one_mul, mul_one]
        · rw [if_congr (hiff i) rfl rfl, h3, cyclicTridiagonal_add_one_left hN, ite_eq_right n3,
            ite_eq_left rfl, ite_eq_right n2, one_mul, mul_one]
        · have h4 := (add_right_cancel h3).symm
          rw [if_congr (hiff i) rfl rfl, h4, cyclicTridiagonal_add_one hN, ite_eq_right n1.symm,
            ite_eq_right n2.symm, ite_eq_left rfl, one_mul, one_mul]
      rw [← prod_cyclic_succ, prod_congr rfl fun i _ => e1 i, prod_mul_distrib, prod_mul_distrib,
        prod_cyclic_succ fun i => if σ i = i then d i else 1,
        prod_cyclic_succ fun i => if σ i = i + 1 then β i else 1, ← prod_mul_distrib]
      congr 1
      refine prod_congr rfl fun i _ => ?_
      split_ifs
      · exact mul_comm _ _
      · exact one_mul _
    rw [key, key]
    simp only [h]
  · push Not at hσ
    obtain ⟨i, h3, h4, h5⟩ := hσ
    have h6 : ∀ α β : ZMod N → R, ∏ i, cyclicTridiagonal d α β (σ i) i = 0 := fun α β =>
      prod_eq_zero (f := fun i => cyclicTridiagonal d α β (σ i) i) (mem_univ i)
        (cyclicTridiagonal_eq_zero d α β (Ne.symm h3) h5 h4)
    rw [h6, h6]

/-- The sign of the shift by one site. -/
theorem sign_cyclic_shift : Perm.sign (Equiv.addRight (1 : ZMod N)) = (-1) ^ (N - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  rw [← sign_finRotate]
  congr 1
  exact Equiv.ext fun i => (finRotate_apply i).symm

/-- **Two cyclic tridiagonal matrices with the same diagonal and the same products `α i β i`**
have determinants that differ only by the two terms that go around the cycle. -/
theorem det_cyclicTridiagonal_sub (hN : 3 ≤ N) {d α β α' β' : ZMod N → R}
    (h : ∀ i, α i * β i = α' i * β' i) :
    (cyclicTridiagonal d α β).det - (-1) ^ (N - 1) * (∏ i, α i + ∏ i, β i)
      = (cyclicTridiagonal d α' β').det - (-1) ^ (N - 1) * (∏ i, α' i + ∏ i, β' i) := by
  set s : Perm (ZMod N) := Equiv.addRight (1 : ZMod N) with hs
  have hsi : ∀ i, s i = i + 1 := fun i => rfl
  have hsi' : ∀ i, s⁻¹ (i + 1) = i := fun i => s.symm_apply_apply i
  have hne : s ≠ s⁻¹ := fun h0 => by
    have h1 := hsi' 0
    rw [← h0, hsi] at h1
    exact cyclic_add_two_ne hN 0 h1
  have key : ∀ α β : ZMod N → R, (cyclicTridiagonal d α β).det
      = (-1) ^ (N - 1) * (∏ i, α i + ∏ i, β i)
        + ∑ σ ∈ univ \ {s, s⁻¹}, ((Perm.sign σ : ℤ) : R)
          * ∏ i, cyclicTridiagonal d α β (σ i) i := fun α β => by
    rw [Matrix.det_apply', ← sum_sdiff (subset_univ {s, s⁻¹}), sum_pair hne, Perm.sign_inv,
      hs, sign_cyclic_shift, ← hs, ← prod_cyclic_succ fun i =>
        cyclicTridiagonal d α β (s⁻¹ i) i, add_comm]
    simp only [hsi, hsi', cyclicTridiagonal_add_one hN, cyclicTridiagonal_add_one_left hN]
    push_cast
    ring
  rw [key, key, add_sub_cancel_left, add_sub_cancel_left]
  refine sum_congr rfl fun σ hσ => ?_
  simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, not_or, true_and] at hσ
  rw [prod_entries_eq hN h (fun h1 => hσ.1 (Equiv.ext fun i => by rw [h1, hsi])) fun h1 =>
    hσ.2 (Equiv.ext fun i => ?_)]
  rw [← sub_add_cancel i 1, h1, hsi']

theorem neg_one_pow_mul_prod_neg (hN : 3 ≤ N) (α : ZMod N → R) :
    (-1) ^ (N - 1) * ∏ i, -α i = -∏ i, α i := by
  rw [prod_neg, card_univ, ZMod.card, ← mul_assoc, ← pow_add]
  have : N - 1 + N = 2 * (N - 1) + 1 := by omega
  rw [this, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]

/-- The determinant of a cyclic matrix with entries only on the diagonal and above it. -/
theorem det_cyclicTridiagonal_upper (hN : 3 ≤ N) (d α : ZMod N → R) :
    (cyclicTridiagonal d (fun i => -α i) 0).det = ∏ i, d i - ∏ i, α i := by
  have h0 : cyclicTridiagonal d 0 0 = Matrix.diagonal d := by
    ext i j
    rw [cyclicTridiagonal_apply, Matrix.diagonal_apply]
    by_cases h : j = i
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      simp
  have h1 := det_cyclicTridiagonal_sub hN (d := d) (α := fun i => -α i) (β := 0) (α' := 0)
    (β' := 0) fun i => by simp
  have h2 : ∏ i : ZMod N, (0 : ZMod N → R) i = 0 := prod_eq_zero (mem_univ 0) rfl
  rw [h2, h0, Matrix.det_diagonal, add_zero, add_zero, mul_zero, sub_zero,
    neg_one_pow_mul_prod_neg hN] at h1
  rw [← h1]
  ring

/-- The determinant of a cyclic matrix with entries only on the diagonal and below it. -/
theorem det_cyclicTridiagonal_lower (hN : 3 ≤ N) (d β : ZMod N → R) :
    (cyclicTridiagonal d 0 fun i => -β i).det = ∏ i, d i - ∏ i, β i := by
  have h1 := det_cyclicTridiagonal_sub hN (d := d) (α := 0) (β := fun i => -β i)
    (α' := fun i => -β i) (β' := 0) fun i => by simp
  have h2 : ∏ i : ZMod N, (0 : ZMod N → R) i = 0 := prod_eq_zero (mem_univ 0) rfl
  rw [h2, add_zero, zero_add] at h1
  rw [sub_left_inj.1 h1, det_cyclicTridiagonal_upper hN]

/-- **The determinant of a product of two cyclic bidiagonal matrices**, one with the diagonal `1`
and the entries `-γ i` at `(i, i + 1)`, the other with the diagonal `X` and the entries `-c i` at
`(i + 1, i)`. -/
theorem det_cyclicTridiagonal_of_factor (hN : 3 ≤ N) (X γ c : ZMod N → R) :
    (cyclicTridiagonal (fun i => X i + γ i * c i) (fun i => -(γ i * X (i + 1)))
      fun i => -c i).det = (1 - ∏ i, γ i) * (∏ i, X i - ∏ i, c i) := by
  have h1 : cyclicTridiagonal (fun i => X i + γ i * c i) (fun i => -(γ i * X (i + 1)))
      (fun i => -c i) = cyclicTridiagonal (fun _ => 1) (fun i => -γ i) 0
        * cyclicTridiagonal X 0 fun i => -c i := by
    ext i j
    have h2 := cyclicTridiagonal_mulVec hN (fun _ => 1) (fun i => -γ i) 0 (i - 1)
      fun k => cyclicTridiagonal X 0 (fun i => -c i) k j
    rw [sub_add_cancel, Pi.zero_apply, zero_mul, zero_add, one_mul] at h2
    rw [Matrix.mul_apply']
    refine Eq.trans ?_ h2.symm
    have n1 := cyclic_add_one_ne hN j
    have n2 := cyclic_add_two_ne hN j
    simp only [cyclicTridiagonal_apply, Pi.zero_apply]
    by_cases e1 : j = i
    · subst e1
      simp [n1.symm, n2.symm]
    by_cases e2 : j = i + 1
    · subst e2
      simp [cyclic_add_one_ne hN i]
    by_cases e3 : i = j + 1
    · subst e3
      have n3 : (1 : ZMod N) ≠ 0 := fun h => n1 (by rw [h, add_zero])
      simp [n1.symm, n2.symm, n3]
    · simp [e1, e2, e3, Ne.symm e1]
  rw [h1, Matrix.det_mul, det_cyclicTridiagonal_upper hN, det_cyclicTridiagonal_lower hN,
    prod_const_one]

omit [NeZero N] in
/-- The reflection `i ↦ -i` of a cyclic tridiagonal matrix. -/
theorem cyclicTridiagonal_neg (hN : 3 ≤ N) (d α β : ZMod N → R) (i j : ZMod N) :
    cyclicTridiagonal d α β (-i) (-j)
      = cyclicTridiagonal (fun i => d (-i)) (fun i => β (-i - 1)) (fun i => α (-i - 1)) i j := by
  rw [cyclicTridiagonal_apply, cyclicTridiagonal_apply]
  by_cases h1 : j = i
  · rw [ite_eq_left h1, ite_eq_left (congrArg _ h1)]
  rw [ite_eq_right h1, ite_eq_right fun h => h1 (neg_injective h)]
  by_cases h2 : j = i + 1
  · have h3 : -j ≠ -i + 1 := fun h => cyclic_add_two_ne hN i (by rw [← h2]; linear_combination -h)
    rw [ite_eq_left h2, ite_eq_right h3, ite_eq_left (by rw [h2]; ring), h2, neg_add']
  rw [ite_eq_right h2]
  by_cases h3 : i = j + 1
  · rw [ite_eq_left h3, ite_eq_left (by rw [h3]; ring), h3, neg_add']
  · rw [ite_eq_right h3, ite_eq_right fun h => h3 (by linear_combination h),
      ite_eq_right fun h => h2 (by linear_combination h)]

/-- The determinant of the product in the other order, with the entries `-γ i` at `(i + 1, i)` and
`-c i` at `(i, i + 1)`. -/
theorem det_cyclicTridiagonal_of_factor' (hN : 3 ≤ N) (X γ c : ZMod N → R) :
    (cyclicTridiagonal (fun i => X i + γ (i - 1) * c (i - 1)) (fun i => -c i)
      fun i => -(γ i * X i)).det = (1 - ∏ i, γ i) * (∏ i, X i - ∏ i, c i) := by
  have h := det_cyclicTridiagonal_of_factor hN (fun i => X (-i)) (fun i => γ (-i - 1))
    fun i => c (-i - 1)
  have hp : ∀ f : ZMod N → R, ∏ i, f (-i - 1) = ∏ i, f i := fun f =>
    Equiv.prod_comp ((Equiv.neg (ZMod N)).trans (Equiv.subRight 1)) f
  have hX : ∏ i, X (-i) = ∏ i, X i := Equiv.prod_comp (Equiv.neg (ZMod N)) X
  rw [hp, hp, hX] at h
  rw [← h, ← Matrix.det_submatrix_equiv_self (Equiv.neg (ZMod N))]
  congr 1
  ext i j
  rw [Matrix.submatrix_apply, Equiv.neg_apply, cyclicTridiagonal_neg hN]
  simp only [neg_add']

end permutations

end PhysicsMath.Mathematics
