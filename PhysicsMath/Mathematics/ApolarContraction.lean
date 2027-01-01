module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import PhysicsMath.Mathematics.PolarDerivative

/-!
# A contraction of products of bilinear forms that does not vanish

For a product `F(Y, X)` of `M` bilinear forms `(Y, 1) A (X, 1)ᵀ` let
`Λ F = ∑ a! (M - a)! [Yᵃ Xᵃ] F`. This is the full contraction of `F` with the invariant form of
`ℂ²`, or the integral of `∏ ψ† A ψ` over the unit vectors `ψ` of `ℂ²` up to a factor. If each
matrix `A` maps the closed right half-plane (with the point at infinity) into the open half-plane,
then `Λ F ≠ 0`.

The proof starts with matrices of rank one, for which `Λ F` is Grace's apolar pairing of two
polynomials and Laguerre's theorem applies. Then it replaces them one at a time: `Λ F` is the
trace of `A` times a matrix that maps the closed half-plane to itself. Pure mathematics; no
physical assumption is used.

## Main definitions
- `linearFactor w`, `bilinearFactor A`: the forms as polynomials in one and in two variables
- `fischerPairing M q p`: the pairing `∑ a! (M - a)! qₐ pₐ`
- `diagonalPairing M F`: the contraction `Λ`

## Main results
- `fischerPairing_linearFactor_mul`: a linear factor acts as a polar derivative
- `fischerPairing_prod_ne_zero`: **Grace's theorem** for the half-plane
- `trace_mul_ne_zero_of_halfForm`: maps of the closed into the open half-plane have a trace
- `diagonalPairing_prod_ne_zero`: **the contraction does not vanish**

## References
- J. H. Grace, *The zeros of a polynomial*, Proc. Cambridge Philos. Soc. **11**, 352 (1902)
- I. D'Ambrosio, *Partition function zeros of ferromagnetic classical rotors with any number of
  components are purely imaginary*, preprint (December 2026, version 2), Section 7 (the
  contraction, and a theorem of this kind for spheres of every dimension),
  https://hexagonmath.org/abs/2612.05780v2
-/

@[expose] public section

open Polynomial Matrix Finset
open scoped Nat

namespace PhysicsMath.Mathematics

/-- The linear form `w₀ X + w₁`. -/
noncomputable def linearFactor (w : Fin 2 → ℂ) : ℂ[X] := C (w 0) * X + C (w 1)

theorem natDegree_linearFactor_le (w : Fin 2 → ℂ) : (linearFactor w).natDegree ≤ 1 :=
  natDegree_linear_le

theorem natDegree_prod_linearFactor_le (W : Multiset (Fin 2 → ℂ)) :
    (W.map linearFactor).prod.natDegree ≤ W.card := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons w W ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_comm]
    exact natDegree_mul_le_of_le (natDegree_linearFactor_le w) ih

/-- A product of linear forms with `Re (w₀ w₁*) > 0` has no zero in the closed half-plane. -/
theorem isRightStable_prod_linearFactor {W : Multiset (Fin 2 → ℂ)}
    (hW : ∀ w ∈ W, 0 < halfForm w) : IsRightStable W.card (W.map linearFactor).prod := by
  have h0 : ∀ w ∈ W, w 0 ≠ 0 := fun w hw h => by
    have := hW w hw
    simp [halfForm_eq, h] at this
  have h1 : ∀ w ∈ W, (linearFactor w).natDegree = 1 := fun w hw => natDegree_linear (h0 w hw)
  refine ⟨?_, fun v hv h => ?_⟩
  · rw [natDegree_multiset_prod, Multiset.map_map]
    · simp only [Function.comp_def]
      rw [Multiset.map_congr rfl h1]
      simp
    · intro h
      obtain ⟨w, hw, h2⟩ := Multiset.mem_map.1 h
      simpa [h2] using h1 w hw
  · rw [eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff] at h
    obtain ⟨w, hw, h1⟩ := Multiset.mem_map.1 h
    refine dotProduct_ne_zero_of_halfForm (v := ![v, 1]) (hW w hw) (by simpa [halfForm_eq])
      (by simp) ?_
    simpa [linearFactor, dotProduct, Fin.sum_univ_two] using h1

/-! ## The pairing of two polynomials -/

/-- The pairing `∑ a! (M - a)! qₐ pₐ` of polynomials of degree at most `M`. -/
noncomputable def fischerPairing (M : ℕ) (q p : ℂ[X]) : ℂ :=
  ∑ a ∈ range (M + 1), (a ! * (M - a)! : ℂ) * (q.coeff a * p.coeff a)

/-- A linear factor of the first polynomial acts on the second one as a polar derivative. -/
theorem fischerPairing_linearFactor_mul {M : ℕ} (z : Fin 2 → ℂ) {q : ℂ[X]}
    (hq : q.natDegree ≤ M) (p : ℂ[X]) :
    fischerPairing (M + 1) (linearFactor z * q) p
      = fischerPairing M q (polarDerivative (M + 1) z p) := by
  have h1 : ∀ a, (linearFactor z * q).coeff a = z 0 * (X * q).coeff a + z 1 * q.coeff a := by
    intro a
    rw [linearFactor, add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_C_mul]
  have h2 : q.coeff (M + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  simp only [fischerPairing, h1, add_mul, mul_add, sum_add_distrib]
  rw [sum_range_succ', sum_range_succ (fun a => _ * (z 1 * q.coeff a * p.coeff a)), h2,
    coeff_X_mul_zero]
  simp only [mul_zero, zero_mul, add_zero, ← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  have ha' : a ≤ M := Nat.lt_succ_iff.1 (mem_range.1 ha)
  rw [coeff_X_mul, coeff_polarDerivative, show M + 1 - (a + 1) = M - a by omega,
    show M + 1 - a = M - a + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  push_cast [Nat.cast_sub ha']
  ring

/-- **Grace's theorem** for the closed right half-plane: the pairing of `∏ (z₀ X + z₁)`, with all
`z` in the half-plane, and a polynomial without a zero there is not zero. -/
theorem fischerPairing_prod_ne_zero {Z : Multiset (Fin 2 → ℂ)}
    (hZ : ∀ z ∈ Z, 0 ≤ halfForm z ∧ z ≠ 0) {p : ℂ[X]} (hp : IsRightStable Z.card p) :
    fischerPairing Z.card (Z.map linearFactor).prod p ≠ 0 := by
  induction Z using Multiset.induction_on generalizing p with
  | empty =>
    obtain ⟨-, h⟩ := hp
    simpa [fischerPairing, coeff_zero_eq_eval_zero] using h 0 le_rfl
  | cons z Z ih =>
    obtain ⟨h1, h2⟩ := hZ z (Multiset.mem_cons_self z Z)
    rw [Multiset.card_cons] at hp ⊢
    rw [Multiset.map_cons, Multiset.prod_cons,
      fischerPairing_linearFactor_mul z (natDegree_prod_linearFactor_le Z)]
    exact ih (fun w hw => hZ w (Multiset.mem_cons_of_mem hw)) (hp.polarDerivative h1 h2)

/-! ## The contraction in two variables -/

/-- The contraction `∑ a! (M - a)! [Yᵃ Xᵃ] F` of a polynomial of degree at most `M` in each of its
two variables. The outer variable is `Y`. -/
noncomputable def diagonalPairing (M : ℕ) : ℂ[X][X] →ₗ[ℂ] ℂ where
  toFun F := ∑ a ∈ range (M + 1), (a ! * (M - a)! : ℂ) * (F.coeff a).coeff a
  map_add' F G := by simp only [coeff_add, mul_add, sum_add_distrib]
  map_smul' c F := by
    simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply]
    exact sum_congr rfl fun a _ => by ring

theorem diagonalPairing_map_mul_C (M : ℕ) (q p : ℂ[X]) :
    diagonalPairing M (q.map C * C p) = fischerPairing M q p := by
  simp only [diagonalPairing, LinearMap.coe_mk, AddHom.coe_mk, fischerPairing, coeff_mul_C,
    coeff_map, coeff_C_mul]

/-- The bilinear form `(Y, 1) A (X, 1)ᵀ`. -/
noncomputable def bilinearFactor (A : Matrix (Fin 2) (Fin 2) ℂ) : ℂ[X][X] :=
  X * C (linearFactor (A 0)) + C (linearFactor (A 1))

theorem bilinearFactor_eq (A : Matrix (Fin 2) (Fin 2) ℂ) : bilinearFactor A
    = A 0 0 • (X * C X) + A 0 1 • X + A 1 0 • C X + A 1 1 • (1 : ℂ[X][X]) := by
  simp only [bilinearFactor, linearFactor, Algebra.smul_def, Polynomial.algebraMap_apply, C_add,
    C_mul, Algebra.algebraMap_self, RingHom.id_apply]
  ring

theorem bilinearFactor_vecMulVec (z w : Fin 2 → ℂ) :
    bilinearFactor (vecMulVec z w) = (linearFactor z).map C * C (linearFactor w) := by
  simp only [bilinearFactor, linearFactor, vecMulVec_apply, Polynomial.map_add, Polynomial.map_mul,
    map_C, map_X, C_add, C_mul]
  ring

/-- A matrix that maps the closed right half-plane into the open one, times a matrix that maps the
closed one to itself, has a trace different from zero: a Möbius map with trace zero is an
involution. The second matrix is given by the values `w(B z)`. -/
theorem trace_mul_ne_zero_of_halfForm {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ∀ v, v ≠ 0 → 0 ≤ halfForm v → 0 < halfForm (A *ᵥ v))
    (hB : ∀ z w, z ≠ 0 → 0 ≤ halfForm z → 0 < halfForm w → w ⬝ᵥ (B *ᵥ z) ≠ 0) :
    (A * B).trace ≠ 0 := by
  have hB' : ∀ z, z ≠ 0 → 0 ≤ halfForm z → B *ᵥ z ≠ 0 ∧ 0 ≤ halfForm (B *ᵥ z) := by
    intro z hz0 hz
    refine ⟨fun h => hB z ![1, 1] hz0 hz (by simp [halfForm_eq]) (by rw [h, dotProduct_zero]), ?_⟩
    by_contra hn
    refine hB z ![(B *ᵥ z) 1, -(B *ᵥ z) 0] hz0 hz ?_ ?_
    · rw [not_le, halfForm_eq] at hn
      simp only [halfForm_eq, cons_val_zero, cons_val_one, Complex.neg_re, Complex.neg_im]
      linarith
    · simp only [dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one]
      ring
  have hAB : ∀ z, z ≠ 0 → 0 ≤ halfForm z → 0 < halfForm ((A * B) *ᵥ z) := fun z hz0 hz => by
    rw [← mulVec_mulVec]
    exact hA _ (hB' z hz0 hz).1 (hB' z hz0 hz).2
  intro h
  rw [trace_fin_two] at h
  have h1 := hAB ![1, 0] (by simp) (by simp [halfForm_eq])
  have h2 := hAB ((A * B) *ᵥ ![1, 0]) (fun h0 => by simp [h0, halfForm_eq] at h1) h1.le
  have h3 : ((A * B) *ᵥ ((A * B) *ᵥ ![1, 0])) 1 = 0 := by
    simp only [mulVec, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one]
    linear_combination (A * B) 1 0 * h
  rw [halfForm, h3, map_zero, mul_zero, Complex.zero_re] at h2
  exact lt_irrefl _ h2

/-- **The contraction does not vanish**: if every matrix of a family maps the closed right
half-plane with the point at infinity into the open half-plane, then the contraction of the product
of the bilinear forms is not zero. -/
theorem diagonalPairing_prod_ne_zero {S : Multiset (Matrix (Fin 2) (Fin 2) ℂ)}
    (hS : ∀ A ∈ S, ∀ v, v ≠ 0 → 0 ≤ halfForm v → 0 < halfForm (A *ᵥ v)) :
    diagonalPairing S.card (S.map bilinearFactor).prod ≠ 0 := by
  -- some of the matrices have rank one
  suffices h : ∀ J : Multiset ((Fin 2 → ℂ) × (Fin 2 → ℂ)),
      (∀ x ∈ J, (0 ≤ halfForm x.1 ∧ x.1 ≠ 0) ∧ 0 < halfForm x.2) →
      diagonalPairing (S.card + J.card) ((S.map bilinearFactor).prod
        * (J.map fun x => bilinearFactor (vecMulVec x.1 x.2)).prod) ≠ 0 by
    simpa using h 0 (by simp)
  induction S using Multiset.induction_on with
  | empty =>
    intro J hJ
    have h := fischerPairing_prod_ne_zero (Z := J.map Prod.fst) (p := ((J.map Prod.snd).map
      linearFactor).prod) (fun z hz => by
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
        exact (hJ x hx).1) (by
        have := isRightStable_prod_linearFactor (W := J.map Prod.snd) fun w hw => by
          obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hw
          exact (hJ x hx).2
        rw [Multiset.card_map] at this ⊢
        exact this)
    rw [← diagonalPairing_map_mul_C, Multiset.card_map] at h
    simpa [bilinearFactor_vecMulVec, Multiset.prod_map_mul, Polynomial.map_multiset_prod,
      Multiset.map_map, Function.comp_def, map_multiset_prod] using h
  | cons A S ih =>
    intro J hJ
    set G := (S.map bilinearFactor).prod
      * (J.map fun x => bilinearFactor (vecMulVec x.1 x.2)).prod with hG
    set L := diagonalPairing (S.card + J.card + 1) with hL
    set B : Matrix (Fin 2) (Fin 2) ℂ :=
      !![L (X * C X * G), L (C X * G); L (X * G), L G] with hB
    have key : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, L (bilinearFactor A * G) = (A * B).trace := by
      intro A
      simp only [bilinearFactor_eq, add_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul,
        one_mul, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hB, of_apply, cons_val_zero,
        cons_val_one]
      ring
    have h1 : (A * B).trace ≠ 0 := by
      refine trace_mul_ne_zero_of_halfForm (hS A (Multiset.mem_cons_self A S))
        fun z w hz0 hz hw => ?_
      have h2 := ih (fun A' h => hS A' (Multiset.mem_cons_of_mem h)) ((z, w) ::ₘ J) (by
        intro x hx
        rcases Multiset.mem_cons.1 hx with rfl | hx
        · exact ⟨⟨hz, hz0⟩, hw⟩
        · exact hJ x hx)
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ← add_assoc, ← hL,
        mul_left_comm, ← hG, key] at h2
      convert h2 using 1
      simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, vecMulVec_apply, dotProduct,
        mulVec]
      ring
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_assoc, ← hG,
      show S.card + 1 + J.card = S.card + J.card + 1 by ring, ← hL, key]
    exact h1

end PhysicsMath.Mathematics
