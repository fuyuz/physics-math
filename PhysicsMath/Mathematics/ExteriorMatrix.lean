module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import PhysicsMath.Mathematics.GramDeterminant

/-!
# The matrix of all minors

For a square matrix `A` with rows and columns in a finite ordered set `ι`, the matrix
`exteriorMatrix A` has rows and columns in the subsets of `ι`; its entry `(S, T)` is the minor of
`A` with the rows `S` and the columns `T` if `S` and `T` have the same size, and zero otherwise.
It is the matrix of the maps that `A` induces on all exterior powers. Pure mathematics; no
physical assumption is used.

## Main results
- `exteriorMatrix_mul`: `Λ(A B) = Λ(A) Λ(B)` (Cauchy–Binet)
- `exteriorMatrix_conjTranspose`, `exteriorMatrix_transpose`, `exteriorMatrix_diagonal`
- `det_diagonal_add_diagonal_mul`: expansion of `det (diag a + diag b · A)` in principal minors
- `trace_exteriorMatrix`: `Tr Λ(A) = det (1 + A)`
-/

@[expose] public section

open Matrix Finset Equiv

namespace PhysicsMath.Mathematics

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {R : Type*} [CommRing R]

/-- The matrix of all minors of `A`. -/
def exteriorMatrix (A : Matrix ι ι R) : Matrix (Finset ι) (Finset ι) R :=
  fun S T => if h : T.card = S.card then
    (A.submatrix (S.orderEmbOfFin rfl) (T.orderEmbOfFin h)).det else 0

omit [Fintype ι] in
theorem exteriorMatrix_apply_of_card (A : Matrix ι ι R) {S T : Finset ι} {n : ℕ}
    (hS : S.card = n) (hT : T.card = n) :
    exteriorMatrix A S T = (A.submatrix (S.orderEmbOfFin hS) (T.orderEmbOfFin hT)).det := by
  subst hS
  rw [exteriorMatrix, dite_eq_left hT]

omit [Fintype ι] in
theorem exteriorMatrix_apply_of_card_ne (A : Matrix ι ι R) {S T : Finset ι}
    (h : T.card ≠ S.card) : exteriorMatrix A S T = 0 := dite_eq_right h

/-- A sum over all maps `Fin n → ι` that vanishes on the non-injective ones is a sum over the
subsets of size `n` and their orderings. -/
private theorem sum_fun_eq_sum_powersetCard {M : Type*} [AddCommMonoid M] {n : ℕ}
    (F : (Fin n → ι) → M) (hF : ∀ k, ¬ Function.Injective k → F k = 0) :
    ∑ k, F k = ∑ T ∈ (univ.powersetCard n).attach, ∑ σ : Perm (Fin n),
      F (T.1.orderEmbOfFin (mem_powersetCard.1 T.2).2 ∘ σ) := by
  classical
  rw [← sum_product']
  set g : {T // T ∈ (univ : Finset ι).powersetCard n} × Perm (Fin n) → Fin n → ι :=
    fun x => x.1.1.orderEmbOfFin (mem_powersetCard.1 x.1.2).2 ∘ x.2
  have himage : ∀ x, univ.image (g x) = x.1.1 := by
    intro x
    rw [← image_image, image_univ_equiv, image_orderEmbOfFin_univ]
  have hinj : Function.Injective g := by
    rintro ⟨T, σ⟩ ⟨T', σ'⟩ h
    obtain rfl : T = T' := Subtype.ext (by
      rw [← himage (T, σ), ← himage (T', σ'), h])
    refine Prod.ext rfl (Equiv.ext fun i => ?_)
    exact (orderEmbOfFin T.1 _).injective (congrFun h i)
  symm
  refine sum_of_injOn g hinj.injOn (by simp) (fun k _ hk => hF k fun hki => hk ?_)
    (fun _ _ => rfl)
  have hT : univ.image k ∈ (univ : Finset ι).powersetCard n :=
    mem_powersetCard.2 ⟨subset_univ _, by rw [card_image_of_injective _ hki, card_fin]⟩
  have hmem : ∀ i, k i ∈ Set.range ((univ.image k).orderEmbOfFin (mem_powersetCard.1 hT).2) := by
    intro i
    rw [range_orderEmbOfFin]
    exact mem_image_of_mem _ (mem_univ i)
  choose σ hσ using hmem
  have hσi : Function.Injective σ := fun i j h => hki (by rw [← hσ i, ← hσ j, h])
  exact ⟨(⟨_, hT⟩, Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσi)), by
    simp, funext hσ⟩

/-- **The minors of a product** (Cauchy–Binet): `Λ(A B) = Λ(A) Λ(B)`. -/
theorem exteriorMatrix_mul [IsDomain R] [CharZero R] (A B : Matrix ι ι R) :
    exteriorMatrix (A * B) = exteriorMatrix A * exteriorMatrix B := by
  ext S U
  rw [Matrix.mul_apply]
  by_cases hU : U.card = S.card
  swap
  · rw [exteriorMatrix_apply_of_card_ne _ hU, sum_eq_zero]
    intro T _
    by_cases hT : T.card = S.card
    · rw [exteriorMatrix_apply_of_card_ne B fun h => hU (h.trans hT), mul_zero]
    · rw [exteriorMatrix_apply_of_card_ne A hT, zero_mul]
  set n := S.card with hn
  set eS := S.orderEmbOfFin hn.symm
  set eU := U.orderEmbOfFin hU
  have hsum : ∑ T, exteriorMatrix A S T * exteriorMatrix B T U
      = ∑ T ∈ (univ.powersetCard n).attach,
          exteriorMatrix A S T.1 * exteriorMatrix B T.1 U := by
    rw [sum_attach _ fun T => exteriorMatrix A S T * exteriorMatrix B T U]
    refine (sum_subset (subset_univ _) fun T _ hT => ?_).symm
    rw [mem_powersetCard] at hT
    rw [exteriorMatrix_apply_of_card_ne A fun h => hT ⟨subset_univ _, h⟩, zero_mul]
  have key : (n.factorial : R) * ((A * B).submatrix eS eU).det
      = (n.factorial : R) * ∑ T, exteriorMatrix A S T * exteriorMatrix B T U := by
    rw [hsum, submatrix_mul A B eS id eU Function.bijective_id, factorial_mul_det_mul,
      sum_fun_eq_sum_powersetCard, mul_sum]
    · refine sum_congr rfl fun T _ => ?_
      have hT := (mem_powersetCard.1 T.2).2
      set eT := T.1.orderEmbOfFin hT
      have h : ∀ σ : Perm (Fin n),
          ((A.submatrix eS id).submatrix id (eT ∘ σ)).det
            * ((B.submatrix id eU).submatrix (eT ∘ σ) id).det
          = exteriorMatrix A S T.1 * exteriorMatrix B T.1 U := by
        intro σ
        have h1 : (A.submatrix eS id).submatrix id (eT ∘ σ)
            = (A.submatrix eS eT).submatrix id σ := rfl
        have h2 : (B.submatrix id eU).submatrix (eT ∘ σ) id
            = (B.submatrix eT eU).submatrix σ id := rfl
        rw [h1, h2, det_permute', det_permute, exteriorMatrix_apply_of_card A hn.symm hT,
          exteriorMatrix_apply_of_card B hT hU]
        have hsign : ((Perm.sign σ : ℤ) : R) * ((Perm.sign σ : ℤ) : R) = 1 := by
          rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
        change _ = (A.submatrix eS eT).det * (B.submatrix eT eU).det
        linear_combination (A.submatrix eS eT).det * (B.submatrix eT eU).det * hsign
      rw [sum_congr rfl fun σ _ => h σ, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
    · intro k hk
      obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hk
      rw [det_zero_of_column_eq hne fun x => by simp [hij], zero_mul]
  rw [exteriorMatrix_apply_of_card _ hn.symm hU]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero) key

omit [Fintype ι] in
theorem exteriorMatrix_transpose (A : Matrix ι ι R) :
    exteriorMatrix Aᵀ = (exteriorMatrix A)ᵀ := by
  ext S T
  rw [transpose_apply]
  by_cases h : T.card = S.card
  · rw [exteriorMatrix_apply_of_card _ rfl h, exteriorMatrix_apply_of_card _ h rfl,
      ← transpose_submatrix, det_transpose]
  · rw [exteriorMatrix_apply_of_card_ne _ h, exteriorMatrix_apply_of_card_ne _ (Ne.symm h)]

omit [Fintype ι] in
theorem exteriorMatrix_conjTranspose [StarRing R] (A : Matrix ι ι R) :
    exteriorMatrix Aᴴ = (exteriorMatrix A)ᴴ := by
  ext S T
  rw [conjTranspose_apply]
  by_cases h : T.card = S.card
  · rw [exteriorMatrix_apply_of_card _ rfl h, exteriorMatrix_apply_of_card _ h rfl,
      ← conjTranspose_submatrix, det_conjTranspose]
  · rw [exteriorMatrix_apply_of_card_ne _ h, exteriorMatrix_apply_of_card_ne _ (Ne.symm h),
      star_zero]

omit [Fintype ι] in
theorem exteriorMatrix_diagonal (d : ι → R) :
    exteriorMatrix (diagonal d) = diagonal fun S => ∏ i ∈ S, d i := by
  ext S T
  by_cases hST : S = T
  · subst hST
    rw [diagonal_apply_eq, exteriorMatrix_apply_of_card _ rfl rfl,
      submatrix_diagonal _ _ (orderEmbOfFin S rfl).injective, det_diagonal]
    conv_rhs => rw [← image_orderEmbOfFin_univ S rfl]
    rw [prod_image (orderEmbOfFin S rfl).injective.injOn]
    rfl
  rw [diagonal_apply_ne _ hST]
  by_cases h : T.card = S.card
  swap
  · exact exteriorMatrix_apply_of_card_ne _ h
  obtain ⟨s, hs, hsT⟩ := not_subset.1 fun hsub => hST (eq_of_subset_of_card_le hsub h.le)
  obtain ⟨i, hi⟩ : s ∈ Set.range (S.orderEmbOfFin rfl) := by rwa [range_orderEmbOfFin]
  rw [exteriorMatrix_apply_of_card _ rfl h]
  refine det_eq_zero_of_row_eq_zero i fun j => ?_
  rw [submatrix_apply, hi, diagonal_apply_ne]
  exact fun e => hsT (e ▸ orderEmbOfFin_mem _ _ _)

omit [Fintype ι] in
@[simp] theorem exteriorMatrix_one : exteriorMatrix (1 : Matrix ι ι R) = 1 := by
  rw [← diagonal_one, exteriorMatrix_diagonal]
  simp

/-! ### Expansion in principal minors -/

private theorem det_piecewise_one (A : Matrix ι ι R) (S : Finset ι) :
    (Matrix.of (S.piecewise (fun i => A i) fun i => (1 : Matrix ι ι R) i)).det
      = exteriorMatrix A S S := by
  rw [twoBlockTriangular_det
    (Matrix.of (S.piecewise (fun i => A i) fun i => (1 : Matrix ι ι R) i)) (· ∈ S)]
  swap
  · intro i hi j hj
    rw [of_apply, piecewise_eq_of_notMem _ _ _ hi, one_apply_ne]
    exact fun e => hi (e ▸ hj)
  set M := Matrix.of (S.piecewise (fun i => A i) fun i => (1 : Matrix ι ι R) i) with hM
  have h1 : M.toBlock (fun i => i ∉ S) (fun i => i ∉ S) = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    change M i j = _
    rw [hM, of_apply, piecewise_eq_of_notMem _ _ _ hi]
    change (1 : Matrix ι ι R) i j
      = (1 : Matrix {x // x ∉ S} {x // x ∉ S} R) ⟨i, hi⟩ ⟨j, hj⟩
    rw [Matrix.one_apply, Matrix.one_apply]
    simp only [Subtype.mk.injEq]
  have h2 : M.toBlock (· ∈ S) (· ∈ S) = A.submatrix Subtype.val Subtype.val := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    change M i j = A i j
    rw [hM, of_apply, piecewise_eq_of_mem _ _ _ hi]
  convert_to (M.toBlock (· ∈ S) (· ∈ S)).det
    * (M.toBlock (fun i => i ∉ S) (fun i => i ∉ S)).det = _ using 3
  rw [h1, h2, det_one, mul_one, exteriorMatrix_apply_of_card A rfl rfl,
    ← det_submatrix_equiv_self (S.orderIsoOfFin rfl).toEquiv]
  rfl

/-- **Expansion in principal minors**:
`det (diag a + diag b · A) = ∑_S (∏_{i ∉ S} a i) (∏_{i ∈ S} b i) det A_SS`. -/
theorem det_diagonal_add_diagonal_mul (a b : ι → R) (A : Matrix ι ι R) :
    (diagonal a + diagonal b * A).det
      = ∑ S, (∏ i ∈ Sᶜ, a i) * (∏ i ∈ S, b i) * exteriorMatrix A S S := by
  have hrow : diagonal a + diagonal b * A
      = Matrix.of ((fun i => b i • A i) + fun i => a i • (1 : Matrix ι ι R) i) := by
    ext i j
    change (diagonal a + diagonal b * A) i j = b i * A i j + a i * (1 : Matrix ι ι R) i j
    rw [Matrix.add_apply, diagonal_mul, diagonal_apply, Matrix.one_apply]
    split_ifs <;> ring
  have h := (detRowAlternating : (ι → R) [⋀^ι]→ₗ[R] R).toMultilinearMap.map_add_univ
    (fun i => b i • A i) (fun i => a i • (1 : Matrix ι ι R) i)
  rw [hrow]
  refine h.trans (sum_congr rfl fun S _ => ?_)
  have hpw : S.piecewise (fun i => b i • A i) (fun i => a i • (1 : Matrix ι ι R) i)
      = fun i => S.piecewise b a i • S.piecewise (fun i => A i)
          (fun i => (1 : Matrix ι ι R) i) i := by
    funext i
    by_cases hi : i ∈ S <;> simp [hi]
  rw [hpw, MultilinearMap.map_smul_univ]
  simp only [RingHom.id_apply]
  rw [prod_piecewise, univ_inter, ← compl_eq_univ_sdiff,
    smul_eq_mul, mul_comm (∏ i ∈ S, b i), ← det_piecewise_one]
  rfl

/-- **The trace of the matrix of all minors**: `Tr Λ(A) = det (1 + A)`. -/
theorem trace_exteriorMatrix (A : Matrix ι ι R) : (exteriorMatrix A).trace = (1 + A).det := by
  have h := det_diagonal_add_diagonal_mul 1 1 A
  simp only [Pi.one_def, diagonal_one, one_mul, prod_const_one] at h
  exact h.symm

/-! ### The derivative at the identity -/

omit [Fintype ι] in
theorem differentiable_exteriorMatrix_one_add_smul (A : Matrix ι ι ℂ) (S T : Finset ι) :
    Differentiable ℂ fun t : ℂ => exteriorMatrix (1 + t • A) S T := by
  unfold exteriorMatrix
  split_ifs with h
  · simp only [det_apply', submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  · exact differentiable_const 0

/-- The derivative `dΛ(A)` of `Λ(1 + t A)` at `t = 0`. -/
noncomputable def exteriorDeriv (A : Matrix ι ι ℂ) : Matrix (Finset ι) (Finset ι) ℂ :=
  fun S T => deriv (fun t : ℂ => exteriorMatrix (1 + t • A) S T) 0

omit [Fintype ι] in
theorem hasDerivAt_exteriorMatrix_one_add_smul (A : Matrix ι ι ℂ) (S T : Finset ι) :
    HasDerivAt (fun t : ℂ => exteriorMatrix (1 + t • A) S T) (exteriorDeriv A S T) 0 :=
  (differentiable_exteriorMatrix_one_add_smul A S T 0).hasDerivAt

omit [Fintype ι] in
/-- `dΛ` of a diagonal matrix adds up the entries of the elements of a set. -/
theorem exteriorDeriv_diagonal (a : ι → ℂ) :
    exteriorDeriv (diagonal a) = diagonal fun S => ∑ i ∈ S, a i := by
  have h : ∀ t : ℂ, exteriorMatrix (1 + t • diagonal a)
      = diagonal fun S => ∏ i ∈ S, (1 + t * a i) := by
    intro t
    rw [← exteriorMatrix_diagonal, ← diagonal_one, ← diagonal_smul, diagonal_add]
    rfl
  ext S T
  simp only [exteriorDeriv, h, diagonal_apply]
  split_ifs with hST
  · have hd : HasDerivAt (fun t : ℂ => ∏ i ∈ S, (1 + t * a i)) (∑ i ∈ S, a i) 0 := by
      have h' := HasDerivAt.fun_finsetProd (u := S) (x := (0 : ℂ))
        fun i _ => ((hasDerivAt_mul_const (a i)).const_add 1 :
          HasDerivAt (fun t : ℂ => 1 + t * a i) (a i) 0)
      simpa using h'
    exact hd.deriv
  · exact deriv_const _ _

/-- `dΛ` commutes with a change of basis. -/
theorem exteriorDeriv_conj (U V A : Matrix ι ι ℂ) (hUV : U * V = 1) :
    exteriorDeriv (U * A * V) = exteriorMatrix U * exteriorDeriv A * exteriorMatrix V := by
  have h : ∀ t : ℂ, exteriorMatrix (1 + t • (U * A * V))
      = exteriorMatrix U * exteriorMatrix (1 + t • A) * exteriorMatrix V := by
    intro t
    rw [← exteriorMatrix_mul, ← exteriorMatrix_mul]
    congr 1
    rw [Matrix.mul_add, Matrix.add_mul, mul_one, hUV, Matrix.mul_smul, Matrix.smul_mul]
  ext S T
  refine HasDerivAt.deriv ?_
  simp only [h, Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun j _ => (HasDerivAt.fun_sum fun i _ =>
    (hasDerivAt_exteriorMatrix_one_add_smul A i j).const_mul _).mul_const _

end PhysicsMath.Mathematics
