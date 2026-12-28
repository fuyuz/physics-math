module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The Pfaffian

The Pfaffian of a matrix whose rows and columns are numbered by `Fin r × Fin 2`,

`Pf A = (2^r r!)⁻¹ ∑_σ sign σ ∏ i, A (σ (i, 0)) (σ (i, 1))`,

and its two basic properties. Pure mathematics; no physical assumption is used.

## Main definitions
- `pfaffian A`
- `standardSymplectic`: the matrix `J` with the blocks `[[0, 1], [-1, 0]]` on the diagonal

## Main results
- `pfaffian_mul_mul_transpose`: `Pf (B A Bᵀ) = det B · Pf A`
- `pfaffian_standardSymplectic`: `Pf J = 1`
- `standardSymplectic_mul_neg`: `J² = -1`
- `pfaffian_sq`: `(Pf A)² = det A` for antisymmetric `A`
-/

@[expose] public section

open Matrix Finset Equiv

namespace PhysicsMath.Mathematics

variable {K : Type*} [Field K] {r : ℕ}

/-- The **Pfaffian** `(2^r r!)⁻¹ ∑_σ sign σ ∏ i, A (σ (i, 0)) (σ (i, 1))`. -/
def pfaffian (A : Matrix (Fin r × Fin 2) (Fin r × Fin 2) K) : K :=
  (2 ^ r * r.factorial : K)⁻¹ *
    ∑ σ : Perm (Fin r × Fin 2), (Perm.sign σ : ℤ) * ∏ i : Fin r, A (σ (i, 0)) (σ (i, 1))

/-- A product over `Fin r × Fin 2` taken pair by pair. -/
private theorem prod_pairs {M : Type*} [CommMonoid M] (f : Fin r × Fin 2 → M) :
    ∏ p, f p = ∏ i, f (i, 0) * f (i, 1) := by
  rw [Fintype.prod_prod_type]
  simp only [Fin.prod_univ_two]

/-- **`Pf (B A Bᵀ) = det B · Pf A`.** -/
theorem pfaffian_mul_mul_transpose (B A : Matrix (Fin r × Fin 2) (Fin r × Fin 2) K) :
    pfaffian (B * A * Bᵀ) = B.det * pfaffian A := by
  have hentry : ∀ x y, (B * A * Bᵀ) x y = ∑ q : Fin 2 → Fin r × Fin 2,
      B x (q 0) * A (q 0) (q 1) * B y (q 1) := by
    intro x y
    rw [← (finTwoArrowEquiv (Fin r × Fin 2)).symm.sum_comp, Fintype.sum_prod_type,
      Matrix.mul_apply]
    simp only [Matrix.mul_apply, sum_mul, transpose_apply]
    rw [sum_comm]
    simp
  have hexp : ∀ σ : Perm (Fin r × Fin 2),
      ∏ i, (B * A * Bᵀ) (σ (i, 0)) (σ (i, 1))
        = ∑ f : Fin r × Fin 2 → Fin r × Fin 2,
          (∏ p, B (σ p) (f p)) * ∏ i, A (f (i, 0)) (f (i, 1)) := by
    intro σ
    simp only [hentry]
    rw [prod_univ_sum, Fintype.piFinset_univ]
    let e : (Fin r → Fin 2 → Fin r × Fin 2) ≃ (Fin r × Fin 2 → Fin r × Fin 2) :=
      (curry _ _ _).symm
    rw [← e.sum_comp]
    refine sum_congr rfl fun g _ => ?_
    rw [prod_pairs fun p => B (σ p) (e g p), ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    change B (σ (i, 0)) (g i 0) * A (g i 0) (g i 1) * B (σ (i, 1)) (g i 1)
      = B (σ (i, 0)) (g i 0) * B (σ (i, 1)) (g i 1) * A (g i 0) (g i 1)
    ring
  have hdet : ∀ f : Fin r × Fin 2 → Fin r × Fin 2,
      ∑ σ : Perm (Fin r × Fin 2), ((Perm.sign σ : ℤ) : K) * ∏ p, B (σ p) (f p)
        = (B.submatrix id f).det := by
    intro f
    rw [det_apply']
    rfl
  have key : ∑ σ : Perm (Fin r × Fin 2),
        ((Perm.sign σ : ℤ) : K) * ∏ i, (B * A * Bᵀ) (σ (i, 0)) (σ (i, 1))
      = B.det * ∑ τ : Perm (Fin r × Fin 2),
        ((Perm.sign τ : ℤ) : K) * ∏ i, A (τ (i, 0)) (τ (i, 1)) := by
    simp only [hexp, mul_sum]
    rw [sum_comm]
    simp only [← mul_assoc, ← sum_mul, hdet]
    symm
    refine Fintype.sum_of_injective (fun τ : Perm (Fin r × Fin 2) => ⇑τ)
      DFunLike.coe_injective _ _ (fun f hf => ?_) fun τ => ?_
    · have hni : ¬ Function.Injective f := fun h =>
        hf ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 h), rfl⟩
      obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.1 hni
      rw [det_zero_of_column_eq hne fun x => by simp [hab], zero_mul]
    · have h : B.submatrix id τ = B.submatrix id (⇑τ) := rfl
      rw [det_permute', mul_comm (((Perm.sign τ : ℤ) : K)) B.det]
  rw [pfaffian, pfaffian, key]
  ring

/-- A zero column of an antisymmetric matrix, or a zero row and column, kill the Pfaffian. -/
theorem pfaffian_eq_zero_of_column_eq_zero {A : Matrix (Fin r × Fin 2) (Fin r × Fin 2) K}
    (p : Fin r × Fin 2) (hcol : ∀ q, A q p = 0) (hrow : ∀ q, A p q = 0) : pfaffian A = 0 := by
  refine mul_eq_zero_of_right _ (sum_eq_zero fun σ _ => mul_eq_zero_of_right _ ?_)
  obtain ⟨⟨i, a⟩, ha⟩ := σ.surjective p
  refine prod_eq_zero (mem_univ i) ?_
  fin_cases a
  · change σ (i, 0) = p at ha
    rw [ha, hrow]
  · change σ (i, 1) = p at ha
    rw [ha, hcol]

/-- The matrix with the block `[[0, 1], [-1, 0]]` for every `i`: `J (i, 0) (i, 1) = 1` and
`J (i, 1) (i, 0) = -1`. -/
def standardSymplectic (K : Type*) [Field K] (r : ℕ) :
    Matrix (Fin r × Fin 2) (Fin r × Fin 2) K :=
  of fun p q => if p.1 = q.1 then !![0, 1; -1, 0] p.2 q.2 else 0

theorem transpose_standardSymplectic :
    (standardSymplectic K r)ᵀ = -standardSymplectic K r := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [transpose_apply, standardSymplectic, of_apply, Matrix.neg_apply, eq_comm (a := j)]
  split_ifs
  · fin_cases a <;> fin_cases b <;> simp
  · simp

/-- **`Pf J = 1`** for the standard matrix `J`. -/
theorem pfaffian_standardSymplectic [CharZero K] : pfaffian (standardSymplectic K r) = 1 := by
  -- the permutations that keep the pairs: a permutation of the pairs, and swaps inside them
  set g : Perm (Fin r) × (Fin r → Perm (Fin 2)) → Perm (Fin r × Fin 2) := fun x =>
    (prodCongrLeft fun _ : Fin 2 => x.1) * prodCongrRight x.2 with hg
  have hga : ∀ x i a, g x (i, a) = (x.1 i, x.2 i a) := fun x i a => rfl
  have hinj : Function.Injective g := by
    intro x y h
    have h' : ∀ i a, (x.1 i, x.2 i a) = (y.1 i, y.2 i a) := fun i a => by
      rw [← hga, ← hga, h]
    exact Prod.ext (Equiv.ext fun i => (Prod.ext_iff.1 (h' i 0)).1)
      (funext fun i => Equiv.ext fun a => (Prod.ext_iff.1 (h' i a)).2)
  have hblock : ∀ τ : Perm (Fin 2),
      (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) K) (τ 0) (τ 1) = ((Perm.sign τ : ℤ) : K) := by
    intro τ
    have h : ∀ τ : Perm (Fin 2), τ = 1 ∨ τ = swap 0 1 := by decide
    rcases h τ with rfl | rfl <;> simp
  have hval : ∀ x, ((Perm.sign (g x) : ℤ) : K)
      * ∏ i, standardSymplectic K r (g x (i, 0)) (g x (i, 1)) = 1 := by
    intro x
    have hs : Perm.sign (g x) = ∏ i, Perm.sign (x.2 i) := by
      rw [hg, Perm.sign_mul, Perm.sign_prodCongrLeft, Perm.sign_prodCongrRight,
        Fin.prod_univ_two, Int.units_mul_self, one_mul]
    have hp : ∏ i, standardSymplectic K r (g x (i, 0)) (g x (i, 1))
        = ∏ i, ((Perm.sign (x.2 i) : ℤ) : K) := by
      refine prod_congr rfl fun i _ => ?_
      rw [hga, hga, standardSymplectic, of_apply, ite_eq_left rfl, hblock]
    rw [hs, hp, Units.coe_prod, Int.cast_prod, ← prod_mul_distrib]
    refine prod_eq_one fun i _ => ?_
    rcases Int.units_eq_one_or (Perm.sign (x.2 i)) with h | h <;> simp [h]
  have hzero : ∀ σ ∉ Set.range g,
      ∏ i, standardSymplectic K r (σ (i, 0)) (σ (i, 1)) = 0 := by
    intro σ hσ
    by_contra h
    have h1 : ∀ i, (σ (i, 0)).1 = (σ (i, 1)).1 := by
      intro i
      by_contra hne
      exact h (prod_eq_zero (mem_univ i) (by rw [standardSymplectic, of_apply, ite_eq_right hne]))
    have h2 : ∀ i a, (σ (i, a)).1 = (σ (i, 0)).1 := by
      intro i a
      fin_cases a
      exacts [rfl, (h1 i).symm]
    have h3 : ∀ i, Function.Injective fun a => (σ (i, a)).2 := by
      intro i a b hab
      have : σ (i, a) = σ (i, b) := Prod.ext ((h2 i a).trans (h2 i b).symm) hab
      exact (Prod.ext_iff.1 (σ.injective this)).2
    have h4 : Function.Injective fun i => (σ (i, 0)).1 := by
      intro i j hij
      obtain ⟨a, ha⟩ := Finite.surjective_of_injective (h3 i) (σ (j, 0)).2
      have : σ (i, a) = σ (j, 0) := Prod.ext ((h2 i a).trans hij) ha
      exact (Prod.ext_iff.1 (σ.injective this)).1
    refine hσ ⟨(Equiv.ofBijective _ (Finite.injective_iff_bijective.1 h4),
      fun i => Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (h3 i))),
      Equiv.ext fun ⟨i, a⟩ => ?_⟩
    rw [hga]
    exact Prod.ext (h2 i a).symm rfl
  have hsum : ∑ σ : Perm (Fin r × Fin 2), ((Perm.sign σ : ℤ) : K)
        * ∏ i, standardSymplectic K r (σ (i, 0)) (σ (i, 1))
      = ∑ _x : Perm (Fin r) × (Fin r → Perm (Fin 2)), (1 : K) := by
    symm
    exact Fintype.sum_of_injective g hinj _ _ (fun σ hσ => by rw [hzero σ hσ, mul_zero])
      fun x => (hval x).symm
  rw [pfaffian, hsum, sum_const, card_univ, Fintype.card_prod, Fintype.card_perm,
    Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin,
    Nat.factorial_two, nsmul_one]
  push_cast
  rw [mul_comm (r.factorial : K), inv_mul_cancel₀]
  exact mul_ne_zero (pow_ne_zero _ two_ne_zero) (Nat.cast_ne_zero.2 r.factorial_ne_zero)

/-- `J² = -1`: the matrix `J` is invertible, and by `Jᵀ = -J` also orthogonal. -/
theorem standardSymplectic_mul_neg :
    standardSymplectic K r * -standardSymplectic K r = 1 := by
  rw [← transpose_standardSymplectic]
  ext ⟨i, a⟩ ⟨j, b⟩
  have hs : ∀ a b : Fin 2, ∑ c, (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) K) a c
      * (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) K) b c = if a = b then 1 else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two]
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single i]
  · simp only [standardSymplectic, transpose_apply, of_apply, ite_true]
    rw [Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simpa using hs a b
    · simp [hij, Ne.symm hij]
  · intro k _ hk
    simp [standardSymplectic, Ne.symm hk]
  · exact fun h => (h (mem_univ i)).elim

/-- **A symplectic basis**: on a space of dimension `2r`, an alternating form without radical has
vectors `e p` with the values of the standard matrix `J`. -/
theorem exists_symplectic_family : ∀ (r : ℕ) {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (β : LinearMap.BilinForm K V), β.IsAlt →
    (∀ x, (∀ y, β x y = 0) → x = 0) → Module.finrank K V = 2 * r →
    ∃ e : Fin r × Fin 2 → V, ∀ p q, β (e p) (e q) = standardSymplectic K r p q := by
  intro r
  induction r with
  | zero => exact fun _ _ _ _ => ⟨fun p => p.1.elim0, fun p => p.1.elim0⟩
  | succ r ih =>
    intro V _ _ _ β hβ hsep hdim
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (by omega)
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    obtain ⟨y₀, hy₀⟩ : ∃ y, β x y ≠ 0 := by
      by_contra! h
      exact hx (hsep x h)
    set y : V := (β x y₀)⁻¹ • y₀ with hy
    have hxy : β x y = 1 := by rw [hy, map_smul, smul_eq_mul, inv_mul_cancel₀ hy₀]
    have hyx : β y x = -1 := by rw [← LinearMap.BilinForm.IsAlt.neg_eq hβ x y, hxy]
    clear_value y
    have hanti : ∀ a b, β a b = -β b a := fun a b => (LinearMap.BilinForm.IsAlt.neg_eq hβ b a).symm
    set f : V →ₗ[K] K × K := (β x).prod (β y) with hf
    have hsurj : Function.Surjective f := fun c => ⟨c.1 • y - c.2 • x, by
      simp [hf, hxy, hyx, hβ x, hβ y]⟩
    set W := LinearMap.ker f with hW
    have hWx : ∀ w ∈ W, β x w = 0 ∧ β y w = 0 := fun w hw => by
      simpa [hW, hf] using hw
    have hdimW : Module.finrank K W = 2 * r := by
      have h := LinearMap.finrank_range_add_finrank_ker f
      rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_prod,
        Module.finrank_self, ← hW, hdim] at h
      omega
    have hsepW : ∀ w : W, (∀ v : W, β.restrict W w v = 0) → w = 0 := by
      intro w h
      refine Subtype.ext (hsep w fun z => ?_)
      set v : V := z - β z y • x + β z x • y with hv
      have hvW : v ∈ W := by
        have h1 : β x v = 0 := by
          simp [hv, hβ x, hxy, hanti x z]
        have h2 : β y v = 0 := by
          simp [hv, hβ y, hyx, hanti y z]
        simp [hW, hf, h1, h2]
      have hz : z = β z y • x - β z x • y + v := by rw [hv]; abel
      have h1 : β (w : V) x = 0 := by rw [hanti, (hWx w w.2).1, neg_zero]
      have h2 : β (w : V) y = 0 := by rw [hanti, (hWx w w.2).2, neg_zero]
      have h3 : β (w : V) v = 0 := h ⟨v, hvW⟩
      rw [congrArg (β (w : V)) hz, map_add, map_sub, map_smul, map_smul, h1, h2, h3]
      simp
    obtain ⟨e, he⟩ := ih (β.restrict W) (fun w => hβ w) hsepW hdimW
    set E : Fin (r + 1) → Fin 2 → V := Fin.cons ![x, y] fun i a => (e (i, a) : V) with hE
    refine ⟨fun p => E p.1 p.2, fun ⟨i, a⟩ ⟨j, b⟩ => ?_⟩
    have h0 : ∀ a, E 0 a = ![x, y] a := fun a => by rw [hE, Fin.cons_zero]
    have hs : ∀ i a, E (Fin.succ i) a = (e (i, a) : V) := fun i a => by rw [hE, Fin.cons_succ]
    change β (E i a) (E j b) = _
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero =>
        rw [h0, h0]
        fin_cases a <;> fin_cases b <;> simp [standardSymplectic, hβ x, hβ y, hxy, hyx]
      | succ j =>
        rw [h0, hs, standardSymplectic, of_apply, ite_eq_right (Fin.succ_ne_zero j).symm]
        fin_cases a
        exacts [(hWx _ (e (j, b)).2).1, (hWx _ (e (j, b)).2).2]
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        rw [h0, hs, standardSymplectic, of_apply, ite_eq_right (Fin.succ_ne_zero i), hanti,
          neg_eq_zero]
        fin_cases b
        exacts [(hWx _ (e (i, a)).2).1, (hWx _ (e (i, a)).2).2]
      | succ j =>
        rw [hs, hs]
        have h := he (i, a) (j, b)
        simpa [standardSymplectic, Fin.succ_inj] using h

/-- **`(Pf A)² = det A`** for an antisymmetric matrix `A`. -/
theorem pfaffian_sq [CharZero K] {A : Matrix (Fin r × Fin 2) (Fin r × Fin 2) K}
    (hA : Aᵀ = -A) : pfaffian A ^ 2 = A.det := by
  have hanti : ∀ p q, A p q = -A q p := fun p q => by
    have h := congrFun (congrFun hA q) p
    rwa [transpose_apply, Matrix.neg_apply] at h
  have hdot : ∀ x y : Fin r × Fin 2 → K, x ⬝ᵥ (A *ᵥ y) = -((A *ᵥ x) ⬝ᵥ y) := by
    intro x y
    rw [dotProduct_mulVec, ← mulVec_transpose, hA, neg_mulVec, neg_dotProduct]
  by_cases hdet : A.det = 0
  · obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 hdet
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hv0
    set B : Matrix (Fin r × Fin 2) (Fin r × Fin 2) K := updateCol 1 p v with hB
    have hBdet : B.det = v p := by
      rw [hB, ← cramer_apply, cramer_one, one_apply_eq_self]
    have hBp : ∀ q, B q p = v q := fun q => by rw [hB, updateCol_self]
    have hcol : ∀ q, (Bᵀ * A * B) q p = 0 := by
      intro q
      have h : (A * B).col p = 0 := by
        funext s
        have := congrFun hv s
        simpa [mulVec, dotProduct, Matrix.mul_apply, col_apply, hBp] using this
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      refine sum_eq_zero fun s _ => ?_
      have := congrFun h s
      rw [col_apply, Pi.zero_apply] at this
      rw [this, mul_zero]
    have hM : (Bᵀ * A * B)ᵀ = -(Bᵀ * A * B) := by
      rw [transpose_mul, transpose_mul, transpose_transpose, hA, Matrix.neg_mul,
        Matrix.mul_neg, ← Matrix.mul_assoc]
    have hrow : ∀ q, (Bᵀ * A * B) p q = 0 := fun q => by
      have h := congrFun (congrFun hM q) p
      rw [transpose_apply, Matrix.neg_apply, hcol, neg_zero] at h
      exact h
    have h := pfaffian_eq_zero_of_column_eq_zero p hcol hrow
    have h' := pfaffian_mul_mul_transpose Bᵀ A
    rw [transpose_transpose, h, det_transpose, hBdet] at h'
    have h0 : pfaffian A = 0 := (mul_eq_zero.1 h'.symm).resolve_left hp
    rw [h0, hdet, zero_pow two_ne_zero]
  · set β : LinearMap.BilinForm K (Fin r × Fin 2 → K) := toBilin' A with hβ
    have hβa : ∀ x y, β x y = x ⬝ᵥ (A *ᵥ y) := fun x y => toBilin'_apply' _ _ _
    have halt : β.IsAlt := fun x => by
      have h := hdot x x
      rw [dotProduct_comm (A *ᵥ x), ← hβa] at h
      exact CharZero.eq_neg_self_iff.1 h
    have hsep : ∀ x, (∀ y, β x y = 0) → x = 0 := by
      intro x h
      by_contra hx
      refine hdet (exists_mulVec_eq_zero_iff.1 ⟨x, hx, ?_⟩)
      refine dotProduct_eq_zero _ fun y => ?_
      have h' := hdot x y
      rw [← hβa, h y] at h'
      exact neg_eq_zero.1 h'.symm
    have hdim : Module.finrank K (Fin r × Fin 2 → K) = 2 * r := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, mul_comm]
    obtain ⟨e, he⟩ := exists_symplectic_family r β halt hsep hdim
    set E : Matrix (Fin r × Fin 2) (Fin r × Fin 2) K := of fun q p => e p q with hE
    have hEJ : Eᵀ * A * E = standardSymplectic K r := by
      ext p q
      rw [← he p q, hβa, Matrix.mul_assoc, Matrix.mul_apply]
      rfl
    have hinv := standardSymplectic_mul_neg (K := K) (r := r)
    have hJ : (standardSymplectic K r).det ≠ 0 := by
      intro h0
      have := congrArg det hinv
      rw [det_mul, h0, zero_mul, det_one] at this
      exact zero_ne_one this
    have hEdet : E.det ≠ 0 := fun h => hJ (by rw [← hEJ, det_mul, h, mul_zero])
    have h1 : pfaffian (standardSymplectic K r) = E.det * pfaffian A := by
      rw [← hEJ]
      have h := pfaffian_mul_mul_transpose Eᵀ A
      rwa [transpose_transpose, det_transpose] at h
    have h2 : (standardSymplectic K r).det = E.det ^ 2 * A.det := by
      rw [← hEJ, det_mul, det_mul, det_transpose]
      ring
    have h3 : (standardSymplectic K r).det = 1 := by
      -- `J J Jᵀ = J`, and `Pf J = 1`
      have h := pfaffian_mul_mul_transpose (standardSymplectic K r) (standardSymplectic K r)
      have hJJ : standardSymplectic K r * standardSymplectic K r * (standardSymplectic K r)ᵀ
          = standardSymplectic K r := by
        have h' : standardSymplectic K r * standardSymplectic K r = -1 := by
          rw [← neg_neg (standardSymplectic K r * standardSymplectic K r), ← Matrix.mul_neg, hinv]
        rw [h', transpose_standardSymplectic, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          Matrix.one_mul]
      rw [hJJ, pfaffian_standardSymplectic, mul_one] at h
      exact h.symm
    rw [pfaffian_standardSymplectic] at h1
    rw [h3] at h2
    refine mul_left_cancel₀ (pow_ne_zero 2 hEdet) ?_
    rw [← mul_pow, ← h1, one_pow, h2]

end PhysicsMath.Mathematics
