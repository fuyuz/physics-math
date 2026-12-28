module

public import PhysicsMath.CondensedMatter.HubbardModel.Symmetry

/-!
# The states as matrices: up electrons against down electrons

A basis state is also a pair `(α, β)` of the sets of sites of the up and of the down electrons, so
a state is a matrix `W_{αβ}`. With the right signs the Hubbard Hamiltonian acts on it by

`W ↦ K W + W K + U ∑_x n_x W n_x`,

where `K = -∑ t_xy c†_x c_y` and `n_x` are the hopping term and the number operator of spinless
electrons on the same lattice.

## Physical assumptions
Those of `HubbardModel/Basic.lean`.

## Main definitions
- `ofPairs W`: the state of the matrix `W`
- `spinlessKinetic t`, `spinlessDensity x`
- `pairHamiltonian t U W`

## Main results
- `hubbard_mulVec_ofPairs`: `H (ofPairs W) = ofPairs (pairHamiltonian t U W)`
- `star_ofPairs_dotProduct`: `⟨ofPairs W, ofPairs W'⟩ = tr (W† W')`

## References
- E. H. Lieb, Phys. Rev. Lett. **62**, 1201 (1989)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.HubbardModel

open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.Mathematics

variable {N : ℕ}

/-- The matrices over the basis states of spinless electrons. -/
abbrev PairState (N : ℕ) := Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ

/-! ### The two descriptions of the basis states -/

/-- The basis state with up electrons on `α` and down electrons on `β`. -/
def pairSet (α β : Finset (Fin N)) : ModeSet N :=
  univ.filter fun j => (finProdFinEquiv.symm j).1 ∈
    if (finProdFinEquiv.symm j).2 = 0 then α else β

theorem mode_mem_pairSet (p : Fin N × Fin 2) (α β : Finset (Fin N)) :
    mode p ∈ pairSet α β ↔ p.1 ∈ if p.2 = 0 then α else β := by
  rw [pairSet, mem_filter, mode, Equiv.symm_apply_apply]
  exact and_iff_right (mem_univ _)

theorem spinSet_pairSet_zero (α β : Finset (Fin N)) : spinSet (pairSet α β) 0 = α := by
  ext x
  rw [mem_spinSet, mode_mem_pairSet, ite_eq_left rfl]

theorem spinSet_pairSet_one (α β : Finset (Fin N)) : spinSet (pairSet α β) 1 = β := by
  ext x
  rw [mem_spinSet, mode_mem_pairSet, ite_eq_right one_ne_zero]

theorem pairSet_spinSet (S : ModeSet N) : pairSet (spinSet S 0) (spinSet S 1) = S := by
  ext j
  obtain ⟨⟨x, σ⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [mode_mem_pairSet]
  fin_cases σ
  · exact mem_spinSet
  · exact mem_spinSet

/-- A basis state is a pair of sets of sites. -/
def pairEquiv (N : ℕ) : ModeSet N ≃ Finset (Fin N) × Finset (Fin N) where
  toFun S := (spinSet S 0, spinSet S 1)
  invFun p := pairSet p.1 p.2
  left_inv := pairSet_spinSet
  right_inv _ := Prod.ext (spinSet_pairSet_zero _ _) (spinSet_pairSet_one _ _)

/-! ### The signs -/

/-- The sign between the two orderings of the modes: `-1` for every down electron that stands
before an up electron. -/
def exchangeSign (α β : Finset (Fin N)) : ℂ := ∏ a ∈ α, (-1) ^ (β.filter (· < a)).card

theorem exchangeSign_mul_self (α β : Finset (Fin N)) :
    exchangeSign α β * exchangeSign α β = 1 := by
  rw [exchangeSign, ← prod_mul_distrib]
  refine prod_eq_one fun a _ => ?_
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

theorem star_exchangeSign (α β : Finset (Fin N)) :
    star (exchangeSign α β) = exchangeSign α β := by
  simp [exchangeSign, star_prod]

private theorem exchangeSign_insert_left {α β : Finset (Fin N)} {x : Fin N} (hx : x ∉ α) :
    exchangeSign (insert x α) β = (-1) ^ (β.filter (· < x)).card * exchangeSign α β := by
  rw [exchangeSign, prod_insert hx, exchangeSign]

private theorem exchangeSign_insert_right {α β : Finset (Fin N)} {x : Fin N} (hx : x ∉ β) :
    exchangeSign α (insert x β) = (-1) ^ (α.filter (x < ·)).card * exchangeSign α β := by
  have h : ∀ a : Fin N, ((-1 : ℂ)) ^ ((insert x β).filter (· < a)).card
      = (if x < a then -1 else 1) * (-1) ^ (β.filter (· < a)).card := by
    intro a
    rw [filter_insert]
    split_ifs
    · rw [card_insert_of_notMem (by simp [hx]), pow_succ, mul_comm]
    · rw [one_mul]
  simp only [exchangeSign, h, prod_mul_distrib]
  rw [prod_ite, prod_const, prod_const_one, mul_one]

/-- The number of modes of a basis state before the mode `(x, σ)`. -/
private theorem card_filter_lt_mode (S : ModeSet N) (x : Fin N) (σ : Fin 2) :
    (S.filter (· < mode (x, σ))).card
      = ((spinSet S 0).filter fun y => y < x ∨ (y = x ∧ 0 < σ)).card
        + ((spinSet S 1).filter (· < x)).card := by
  have hlt : ∀ (y : Fin N) (τ : Fin 2), mode (y, τ) < mode (x, σ) ↔ y < x ∨ (y = x ∧ τ < σ) := by
    intro y τ
    rw [Fin.lt_def, Fin.lt_def, Fin.lt_def, Fin.ext_iff, mode, mode, finProdFinEquiv_apply_val,
      finProdFinEquiv_apply_val]
    have h1 := τ.2
    have h2 := σ.2
    dsimp only
    omega
  have h : ∀ τ, spinSet (S.filter (· < mode (x, σ))) τ
      = (spinSet S τ).filter fun y => y < x ∨ (y = x ∧ τ < σ) := by
    intro τ
    ext y
    rw [mem_spinSet, mem_filter, mem_filter, mem_spinSet, hlt]
  have h1 : ¬(1 : Fin 2) < σ := by
    rw [Fin.lt_def, Fin.val_one]
    omega
  rw [card_eq_card_spinSet, h, h]
  simp only [h1, and_false, or_false]

/-! ### The state of a matrix -/

/-- The state whose amplitude at `(α, β)` is `W_{αβ}`, up to the sign of the ordering. -/
def ofPairs : PairState N →ₗ[ℂ] (ModeSet N → ℂ) where
  toFun W S := exchangeSign (spinSet S 0) (spinSet S 1) * W (spinSet S 0) (spinSet S 1)
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

theorem ofPairs_apply (W : PairState N) (S : ModeSet N) :
    ofPairs W S
      = exchangeSign (spinSet S 0) (spinSet S 1) * W (spinSet S 0) (spinSet S 1) := rfl

theorem ofPairs_pairSet (W : PairState N) (α β : Finset (Fin N)) :
    ofPairs W (pairSet α β) = exchangeSign α β * W α β := by
  rw [ofPairs_apply, spinSet_pairSet_zero, spinSet_pairSet_one]

theorem ofPairs_injective : Function.Injective (ofPairs (N := N)) := fun W W' h => by
  ext α β
  have h1 := congrFun h (pairSet α β)
  rw [ofPairs_pairSet, ofPairs_pairSet] at h1
  refine mul_left_cancel₀ (fun h0 => ?_) h1
  have := exchangeSign_mul_self α β
  rw [h0, zero_mul] at this
  exact zero_ne_one this

theorem ofPairs_surjective : Function.Surjective (ofPairs (N := N)) := fun ψ => by
  refine ⟨Matrix.of fun α β => exchangeSign α β * ψ (pairSet α β), funext fun S => ?_⟩
  rw [ofPairs_apply, of_apply, ← mul_assoc, exchangeSign_mul_self, one_mul, pairSet_spinSet]

/-- **The scalar product is the trace** `tr (W† W')`. -/
theorem star_ofPairs_dotProduct (W W' : PairState N) :
    star (ofPairs W) ⬝ᵥ ofPairs W' = (Wᴴ * W').trace := by
  have h : ∀ S : ModeSet N, star (ofPairs W) S * ofPairs W' S
      = star (W (pairEquiv N S).1 (pairEquiv N S).2) * W' (pairEquiv N S).1 (pairEquiv N S).2 := by
    intro S
    simp only [Pi.star_apply, ofPairs_apply, star_mul', star_exchangeSign, pairEquiv,
      Equiv.coe_fn_mk]
    rw [mul_mul_mul_comm, exchangeSign_mul_self, one_mul]
  rw [dotProduct, sum_congr rfl fun S _ => h S,
    Equiv.sum_comp (pairEquiv N) fun p => star (W p.1 p.2) * W' p.1 p.2, Fintype.sum_prod_type,
    sum_comm]
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply]

/-! ### The operators -/

/-- The number operator `n_x` of spinless electrons. -/
def spinlessDensity (x : Fin N) : PairState N := diagonal fun α => if x ∈ α then 1 else 0

/-- The hopping term `-∑ t_xy c†_x c_y` of spinless electrons. -/
def spinlessKinetic (t : Matrix (Fin N) (Fin N) ℝ) : PairState N :=
  dGamma annihilate (-t.map Complex.ofReal)

/-- The Hamiltonian on the matrices: `K W + W K + U ∑_x n_x W n_x`. -/
def pairHamiltonian (t : Matrix (Fin N) (Fin N) ℝ) (U : ℝ) (W : PairState N) : PairState N :=
  spinlessKinetic t * W + W * spinlessKinetic t
    + (U : ℂ) • ∑ x, spinlessDensity x * W * spinlessDensity x

theorem isAnticommuting_annihilate : IsAnticommuting (annihilate (N := N)) where
  anticomm _ _ := annihilate_anticomm _ _
  anticomm_create _ _ := annihilate_anticomm_create _ _

private theorem annihilate_mul_apply (x : Fin N) (W : PairState N) (α β : Finset (Fin N)) :
    (annihilate x * W) α β = if x ∈ α then 0 else jwSign x α * W (insert x α) β := by
  have h := annihilate_mulVec x (fun γ => W γ β) α
  simp only [mulVec, dotProduct] at h
  rw [Matrix.mul_apply, h]
  split_ifs with hx
  · rfl
  · rw [flipSite, ite_eq_right hx]

private theorem conjTranspose_annihilate_mul_apply (x : Fin N) (W : PairState N)
    (α β : Finset (Fin N)) :
    ((annihilate x)ᴴ * W) α β = if x ∈ α then jwSign x α * W (α.erase x) β else 0 := by
  have h := conjTranspose_annihilate_mulVec x (fun γ => W γ β) α
  simp only [mulVec, dotProduct] at h
  rw [Matrix.mul_apply, h]
  split_ifs with hx
  · rw [flipSite, ite_eq_left hx]
  · rfl

private theorem annihilate_transpose (x : Fin N) : (annihilate x)ᵀ = (annihilate x)ᴴ := by
  ext α β
  simp only [transpose_apply, conjTranspose_apply, annihilate, of_apply]
  rw [apply_ite star, star_zero]
  simp [jwSign]

private theorem conjTranspose_annihilate_transpose (x : Fin N) :
    ((annihilate x)ᴴ)ᵀ = annihilate x := by
  rw [← annihilate_transpose, transpose_transpose]

private theorem mul_transpose_apply (A W : PairState N) (α β : Finset (Fin N)) :
    (W * Aᵀ) α β = (A * Wᵀ) β α := by
  rw [← transpose_apply (A * Wᵀ), transpose_mul, transpose_transpose]

/-- An up annihilator acts on the rows. -/
theorem electron_zero_mulVec_ofPairs (x : Fin N) (W : PairState N) :
    electron (x, 0) *ᵥ ofPairs W = ofPairs (annihilate x * W) := by
  funext S
  rw [electron_mulVec_apply, ofPairs_apply, ofPairs_apply, annihilate_mul_apply]
  by_cases hx : x ∈ spinSet S 0
  · rw [ite_eq_left (mem_spinSet.1 hx), ite_eq_left hx, mul_zero]
  have h0 : spinSet (insert (mode (x, 0)) S) 0 = insert x (spinSet S 0) := by
    ext y
    simp [finProdFinEquiv.injective.eq_iff]
  have h1 : spinSet (insert (mode (x, 0)) S) 1 = spinSet S 1 := by
    ext y
    simp [finProdFinEquiv.injective.eq_iff]
  have hsign : jwSign (mode (x, 0)) S
      = (-1) ^ ((spinSet S 0).filter (· < x)).card
        * (-1) ^ ((spinSet S 1).filter (· < x)).card := by
    rw [jwSign, card_filter_lt_mode, pow_add]
    simp only [lt_irrefl, and_false, or_false]
  have hs : ((-1 : ℂ) ^ ((spinSet S 1).filter (· < x)).card)
      * (-1) ^ ((spinSet S 1).filter (· < x)).card = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [ite_eq_right (mt mem_spinSet.2 hx), ite_eq_right hx, h0, h1, hsign,
    exchangeSign_insert_left hx, jwSign]
  linear_combination ((-1 : ℂ) ^ ((spinSet S 0).filter (· < x)).card
    * exchangeSign (spinSet S 0) (spinSet S 1)
    * W (insert x (spinSet S 0)) (spinSet S 1)) * hs

/-- A down annihilator acts on the columns, with the parity of the up electrons. -/
theorem electron_one_mulVec_ofPairs (x : Fin N) (W : PairState N) :
    electron (x, 1) *ᵥ ofPairs W = ofPairs (parity N * W * (annihilate x)ᵀ) := by
  funext S
  have hR : (parity N * W * (annihilate x)ᵀ) (spinSet S 0) (spinSet S 1)
      = (-1) ^ (spinSet S 0).card
        * (if x ∈ spinSet S 1 then 0
          else jwSign x (spinSet S 1) * W (spinSet S 0) (insert x (spinSet S 1))) := by
    rw [mul_transpose_apply, transpose_mul, parity, diagonal_transpose, ← Matrix.mul_assoc,
      mul_diagonal, annihilate_mul_apply, mul_comm]
    rfl
  rw [electron_mulVec_apply, ofPairs_apply, ofPairs_apply, hR]
  by_cases hx : x ∈ spinSet S 1
  · rw [ite_eq_left (mem_spinSet.1 hx), ite_eq_left hx, mul_zero, mul_zero]
  have h0 : spinSet (insert (mode (x, 1)) S) 0 = spinSet S 0 := by
    ext y
    simp [finProdFinEquiv.injective.eq_iff]
  have h1 : spinSet (insert (mode (x, 1)) S) 1 = insert x (spinSet S 1) := by
    ext y
    simp [finProdFinEquiv.injective.eq_iff]
  have hsplit : ((spinSet S 0).filter fun y => y < x ∨ (y = x ∧ (0 : Fin 2) < 1)).card
      + ((spinSet S 0).filter (x < ·)).card = (spinSet S 0).card := by
    have h : ((spinSet S 0).filter fun y => y < x ∨ (y = x ∧ (0 : Fin 2) < 1))
        = (spinSet S 0).filter fun y => ¬x < y := by
      refine filter_congr fun y _ => ?_
      rw [not_lt, le_iff_lt_or_eq]
      simp
    rw [h, add_comm, card_filter_add_card_filter_not]
  have hsign : jwSign (mode (x, 1)) S
      = (-1) ^ ((spinSet S 0).filter fun y => y < x ∨ (y = x ∧ (0 : Fin 2) < 1)).card
        * (-1) ^ ((spinSet S 1).filter (· < x)).card := by
    rw [jwSign, card_filter_lt_mode, pow_add]
  rw [ite_eq_right (mt mem_spinSet.2 hx), ite_eq_right hx, h0, h1, hsign,
    exchangeSign_insert_right hx, jwSign, ← hsplit, pow_add]
  ring

theorem conjTranspose_electron_zero_mulVec_ofPairs (x : Fin N) (W : PairState N) :
    (electron (x, 0))ᴴ *ᵥ ofPairs W = ofPairs ((annihilate x)ᴴ * W) := by
  have h : ∀ W W' : PairState N, star (ofPairs W') ⬝ᵥ ((electron (x, 0))ᴴ *ᵥ ofPairs W)
      = star (ofPairs W') ⬝ᵥ ofPairs ((annihilate x)ᴴ * W) := by
    intro W W'
    rw [dotProduct_mulVec, ← star_mulVec, electron_zero_mulVec_ofPairs, star_ofPairs_dotProduct,
      star_ofPairs_dotProduct, conjTranspose_mul, Matrix.mul_assoc]
  rw [← sub_eq_zero, ← dotProduct_star_self_eq_zero]
  obtain ⟨W', hW'⟩ := ofPairs_surjective
    ((electron (x, 0))ᴴ *ᵥ ofPairs W - ofPairs ((annihilate x)ᴴ * W))
  rw [← hW']
  nth_rewrite 2 [hW']
  rw [dotProduct_sub, h, sub_self]

theorem conjTranspose_electron_one_mulVec_ofPairs (x : Fin N) (W : PairState N) :
    (electron (x, 1))ᴴ *ᵥ ofPairs W = ofPairs (parity N * W * annihilate x) := by
  have hP : (parity N)ᴴ = parity N := by
    rw [parity, diagonal_conjTranspose]
    exact congrArg _ (funext fun S => by simp)
  have h : ∀ W W' : PairState N, star (ofPairs W') ⬝ᵥ ((electron (x, 1))ᴴ *ᵥ ofPairs W)
      = star (ofPairs W') ⬝ᵥ ofPairs (parity N * W * annihilate x) := by
    intro W W'
    rw [dotProduct_mulVec, ← star_mulVec, electron_one_mulVec_ofPairs, star_ofPairs_dotProduct,
      star_ofPairs_dotProduct, conjTranspose_mul, conjTranspose_mul, hP, annihilate_transpose,
      conjTranspose_conjTranspose, Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [← sub_eq_zero, ← dotProduct_star_self_eq_zero]
  obtain ⟨W', hW'⟩ := ofPairs_surjective
    ((electron (x, 1))ᴴ *ᵥ ofPairs W - ofPairs (parity N * W * annihilate x))
  rw [← hW']
  nth_rewrite 2 [hW']
  rw [dotProduct_sub, h, sub_self]

/-- `c†_{x↑} c_{y↑}` is the hopping of the rows. -/
theorem hop_zero_mulVec_ofPairs (x y : Fin N) (W : PairState N) :
    ((electron (x, 0))ᴴ * electron (y, 0)) *ᵥ ofPairs W
      = ofPairs ((annihilate x)ᴴ * annihilate y * W) := by
  rw [← mulVec_mulVec, electron_zero_mulVec_ofPairs, conjTranspose_electron_zero_mulVec_ofPairs,
    Matrix.mul_assoc]

/-- `c†_{x↓} c_{y↓}` is the hopping of the columns. -/
theorem hop_one_mulVec_ofPairs (x y : Fin N) (W : PairState N) :
    ((electron (x, 1))ᴴ * electron (y, 1)) *ᵥ ofPairs W
      = ofPairs (W * ((annihilate x)ᴴ * annihilate y)ᵀ) := by
  have h : parity N * (parity N * W * (annihilate y)ᵀ) * annihilate x
      = W * ((annihilate x)ᴴ * annihilate y)ᵀ := by
    rw [transpose_mul, conjTranspose_annihilate_transpose]
    simp only [← Matrix.mul_assoc]
    rw [parity_mul_self, Matrix.one_mul]
  rw [← mulVec_mulVec, electron_one_mulVec_ofPairs, conjTranspose_electron_one_mulVec_ofPairs, h]

theorem density_zero_mulVec_ofPairs (x : Fin N) (W : PairState N) :
    density (x, 0) *ᵥ ofPairs W = ofPairs (spinlessDensity x * W) := by
  funext S
  rw [density_mulVec_apply, ofPairs_apply, ofPairs_apply, spinlessDensity, diagonal_mul]
  simp only [mem_spinSet]
  ring

theorem density_one_mulVec_ofPairs (x : Fin N) (W : PairState N) :
    density (x, 1) *ᵥ ofPairs W = ofPairs (W * spinlessDensity x) := by
  funext S
  rw [density_mulVec_apply, ofPairs_apply, ofPairs_apply, spinlessDensity, mul_diagonal]
  simp only [mem_spinSet]
  ring

private theorem spinlessKinetic_eq (t : Matrix (Fin N) (Fin N) ℝ) :
    spinlessKinetic t = -∑ x, ∑ y, (t x y : ℂ) • ((annihilate x)ᴴ * annihilate y) := by
  simp only [spinlessKinetic, dGamma, Matrix.neg_apply, map_apply, neg_smul, sum_neg_distrib]

theorem transpose_spinlessKinetic {t : Matrix (Fin N) (Fin N) ℝ} (ht : t.IsSymm) :
    (spinlessKinetic t)ᵀ = spinlessKinetic t := by
  have h : ∀ x y : Fin N, ((annihilate x)ᴴ * annihilate y)ᵀ
      = (annihilate y)ᴴ * annihilate x := fun x y => by
    rw [transpose_mul, conjTranspose_annihilate_transpose, annihilate_transpose]
  rw [spinlessKinetic_eq, transpose_neg, transpose_sum]
  simp only [transpose_sum, transpose_smul, h]
  rw [sum_comm]
  exact congrArg _ (sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [ht.apply x y])

/-- **The Hamiltonian on the matrices.** -/
theorem hubbard_mulVec_ofPairs {t : Matrix (Fin N) (Fin N) ℝ} (ht : t.IsSymm) (U : ℝ)
    (W : PairState N) :
    hubbard t U *ᵥ ofPairs W = ofPairs (pairHamiltonian t U W) := by
  have hup : ∑ x, ∑ y, (t x y : ℂ) • (((electron (x, 0))ᴴ * electron (y, 0)) *ᵥ ofPairs W)
      = ofPairs (-(spinlessKinetic t * W)) := by
    simp only [hop_zero_mulVec_ofPairs, spinlessKinetic_eq, Matrix.neg_mul, neg_neg,
      Matrix.sum_mul, Matrix.smul_mul, map_sum, map_smul]
  have hdown : ∑ x, ∑ y, (t x y : ℂ) • (((electron (x, 1))ᴴ * electron (y, 1)) *ᵥ ofPairs W)
      = ofPairs (-(W * spinlessKinetic t)) := by
    conv_rhs => rw [← transpose_spinlessKinetic ht]
    simp only [hop_one_mulVec_ofPairs, spinlessKinetic_eq, transpose_neg, transpose_sum,
      transpose_smul, Matrix.mul_neg, neg_neg, Matrix.mul_sum, Matrix.mul_smul, map_sum, map_smul]
  have hK : kinetic t *ᵥ ofPairs W
      = ofPairs (spinlessKinetic t * W + W * spinlessKinetic t) := by
    rw [kinetic_eq_sum, neg_mulVec]
    simp only [Fin.sum_univ_two, sum_add_distrib]
    rw [add_mulVec]
    simp only [sum_mulVec, smul_mulVec]
    rw [hup, hdown, map_neg, map_neg, ← neg_add, neg_neg, map_add]
  have hI : interaction N *ᵥ ofPairs W
      = ofPairs (∑ x, spinlessDensity x * W * spinlessDensity x) := by
    rw [interaction, sum_mulVec, map_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← mulVec_mulVec, density_one_mulVec_ofPairs, density_zero_mulVec_ofPairs,
      Matrix.mul_assoc]
  rw [hubbard, add_mulVec, smul_mulVec, hK, hI, pairHamiltonian, map_add _ (_ + _), map_smul]

end PhysicsMath.CondensedMatter.HubbardModel
