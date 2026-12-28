module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Gram determinants form a positive kernel

For vectors `F₁, …, Fₙ` and `G₁, …, Gₙ` of an inner product space, `det ⟪Fᵢ, Gⱼ⟫` is the inner
product of the exterior products `F₁ ∧ … ∧ Fₙ` and `G₁ ∧ … ∧ Gₙ`. Here only the consequence is
proved that this is a positive kernel, with the formula of Cauchy and Binet. Pure mathematics; no
physical assumption is used.

## Main results
- `factorial_mul_det_mul`: the formula of Cauchy and Binet
- `sum_det_inner_nonneg`: `∑ₐᵦ c̄ₐ cᵦ det ⟪Fₐᵢ, Fᵦⱼ⟫ ≥ 0`
-/

@[expose] public section

open Matrix Equiv Equiv.Perm
open scoped InnerProductSpace ComplexConjugate ComplexOrder

namespace PhysicsMath.Mathematics

/-- **The formula of Cauchy and Binet**: `n! det (A B) = ∑ₖ det A_k det B_k`, where `k` runs over
all choices of `n` of the intermediate indices. -/
theorem factorial_mul_det_mul {R ι : Type*} [CommRing R] [Fintype ι] {n : ℕ}
    (A : Matrix (Fin n) ι R) (B : Matrix ι (Fin n) R) :
    (n.factorial : R) * (A * B).det
      = ∑ k : Fin n → ι, (A.submatrix id k).det * (B.submatrix k id).det := by
  have h1 : (A * B).det = ∑ k : Fin n → ι, (A.submatrix id k).det * ∏ i, B (k i) i := by
    have h : ∀ σ : Perm (Fin n), ∏ i, (A * B) (σ i) i
        = ∑ k : Fin n → ι, (∏ i, A (σ i) (k i)) * ∏ i, B (k i) i := by
      intro σ
      simp only [Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ,
        Finset.prod_mul_distrib]
    simp only [det_apply', h, submatrix_apply, id, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∀ τ : Perm (Fin n), (A * B).det
      = ∑ k : Fin n → ι, (A.submatrix id k).det * ((sign τ : ℤ) * ∏ i, B (k (τ i)) i) := by
    intro τ
    rw [h1, ← Equiv.sum_comp (Equiv.arrowCongr τ.symm (Equiv.refl ι))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h3 : (A.submatrix id (k ∘ τ)).det = (sign τ : ℤ) * (A.submatrix id k).det :=
      det_permute' τ (A.submatrix id k)
    change (A.submatrix id (k ∘ τ)).det * ∏ i, B (k (τ i)) i = _
    rw [h3]
    ring
  calc (n.factorial : R) * (A * B).det = ∑ _τ : Perm (Fin n), (A * B).det := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul]
    _ = ∑ τ : Perm (Fin n), ∑ k : Fin n → ι,
          (A.submatrix id k).det * ((sign τ : ℤ) * ∏ i, B (k (τ i)) i) :=
        Finset.sum_congr rfl fun τ _ => h2 τ
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.mul_sum, det_apply' (B.submatrix k id)]
        rfl

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n : ℕ}

/-- **Gram determinants form a positive kernel**: `∑ₐᵦ c̄ₐ cᵦ det ⟪Fₐᵢ, Fᵦⱼ⟫ ≥ 0`. -/
theorem sum_det_inner_nonneg (s : Finset α) (F : α → Fin n → E) (c : α → ℂ) :
    0 ≤ ∑ a ∈ s, ∑ b ∈ s,
      conj (c a) * c b * (of fun i j => ⟪F a i, F b j⟫_ℂ).det := by
  classical
  set V := Submodule.span ℂ
    ((s.image₂ F (Finset.univ : Finset (Fin n)) : Finset E) : Set E) with hV
  have hmem : ∀ a ∈ s, ∀ i, F a i ∈ V := fun a ha i =>
    Submodule.subset_span (Finset.mem_image₂_of_mem ha (Finset.mem_univ i))
  set e := stdOrthonormalBasis ℂ V
  set M : α → Matrix (Fin (Module.finrank ℂ V)) (Fin n) ℂ :=
    fun a => of fun k j => ⟪(e k : E), F a j⟫_ℂ
  have hgram : ∀ a ∈ s, ∀ b ∈ s, (of fun i j => ⟪F a i, F b j⟫_ℂ) = (M a)ᴴ * M b := by
    intro a ha b hb
    ext i j
    have h := e.sum_inner_mul_inner (⟨F a i, hmem a ha i⟩ : V) ⟨F b j, hmem b hb j⟩
    simp only [Submodule.coe_inner] at h
    rw [of_apply, ← h, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by
      simp only [conjTranspose_apply, M, of_apply, ← starRingEnd_apply, inner_conj_symm]
  set d : (Fin n → Fin (Module.finrank ℂ V)) → ℂ :=
    fun k => ∑ a ∈ s, c a * ((M a).submatrix k id).det with hd
  have key : (n.factorial : ℂ)
      * ∑ a ∈ s, ∑ b ∈ s, conj (c a) * c b * (of fun i j => ⟪F a i, F b j⟫_ℂ).det
      = ∑ k, conj (d k) * d k := by
    have h1 : ∀ a ∈ s, ∀ b ∈ s,
        (n.factorial : ℂ) * (conj (c a) * c b * (of fun i j => ⟪F a i, F b j⟫_ℂ).det)
          = ∑ k, conj (c a * ((M a).submatrix k id).det)
              * (c b * ((M b).submatrix k id).det) := by
      intro a ha b hb
      rw [hgram a ha b hb, mul_left_comm, factorial_mul_det_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← conjTranspose_submatrix, det_conjTranspose, ← starRingEnd_apply, map_mul]
      ring
    have h2 : ∀ k, conj (d k) * d k = ∑ a ∈ s, ∑ b ∈ s,
        conj (c a * ((M a).submatrix k id).det) * (c b * ((M b).submatrix k id).det) := by
      intro k
      rw [hd, map_sum, Finset.sum_mul_sum]
    simp only [h2, Finset.mul_sum (s := s)]
    rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => h1 a ha b hb,
      Finset.sum_comm (s := Finset.univ)]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have h0 : (0 : ℂ) ≤ ∑ k, conj (d k) * d k :=
    Finset.sum_nonneg fun k _ => star_mul_self_nonneg (d k)
  have hn : (0 : ℂ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [← key] at h0
  have h3 := mul_nonneg (inv_nonneg.2 hn.le) h0
  rwa [inv_mul_cancel_left₀ hn.ne'] at h3

end PhysicsMath.Mathematics
