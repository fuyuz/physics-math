module

public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Common eigenvectors of commuting Hermitian matrices, and selection rules

Commuting Hermitian matrices have a common orthonormal basis of eigenvectors. If a Hermitian
involution `W` anticommutes with `X`, then `X` has no expectation value in an eigenvector of `W`,
and `tr (E X) = 0` for every `E` that commutes with `W`. Pure mathematics; no physical assumption
is used.

## Main results
- `exists_orthonormalBasis_of_commute`: a common orthonormal eigenbasis
- `mul_le_re_inner_of_eigenbasis`: the smallest eigenvalue bounds the quadratic form
- `dotProduct_mulVec_eq_zero_of_anticommute`, `trace_mul_eq_zero_of_anticommute`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Finset Module.End
open scoped InnerProductSpace ComplexConjugate

variable {n κ : Type*} [Fintype n] [DecidableEq n]

/-- **Commuting Hermitian matrices have a common orthonormal basis of eigenvectors.** -/
theorem exists_orthonormalBasis_of_commute (T : κ → Matrix n n ℂ) (hT : ∀ k, (T k).IsHermitian)
    (hc : ∀ k l, Commute (T k) (T l)) :
    ∃ (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (ev : κ → n → ℝ),
      ∀ k i, toEuclideanLin (T k) (b i) = (ev k i : ℂ) • b i := by
  classical
  set S : κ → EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n := fun k => toEuclideanLin (T k) with hS
  have hsymm : ∀ k, (S k).IsSymmetric := fun k => isSymmetric_toEuclideanLin_iff.2 (hT k)
  have hcomm : Pairwise (Function.onFun Commute S) := fun k l _ => by
    have h : ∀ A B : Matrix n n ℂ, toEuclideanLin (A * B)
        = toEuclideanLin A * toEuclideanLin B := fun A B =>
      LinearMap.ext fun x => by simp [toLpLin_apply, mulVec_mulVec]
    change S k * S l = S l * S k
    rw [hS]
    simp only [← h, (hc k l).eq]
  set V : (κ → ℂ) → Submodule ℂ (EuclideanSpace ℂ n) := fun χ => ⨅ k, eigenspace (S k) (χ k) with hV
  have hint := LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hsymm hcomm
  have hfin : {χ | V χ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep hint.submodule_iSupIndep
  have := hfin.fintype
  have horth : OrthogonalFamily ℂ (fun χ : {χ | V χ ≠ ⊥} => V χ.1)
      fun χ => (V χ.1).subtypeₗᵢ :=
    (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hsymm).comp Subtype.val_injective
  have htop : ⨆ χ : {χ | V χ ≠ ⊥}, V χ.1 = ⊤ := by
    rw [← hint.submodule_iSup_eq_top]
    refine le_antisymm (iSup_le fun χ => le_iSup V χ.1) (iSup_le fun χ => ?_)
    by_cases h : V χ = ⊥
    · change V χ ≤ _
      rw [h]
      exact bot_le
    · exact le_iSup (fun χ : {χ | V χ ≠ ⊥} => V χ.1) ⟨χ, h⟩
  have hint' : DirectSum.IsInternal fun χ : {χ | V χ ≠ ⊥} => V χ.1 := by
    rw [horth.isInternal_iff, htop, Submodule.top_orthogonal_eq_bot]
  have hn : Module.finrank ℂ (EuclideanSpace ℂ n) = Fintype.card n := finrank_euclideanSpace
  set e := Fintype.equivFin n
  set b := (hint'.subordinateOrthonormalBasis hn horth).reindex e.symm with hb
  set χ : n → κ → ℂ := fun i => (hint'.subordinateOrthonormalBasisIndex hn (e i) horth).1
  have hmem : ∀ k i, S k (b i) = χ i k • b i := fun k i => by
    have h := hint'.subordinateOrthonormalBasis_subordinate hn (e i) horth
    have h' : b i ∈ V (χ i) := by
      rw [hb, OrthonormalBasis.reindex_apply, Equiv.symm_symm]
      exact h
    exact mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 h' k)
  have hreal : ∀ k i, ((χ i k).re : ℂ) = χ i k := fun k i => by
    have hev : HasEigenvalue (S k) (χ i k) :=
      hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.2 (hmem k i), b.orthonormal.ne_zero i⟩
    exact Complex.conj_eq_iff_re.1 (LinearMap.IsSymmetric.conj_eigenvalue_eq_self (hsymm k) hev)
  exact ⟨b, fun k i => (χ i k).re, fun k i => by rw [hreal]; exact hmem k i⟩

/-- **The smallest eigenvalue of an orthonormal eigenbasis bounds the quadratic form.** -/
theorem mul_le_re_inner_of_eigenbasis {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Fintype ι] (b : OrthonormalBasis ι ℂ E) {A : E →ₗ[ℂ] E} (hA : A.IsSymmetric) {ev : ι → ℝ}
    (h : ∀ i, A (b i) = (ev i : ℂ) • b i) {m : ℝ} (hm : ∀ i, m ≤ ev i) (φ : E) :
    m * ‖φ‖ ^ 2 ≤ (⟪φ, A φ⟫_ℂ).re := by
  have hterm : ∀ i, ⟪φ, b i⟫_ℂ * ⟪b i, A φ⟫_ℂ = ((ev i * ‖⟪b i, φ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    rw [← hA, h, inner_smul_left, Complex.conj_ofReal, mul_left_comm, ← inner_conj_symm φ,
      Complex.conj_mul']
    push_cast
    ring
  rw [← b.sum_inner_mul_inner φ (A φ), sum_congr rfl fun i _ => hterm i, ← Complex.ofReal_sum,
    Complex.ofReal_re, ← b.sum_sq_norm_inner_right φ, mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hm i) (sq_nonneg _)

/-! ### Selection rules -/

variable {W X E : Matrix n n ℂ}

/-- **A selection rule**: if the Hermitian involution `W` anticommutes with `X`, then
`⟨ψ, X ψ⟩ = 0` for every eigenvector `ψ` of `W`. -/
theorem dotProduct_mulVec_eq_zero_of_anticommute (hW : W.IsHermitian) (hW2 : W * W = 1)
    (hWX : W * X = -(X * W)) {ψ : n → ℂ} {w : ℂ} (hψ : W *ᵥ ψ = w • ψ) :
    star ψ ⬝ᵥ X *ᵥ ψ = 0 := by
  rcases eq_or_ne ψ 0 with rfl | h0
  · simp
  have hw : w * w = 1 := by
    have h : (w * w) • ψ = (1 : ℂ) • ψ := by
      rw [one_smul, mul_smul, ← hψ, ← mulVec_smul, ← hψ, mulVec_mulVec, hW2, one_mulVec]
    exact smul_left_injective ℂ h0 h
  have hws : star w = w := by
    rcases mul_self_eq_one_iff.1 hw with rfl | rfl <;> simp
  have h1 : star ψ ⬝ᵥ (W * X) *ᵥ ψ = w * (star ψ ⬝ᵥ X *ᵥ ψ) := by
    have h : star ψ ᵥ* W = w • star ψ := by
      rw [← hW.eq, ← star_mulVec, hψ, star_smul, hws]
    rw [← mulVec_mulVec, dotProduct_mulVec, h, smul_dotProduct, smul_eq_mul]
  have h2 : star ψ ⬝ᵥ (W * X) *ᵥ ψ = -(w * (star ψ ⬝ᵥ X *ᵥ ψ)) := by
    rw [hWX, neg_mulVec, ← mulVec_mulVec, hψ, mulVec_smul, dotProduct_neg, dotProduct_smul,
      smul_eq_mul]
  have h3 : w * (star ψ ⬝ᵥ X *ᵥ ψ) = 0 := CharZero.eq_neg_self_iff.1 (h1.symm.trans h2)
  exact (mul_eq_zero.1 h3).resolve_left (left_ne_zero_of_mul_eq_one hw)

/-- **The same for traces**: if `E` commutes with the involution `W` and `X` anticommutes with it,
then `tr (E X) = 0`. -/
theorem trace_mul_eq_zero_of_anticommute (hW2 : W * W = 1) (hWE : Commute W E)
    (hWX : W * X = -(X * W)) : (E * X).trace = 0 := by
  have h : (E * X).trace = -(E * X).trace := by
    calc (E * X).trace = (W * (W * (E * X))).trace := by
          rw [← Matrix.mul_assoc, hW2, Matrix.one_mul]
      _ = (W * (E * X) * W).trace := trace_mul_comm _ _
      _ = -(E * X * (W * W)).trace := by
          rw [← Matrix.mul_assoc W, hWE.eq, Matrix.mul_assoc E, hWX, Matrix.mul_neg,
            Matrix.neg_mul, trace_neg]
          simp only [Matrix.mul_assoc]
      _ = -(E * X).trace := by rw [hW2, Matrix.mul_one]
  exact CharZero.eq_neg_self_iff.1 h

end PhysicsMath.Mathematics
