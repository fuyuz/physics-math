module

public import PhysicsMath.Mathematics.Antiunitary
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Antiunitary operators that square to one

An antiunitary operator `Θ` with `Θ² = 1` on a finite-dimensional space is a complex conjugation:
there is an orthonormal basis of fixed vectors. In such a basis an operator that commutes with `Θ`
has a real matrix, and `Θ X Θ⁻¹ = X†` means that the matrix of `X` is symmetric. Pure linear
algebra; no physical assumption is used.

## Main results
- `exists_orthonormalBasis_apply_eq_self`: the basis of fixed vectors
- `forall_commute_iff_im_inner_apply_eq_zero`: commuting with `Θ` means a real matrix
- `antiConj_eq_adjoint_iff`: `Θ X Θ⁻¹ = X†` means a symmetric matrix
-/

@[expose] public section

open Module
open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
variable (Θ : H ≃ₗᵢ⋆[ℂ] H)

/-- **An antiunitary operator with `Θ² = 1` has an orthonormal basis of fixed vectors.** -/
theorem exists_orthonormalBasis_apply_eq_self (h2 : ∀ x, Θ (Θ x) = x) :
    ∃ b : OrthonormalBasis (Fin (finrank ℂ H)) ℂ H, ∀ i, Θ (b i) = b i := by
  classical
  set P : ℕ → Prop := fun n => ∃ v : Fin n → H, Orthonormal ℂ v ∧ ∀ i, Θ (v i) = v i with hP
  have h0 : P 0 := ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
  set n := Nat.findGreatest P (finrank ℂ H) with hn
  obtain ⟨v, hv, hfix⟩ : P n := Nat.findGreatest_spec (Nat.zero_le _) h0
  have hcard : ∀ {m} {w : Fin m → H}, Orthonormal ℂ w → m ≤ finrank ℂ H := fun hw => by
    simpa using hw.linearIndependent.fintype_card_le_finrank
  have htop : Submodule.span ℂ (Set.range v) = ⊤ := by
    by_contra hne
    obtain ⟨w, hw, hw0⟩ : ∃ w ∈ (Submodule.span ℂ (Set.range v))ᗮ, w ≠ 0 :=
      (Submodule.ne_bot_iff _).1 (mt Submodule.orthogonal_eq_bot_iff.1 hne)
    have hwv : ∀ i, ⟪v i, w⟫_ℂ = 0 := fun i => hw _ (Submodule.subset_span ⟨i, rfl⟩)
    have hΘw : ∀ i, ⟪v i, Θ w⟫_ℂ = 0 := fun i => by
      rw [← hfix i, inner_antiunitary, ← inner_conj_symm, hwv, map_zero]
    obtain ⟨u, hu0, hufix, huv⟩ : ∃ u : H, u ≠ 0 ∧ Θ u = u ∧ ∀ i, ⟪v i, u⟫_ℂ = 0 := by
      by_cases h : w + Θ w = 0
      · refine ⟨Complex.I • w, smul_ne_zero Complex.I_ne_zero hw0, ?_,
          fun i => by rw [inner_smul_right, hwv, mul_zero]⟩
        rw [Θ.map_smulₛₗ, Complex.conj_I, eq_neg_of_add_eq_zero_right h, smul_neg, neg_smul,
          neg_neg]
      · exact ⟨w + Θ w, h, by rw [map_add, h2, add_comm],
          fun i => by rw [inner_add_right, hwv, hΘw, add_zero]⟩
    set u' : H := ((‖u‖⁻¹ : ℝ) : ℂ) • u with hu'
    have hu'1 : ‖u'‖ = 1 := by
      rw [hu', norm_smul, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)]
    have hu'v : ∀ i, ⟪v i, u'⟫_ℂ = 0 := fun i => by
      rw [hu', inner_smul_right, huv, mul_zero]
    have hw' : Orthonormal ℂ (Fin.cons u' v : Fin (n + 1) → H) := by
      refine ⟨Fin.cases hu'1 hv.1, fun i j hij => ?_⟩
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => rw [Fin.cons_zero, Fin.cons_succ, ← inner_conj_symm, hu'v, map_zero]
      | succ i =>
        induction j using Fin.cases with
        | zero => rw [Fin.cons_zero, Fin.cons_succ, hu'v]
        | succ j =>
          rw [Fin.cons_succ, Fin.cons_succ]
          exact hv.2 fun h => hij (by rw [h])
    have hPs : P (n + 1) := by
      refine ⟨_, hw', Fin.cases ?_ fun i => ?_⟩
      · rw [Fin.cons_zero, hu', Θ.map_smulₛₗ, Complex.conj_ofReal, hufix]
      · rw [Fin.cons_succ, hfix]
    exact Nat.findGreatest_is_greatest (hn ▸ Nat.lt_succ_self n) (hcard hw') hPs
  have hnd : n = finrank ℂ H := by
    have h := finrank_span_eq_card hv.linearIndependent
    rw [htop, finrank_top, Fintype.card_fin] at h
    exact h.symm
  refine ⟨(OrthonormalBasis.mk hv htop.ge).reindex (finCongr hnd), fun i => ?_⟩
  rw [OrthonormalBasis.reindex_apply, OrthonormalBasis.coe_mk, hfix]

variable {Θ} {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℂ H}

omit [FiniteDimensional ℂ H] in
/-- `⟪b i, Θ x⟫ = conj ⟪b i, x⟫` for a fixed vector `b i`. -/
theorem inner_apply_antiunitary_of_fixed (hb : ∀ i, Θ (b i) = b i) (i : ι) (x : H) :
    ⟪b i, Θ x⟫_ℂ = conj ⟪b i, x⟫_ℂ := by
  rw [inner_conj_symm]
  conv_lhs => rw [← hb i]
  rw [inner_antiunitary]

omit [FiniteDimensional ℂ H] in
/-- **An operator commutes with `Θ` if and only if its matrix in a basis of fixed vectors is
real.** -/
theorem forall_commute_iff_im_inner_apply_eq_zero (hb : ∀ i, Θ (b i) = b i) (X : H →L[ℂ] H) :
    (∀ x, Θ (X x) = X (Θ x)) ↔ ∀ i j, (⟪b i, X (b j)⟫_ℂ).im = 0 := by
  constructor
  · intro h i j
    rw [← Complex.conj_eq_iff_im, ← inner_apply_antiunitary_of_fixed hb, h, hb]
  · intro h x
    have hj : ∀ j, Θ (X (b j)) = X (b j) := fun j => by
      rw [← b.sum_repr' (Θ (X (b j)))]
      conv_rhs => rw [← b.sum_repr' (X (b j))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_apply_antiunitary_of_fixed hb, Complex.conj_eq_iff_im.2 (h i j)]
    rw [← b.sum_repr' x]
    simp only [map_sum, map_smul, Θ.map_smulₛₗ, hj, hb]

omit [FiniteDimensional ℂ H] in
/-- **`Θ X Θ⁻¹ = X†` if and only if the matrix of `X` in a basis of fixed vectors is
symmetric.** -/
theorem antiConj_eq_adjoint_iff [CompleteSpace H] (hb : ∀ i, Θ (b i) = b i) (X : H →L[ℂ] H) :
    antiConj Θ X = X.adjoint ↔ ∀ i j, ⟪b i, X (b j)⟫_ℂ = ⟪b j, X (b i)⟫_ℂ := by
  have hsymm : ∀ j, Θ.symm (b j) = b j := fun j => by
    conv_lhs => rw [← hb j]
    rw [Θ.symm_apply_apply]
  have h1 : ∀ i j, ⟪b i, antiConj Θ X (b j)⟫_ℂ = conj ⟪b i, X (b j)⟫_ℂ := fun i j => by
    rw [antiConj_apply, hsymm, inner_apply_antiunitary_of_fixed hb]
  have h3 : ∀ i j, ⟪b i, X.adjoint (b j)⟫_ℂ = conj ⟪b j, X (b i)⟫_ℂ := fun i j => by
    rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
  constructor
  · intro h i j
    have := h1 i j
    rw [h, h3] at this
    exact ((starRingEnd ℂ).injective this).symm
  · intro h
    refine ContinuousLinearMap.coe_injective (b.toBasis.ext fun j => ?_)
    rw [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
      ← b.sum_repr' (antiConj Θ X (b j))]
    conv_rhs => rw [← b.sum_repr' (X.adjoint (b j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1, h3, h]

end PhysicsMath.Mathematics
