module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The factorization of Autonne and Takagi

Every complex symmetric matrix is `M = U D Uᵀ` with a unitary `U` and a diagonal `D` with entries
`≥ 0`. The columns `v` of `U` satisfy `M v* = σ v`. Such a vector exists in every subspace that
`v ↦ M v*` leaves invariant: for an eigenvector `w` of `M Mᴴ` with the eigenvalue `σ²` take
`M w* + σ w`, or `i w` if that vanishes. The orthogonal complement of such vectors is invariant.

## Main results
- `exists_unitary_diagonal_transpose`: the factorization
-/

@[expose] public section

open Matrix Complex Module
open scoped ComplexConjugate ComplexOrder InnerProductSpace

namespace PhysicsMath.Mathematics

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Autonne–Takagi factorization** of a complex symmetric matrix: `M = U diag(d) Uᵀ` with a
unitary `U` and `d ≥ 0`. -/
theorem exists_unitary_diagonal_transpose {M : Matrix n n ℂ} (hM : Mᵀ = M) :
    ∃ (U : Matrix n n ℂ) (d : n → ℝ), U ∈ unitaryGroup n ℂ ∧ (∀ i, 0 ≤ d i) ∧
      M = U * diagonal (fun i => (d i : ℂ)) * Uᵀ := by
  set T : EuclideanSpace ℂ n → EuclideanSpace ℂ n := fun v =>
    WithLp.toLp 2 (M *ᵥ star v.ofLp) with hT
  have T_add : ∀ x y, T (x + y) = T x + T y := fun x y => by
    simp only [hT, WithLp.ofLp_add, star_add, mulVec_add, WithLp.toLp_add]
  have T_smul : ∀ (c : ℂ) x, T (c • x) = conj c • T x := fun c x => by
    simp only [hT, WithLp.ofLp_smul, star_smul, mulVec_smul, WithLp.toLp_smul, star_def]
  set A := Matrix.toEuclideanLin (M * Mᴴ) with hA
  have hMH : Mᴴ = M.map conj := by
    rw [conjTranspose, hM]
    rfl
  have TT : ∀ x, T (T x) = A x := fun x => by
    have h : star (M *ᵥ star x.ofLp) = Mᴴ *ᵥ x.ofLp := by
      rw [hMH]
      ext i
      simp only [Pi.star_apply, mulVec, dotProduct, star_sum, star_mul', map_apply,
        star_def, conj_conj]
    simp only [hT, hA, toLpLin_apply, h, mulVec_mulVec]
  have hpos : (M * Mᴴ).PosSemidef := posSemidef_self_mul_conjTranspose M
  have hApos : A.IsPositive := isPositive_toEuclideanLin_iff.2 hpos
  -- Symmetry of `M`: the orthogonal complement of the vectors found so far is invariant.
  have swap : ∀ x y, ⟪x, T y⟫_ℂ = ⟪y, T x⟫_ℂ := fun x y => by
    simp only [hT, EuclideanSpace.inner_eq_star_dotProduct]
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm (M *ᵥ _)]
  have step : ∀ k, k ≤ Fintype.card n → ∃ (v : Fin k → EuclideanSpace ℂ n) (σ : Fin k → ℝ),
      Orthonormal ℂ v ∧ (∀ i, 0 ≤ σ i) ∧ ∀ i, T (v i) = (σ i : ℂ) • v i := by
    intro k
    induction k with
    | zero =>
      exact fun _ => ⟨finZeroElim, finZeroElim, ⟨fun i => i.elim0, fun i => i.elim0⟩,
        fun i => i.elim0, fun i => i.elim0⟩
    | succ k ih =>
      intro hk
      obtain ⟨v, σ, hv, hσ, hTv⟩ := ih (Nat.le_of_succ_le hk)
      set W := (Submodule.span ℂ (Set.range v))ᗮ with hW
      have memW : ∀ x, x ∈ W ↔ ∀ i, ⟪v i, x⟫_ℂ = 0 := by
        intro x
        constructor
        · exact fun hx i => hx _ (Submodule.subset_span ⟨i, rfl⟩)
        · intro h u hu
          induction hu using Submodule.span_induction with
          | mem u hu =>
            obtain ⟨i, rfl⟩ := hu
            exact h i
          | zero => exact inner_zero_left _
          | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
          | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
      have hTW : ∀ x ∈ W, T x ∈ W := by
        intro x hx
        rw [memW] at hx ⊢
        intro i
        rw [swap, hTv, inner_smul_right, ← inner_conj_symm, hx i, map_zero, mul_zero]
      have hAW : ∀ x ∈ W, A x ∈ W := fun x hx => TT x ▸ hTW _ (hTW x hx)
      have hdim : 0 < finrank ℂ W := by
        have h1 : finrank ℂ (Submodule.span ℂ (Set.range v)) = k := by
          rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_fin]
        have h2 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℂ (Set.range v))
        rw [h1, finrank_euclideanSpace, ← hW] at h2
        omega
      have hres := hApos.isSymmetric.restrict_invariant hAW
      set w := hres.eigenvectorBasis rfl ⟨0, hdim⟩ with hw
      set lam := hres.eigenvalues rfl ⟨0, hdim⟩ with hlam
      have hAw : A w = (lam : ℂ) • (w : EuclideanSpace ℂ n) :=
        congrArg Subtype.val (hres.apply_eigenvectorBasis rfl ⟨0, hdim⟩)
      have hw1 : ‖(w : EuclideanSpace ℂ n)‖ = 1 := (hres.eigenvectorBasis rfl).orthonormal.1 _
      have hw0 : (w : EuclideanSpace ℂ n) ≠ 0 := fun h => by
        rw [h, norm_zero] at hw1
        exact zero_ne_one hw1
      have hlam0 : 0 ≤ lam := by
        have h : 0 ≤ RCLike.re ⟪A w, (w : EuclideanSpace ℂ n)⟫_ℂ :=
          hApos.re_inner_nonneg_left _
        rw [hAw, inner_smul_left, conj_ofReal, inner_self_eq_norm_sq_to_K, hw1] at h
        simpa using h
      set s := √lam with hs
      have hss : (s : ℂ) * s = lam := by rw [← ofReal_mul, Real.mul_self_sqrt hlam0]
      -- A vector with `T u = s u` in `W`.
      obtain ⟨u, huW, hu0, huT⟩ : ∃ u ∈ W, u ≠ 0 ∧ T u = (s : ℂ) • u := by
        by_cases h0 : T w + (s : ℂ) • (w : EuclideanSpace ℂ n) = 0
        · refine ⟨I • (w : EuclideanSpace ℂ n), W.smul_mem _ w.2,
            smul_ne_zero I_ne_zero hw0, ?_⟩
          rw [T_smul, eq_neg_of_add_eq_zero_left h0, conj_I, smul_neg, neg_smul, neg_neg,
            smul_comm]
        · refine ⟨_, W.add_mem (hTW _ w.2) (W.smul_mem _ w.2), h0, ?_⟩
          rw [T_add, T_smul, conj_ofReal, TT, hAw, ← hss, smul_add, smul_smul, add_comm]
      set c : ℂ := ((‖u‖⁻¹ : ℝ) : ℂ) with hc
      have hcu : ‖c • u‖ = 1 := by
        rw [hc, norm_smul, norm_real, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)]
      have hcuW : ∀ i, ⟪v i, c • u⟫_ℂ = 0 := (memW _).1 (W.smul_mem _ huW)
      refine ⟨Fin.cons (c • u) v, Fin.cons s σ, ?_, ?_, ?_⟩
      · refine ⟨fun i => ?_, fun i j hij => ?_⟩
        · induction i using Fin.cases with
          | zero => simpa only [Fin.cons_zero] using hcu
          | succ i => simpa only [Fin.cons_succ] using hv.1 i
        · induction i using Fin.cases with
          | zero =>
            induction j using Fin.cases with
            | zero => exact absurd rfl hij
            | succ j =>
              simp only [Fin.cons_zero, Fin.cons_succ]
              rw [← inner_conj_symm, hcuW, map_zero]
          | succ i =>
            induction j using Fin.cases with
            | zero => simpa only [Fin.cons_zero, Fin.cons_succ] using hcuW i
            | succ j =>
              simpa only [Fin.cons_succ] using hv.2 fun h => hij (congrArg Fin.succ h)
      · intro i
        induction i using Fin.cases with
        | zero => simpa only [Fin.cons_zero] using Real.sqrt_nonneg _
        | succ i => simpa only [Fin.cons_succ] using hσ i
      · intro i
        induction i using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero]
          rw [T_smul, huT, hc, conj_ofReal, smul_comm]
        | succ i => simpa only [Fin.cons_succ] using hTv i
  obtain ⟨v, σ, hv, hσ, hTv⟩ := step _ le_rfl
  set e := Fintype.equivFin n with he
  have hon : Orthonormal ℂ (fun i => v (e i)) := hv.comp _ e.injective
  set b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n) := OrthonormalBasis.mk hon
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank' finrank_euclideanSpace.symm).ge with hb
  set U : Matrix n n ℂ := (EuclideanSpace.basisFun n ℂ).toBasis.toMatrix b.toBasis with hUdef
  have hU : U ∈ unitaryGroup n ℂ :=
    (EuclideanSpace.basisFun n ℂ).toMatrix_orthonormalBasis_mem_unitary b
  have hUapp : ∀ k i, U k i = v (e i) k := fun k i => by
    have h : b i = v (e i) := by rw [hb, OrthonormalBasis.coe_mk]
    rw [← h]
    rfl
  have hMU : M * U.map conj = U * diagonal (fun i => (σ (e i) : ℂ)) := by
    ext k i
    have h := congrArg (fun x : EuclideanSpace ℂ n => x k) (hTv (e i))
    simp only [hT, PiLp.smul_apply, smul_eq_mul] at h
    rw [mul_diagonal, hUapp, mul_comm _ (σ (e i) : ℂ), ← h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_apply, hUapp, Pi.star_apply, star_def]
  refine ⟨U, fun i => σ (e i), hU, fun i => hσ _, ?_⟩
  have hUU : U.map conj * Uᵀ = 1 := by
    have h := congrArg transpose (mem_unitaryGroup_iff.1 hU)
    rw [transpose_mul, transpose_one] at h
    have e' : (star U)ᵀ = U.map conj := by
      ext i j
      rfl
    rwa [e'] at h
  rw [← hMU, Matrix.mul_assoc, hUU, Matrix.mul_one]

end PhysicsMath.Mathematics
