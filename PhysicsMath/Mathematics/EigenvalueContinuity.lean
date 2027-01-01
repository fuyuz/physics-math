module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix

/-!
# Perturbation of the ordered eigenvalues of Hermitian matrices

The eigenvalues `λ₀ ≥ λ₁ ≥ …` of a Hermitian matrix (`Matrix.IsHermitian.eigenvalues₀`) move by
at most `c` if the quadratic form of the matrix moves by at most `c` on unit vectors (Weyl's
inequality). Consequently each ordered eigenvalue of a continuous family is continuous.

## Main results
- `eigenvalues₀_sub_le`: **Weyl's inequality** `λᵢ(A) - λᵢ(B) ≤ max ⟨x, (A - B) x⟩`
- `abs_eigenvalues₀_sub_le`: `|λᵢ(A) - λᵢ(B)| ≤ ∑ |A - B|`
- `continuous_eigenvalues₀`

## References
- H. Weyl, *Das asymptotische Verteilungsgesetz der Eigenwerte linearer partieller
  Differentialgleichungen*, Math. Ann. **71**, 441 (1912)
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Finset Module
open scoped ComplexConjugate InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}

/-- The eigenvector belonging to the `j`-th largest eigenvalue, as a basis. -/
private noncomputable def orderedBasis (hA : A.IsHermitian) :
    OrthonormalBasis (Fin (Fintype.card ι)) ℂ (EuclideanSpace ℂ ι) :=
  hA.eigenvectorBasis.reindex (Fintype.equivOfCardEq (Fintype.card_fin _)).symm

private theorem toEuclideanLin_orderedBasis (hA : A.IsHermitian) (j : Fin (Fintype.card ι)) :
    toEuclideanLin A (orderedBasis hA j) = (hA.eigenvalues₀ j : ℂ) • orderedBasis hA j := by
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have he : hA.eigenvalues (e j) = hA.eigenvalues₀ j := by
    rw [IsHermitian.eigenvalues, Equiv.symm_apply_apply]
  have hb : orderedBasis hA j = hA.eigenvectorBasis (e j) := by
    simp [orderedBasis, e]
  rw [hb, ← he]
  apply (WithLp.ofLp_injective 2)
  rw [ofLp_toLpLin, WithLp.ofLp_smul, Complex.coe_smul]
  exact hA.mulVec_eigenvectorBasis (e j)

/-- The quadratic form in the eigenbasis. -/
private theorem re_inner_eq_sum (hA : A.IsHermitian) (x : EuclideanSpace ℂ ι) :
    (⟪x, toEuclideanLin A x⟫_ℂ).re
      = ∑ j, hA.eigenvalues₀ j * ‖⟪orderedBasis hA j, x⟫_ℂ‖ ^ 2 := by
  conv_lhs => arg 1; arg 3; arg 2; rw [← (orderedBasis hA).sum_repr' x]
  rw [map_sum, inner_sum, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, toEuclideanLin_orderedBasis, smul_smul, inner_smul_right,
    ← inner_conj_symm x (orderedBasis hA j), mul_right_comm, Complex.mul_conj,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq, mul_comm]

omit [DecidableEq ι] in
/-- The coefficients of a vector of the span of some basis vectors vanish elsewhere. -/
private theorem inner_eq_zero_of_mem_span {m : Type*} [Fintype m]
    (b : OrthonormalBasis m ℂ (EuclideanSpace ℂ ι)) {s : Set m} {x : EuclideanSpace ℂ ι}
    (hx : x ∈ Submodule.span ℂ (b '' s)) {j : m} (hj : j ∉ s) : ⟪b j, x⟫_ℂ = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, hi, rfl⟩ := hy
    exact b.orthonormal.2 fun h : j = i => hj (h ▸ hi)
  | zero => exact inner_zero_right _
  | add y z _ _ hy hz => rw [inner_add_right, hy, hz, add_zero]
  | smul c y _ hy => rw [inner_smul_right, hy, mul_zero]

omit [DecidableEq ι] in
private theorem finrank_span_image {m : Type*} [Fintype m]
    (b : OrthonormalBasis m ℂ (EuclideanSpace ℂ ι)) (s : Finset m) :
    finrank ℂ (Submodule.span ℂ (b '' s)) = s.card := by
  have hli : LinearIndependent ℂ fun i : s => b i :=
    b.orthonormal.linearIndependent.comp _ Subtype.val_injective
  have h := finrank_span_eq_card hli
  rw [Fintype.card_coe] at h
  rw [← h, Set.image_eq_range]
  rfl

/-- **Weyl's inequality**: if `⟨x, (A - B) x⟩ ≤ c ⟨x, x⟩` then `λᵢ(A) - λᵢ(B) ≤ c`. -/
theorem eigenvalues₀_sub_le (hA : A.IsHermitian) (hB : B.IsHermitian) {c : ℝ}
    (h : ∀ x : EuclideanSpace ℂ ι, (⟪x, toEuclideanLin (A - B) x⟫_ℂ).re ≤ c * ‖x‖ ^ 2)
    (i : Fin (Fintype.card ι)) : hA.eigenvalues₀ i - hB.eigenvalues₀ i ≤ c := by
  set V := Submodule.span ℂ (orderedBasis hA '' (Iic i : Finset _)) with hV
  set W := Submodule.span ℂ (orderedBasis hB '' (Ici i : Finset _)) with hW
  have hne : V ⊓ W ≠ ⊥ := by
    intro hbot
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq V W
    rw [hbot, finrank_bot, add_zero, hV, hW, finrank_span_image, finrank_span_image,
      Fin.card_Iic, Fin.card_Ici] at h1
    have h2 := Submodule.finrank_le (V ⊔ W)
    rw [finrank_euclideanSpace] at h2
    rw [← hV, ← hW] at h1
    have := i.isLt
    omega
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hne
  have norm : ∀ b : OrthonormalBasis (Fin (Fintype.card ι)) ℂ (EuclideanSpace ℂ ι),
      ∑ j, ‖⟪b j, x⟫_ℂ‖ ^ 2 = ‖x‖ ^ 2 := fun b => b.sum_sq_norm_inner_right x
  have low : hA.eigenvalues₀ i * ‖x‖ ^ 2 ≤ (⟪x, toEuclideanLin A x⟫_ℂ).re := by
    rw [re_inner_eq_sum hA, ← norm (orderedBasis hA), mul_sum]
    refine sum_le_sum fun j _ => ?_
    by_cases hj : j ≤ i
    · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hj) (sq_nonneg _)
    · rw [inner_eq_zero_of_mem_span _ hx.1 (by simpa using hj)]
      simp
  have up : (⟪x, toEuclideanLin B x⟫_ℂ).re ≤ hB.eigenvalues₀ i * ‖x‖ ^ 2 := by
    rw [re_inner_eq_sum hB, ← norm (orderedBasis hB), mul_sum]
    refine sum_le_sum fun j _ => ?_
    by_cases hj : i ≤ j
    · exact mul_le_mul_of_nonneg_right (hB.eigenvalues₀_antitone hj) (sq_nonneg _)
    · rw [inner_eq_zero_of_mem_span _ hx.2 (by simpa using hj)]
      simp
  have hd := h x
  rw [map_sub, LinearMap.sub_apply, inner_sub_right, Complex.sub_re] at hd
  have pos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx0) 2
  exact le_of_mul_le_mul_right (by rw [sub_mul]; linarith) pos

/-- The quadratic form of a matrix is bounded by the sum of the moduli of its entries. -/
theorem abs_re_inner_toEuclideanLin_le (A : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    |(⟪x, toEuclideanLin A x⟫_ℂ).re| ≤ (∑ i, ∑ j, ‖A i j‖) * ‖x‖ ^ 2 := by
  have hx : ∀ i, ‖x i‖ ≤ ‖x‖ := fun i => PiLp.norm_apply_le x i
  have h : ⟪x, toEuclideanLin A x⟫_ℂ = ∑ i, ∑ j, A i j * x j * conj (x i) := by
    rw [PiLp.inner_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [ofLp_toLpLin, RCLike.inner_apply, mulVec, dotProduct, sum_mul]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [h, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_mul, RCLike.norm_conj, mul_assoc, sq]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hx j) (hx i) (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)

/-- The ordered eigenvalues move by at most the sum of the moduli of the changes of the
entries. -/
theorem abs_eigenvalues₀_sub_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i : Fin (Fintype.card ι)) :
    |hA.eigenvalues₀ i - hB.eigenvalues₀ i| ≤ ∑ a, ∑ b, ‖(A - B) a b‖ := by
  rw [abs_sub_le_iff]
  constructor
  · exact eigenvalues₀_sub_le hA hB
      (fun x => (le_abs_self _).trans (abs_re_inner_toEuclideanLin_le _ x)) i
  · refine eigenvalues₀_sub_le hB hA (fun x => ?_) i
    refine (le_abs_self _).trans ((abs_re_inner_toEuclideanLin_le _ x).trans_eq ?_)
    simp only [Matrix.sub_apply, norm_sub_rev]

/-- **Each ordered eigenvalue of a continuous family of Hermitian matrices is continuous.** -/
theorem continuous_eigenvalues₀ {X : Type*} [TopologicalSpace X] {M : X → Matrix ι ι ℂ}
    (hM : ∀ x, (M x).IsHermitian) (hc : Continuous M) (i : Fin (Fintype.card ι)) :
    Continuous fun x => (hM x).eigenvalues₀ i := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h : Continuous fun y => ∑ a, ∑ b, ‖(M y - M x) a b‖ :=
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      ((hc.sub continuous_const).matrix_elem a b).norm
  have h0 := h.tendsto x
  simp only [sub_self, Matrix.zero_apply, norm_zero, sum_const_zero] at h0
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun y => abs_eigenvalues₀_sub_le (hM y) (hM x) i) h0)

end PhysicsMath.Mathematics
