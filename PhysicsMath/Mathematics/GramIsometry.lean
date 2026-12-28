module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Isometries given on a total family

A family of vectors with dense span determines an operator. Two facts that are used to construct
operators and to prove their continuity. Pure mathematics; no physical assumption is used.

## Main definitions
- `unitaryOfInnerEq v w`: the unitary operator that maps `v i` to `w i`, if the two families
  have the same inner products and dense spans

## Main results
- `exists_linearIsometry_of_inner_eq`: the linear isometry with `v i ↦ w i`
- `tendsto_apply_of_dense_span`: bounded operators that converge on a total set converge
  everywhere
- `continuous_apply_of_dense_span`: strong continuity on a total set
- `tendsto_inner_apply_of_dense_span`: weak limits of bounded operators on a total set
-/

@[expose] public section

open Filter Submodule Set
open scoped InnerProductSpace Topology

namespace PhysicsMath.Mathematics

variable {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- If `v` has a dense span and `w` has the same inner products as `v`, then there is a linear
isometry with `v i ↦ w i`. -/
theorem exists_linearIsometry_of_inner_eq [CompleteSpace E] [CompleteSpace F] {v : ι → E}
    {w : ι → F} (hv : Dense (span ℂ (range v) : Set E))
    (h : ∀ i j, ⟪w i, w j⟫_ℂ = ⟪v i, v j⟫_ℂ) : ∃ V : E →ₗᵢ[ℂ] F, ∀ i, V (v i) = w i := by
  have hd : DenseRange (Finsupp.linearCombination ℂ v) := by
    rwa [DenseRange, ← LinearMap.coe_range, Finsupp.range_linearCombination]
  have hn : ∀ x, ‖Finsupp.linearCombination ℂ w x‖ = ‖Finsupp.linearCombination ℂ v x‖ := by
    intro x
    simp only [@norm_eq_sqrt_re_inner ℂ, Finsupp.linearCombination_apply, Finsupp.sum,
      sum_inner, inner_sum, inner_smul_left, inner_smul_right, h]
  refine ⟨(Finsupp.linearCombination ℂ w).extendOfIsometry hd hn, fun i => ?_⟩
  simpa using (Finsupp.linearCombination ℂ w).extendOfIsometry_eq hd hn (Finsupp.single i 1)

variable [CompleteSpace E] [CompleteSpace F] {v : ι → E} {w : ι → F}
  (hv : Dense (span ℂ (range v) : Set E)) (hw : Dense (span ℂ (range w) : Set F))
  (h : ∀ i j, ⟪w i, w j⟫_ℂ = ⟪v i, v j⟫_ℂ)

/-- The unitary operator that maps `v i` to `w i`. -/
noncomputable def unitaryOfInnerEq : E ≃ₗᵢ[ℂ] F :=
  .ofSurjective (exists_linearIsometry_of_inner_eq hv h).choose <| by
    set V := (exists_linearIsometry_of_inner_eq hv h).choose with hV
    have hsub : span ℂ (range w) ≤ LinearMap.range V.toLinearMap := by
      rw [span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨v i, (exists_linearIsometry_of_inner_eq hv h).choose_spec i⟩
    have hc : IsClosed (range V) := V.isometry.isClosedEmbedding.isClosed_range
    rw [← range_eq_univ, ← hc.closure_eq]
    exact (hw.mono hsub).closure_eq

@[simp]
theorem unitaryOfInnerEq_apply (i : ι) : unitaryOfInnerEq hv hw h (v i) = w i :=
  (exists_linearIsometry_of_inner_eq hv h).choose_spec i

omit [CompleteSpace E] [CompleteSpace F] in
/-- Operators with a common bound that converge on a set with dense span converge on every
vector. -/
theorem tendsto_apply_of_dense_span {T : Type*} {l : Filter T} {A : T → E →L[ℂ] F}
    {L : E →L[ℂ] F} {C : ℝ} (hA : ∀ t, ‖A t‖ ≤ C) {s : Set E}
    (hs : Dense (span ℂ s : Set E)) (hc : ∀ x ∈ s, Tendsto (fun t => A t x) l (𝓝 (L x)))
    (x : E) : Tendsto (fun t => A t x) l (𝓝 (L x)) := by
  have he : Equicontinuous fun t => ⇑(A t) :=
    (LipschitzWith.uniformEquicontinuous _ C.toNNReal fun t =>
      (A t).lipschitzWith.weaken (by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hA t).trans (Real.le_coe_toNNReal C))).equicontinuous
  have hclosed : IsClosed {x | Tendsto (fun t => A t x) l (𝓝 (L x))} :=
    he.isClosed_setOfPred_tendsto L.continuous
  have hsub : (span ℂ s : Set E) ⊆ {x | Tendsto (fun t => A t x) l (𝓝 (L x))} := by
    intro y hy
    induction hy using span_induction with
    | mem y hy => exact hc y hy
    | zero => simp only [mem_ofPred_eq, map_zero, tendsto_const_nhds]
    | add y z _ _ hy hz =>
      simp only [mem_ofPred_eq, map_add] at hy hz ⊢
      exact hy.add hz
    | smul c y _ hy =>
      simp only [mem_ofPred_eq, map_smul] at hy ⊢
      exact hy.const_smul c
  exact hclosed.closure_subset_iff.2 hsub (hs x)

omit [CompleteSpace E] [CompleteSpace F] in
/-- A family of operators with a common bound that depends continuously on the parameter on a
set with dense span is strongly continuous. -/
theorem continuous_apply_of_dense_span {T : Type*} [TopologicalSpace T] {A : T → E →L[ℂ] F}
    {C : ℝ} (hA : ∀ t, ‖A t‖ ≤ C) {s : Set E} (hs : Dense (span ℂ s : Set E))
    (hc : ∀ x ∈ s, Continuous fun t => A t x) (x : E) : Continuous fun t => A t x :=
  continuous_iff_continuousAt.2 fun t₀ =>
    tendsto_apply_of_dense_span hA hs (fun y hy => (hc y hy).tendsto t₀) x

omit [CompleteSpace E] [CompleteSpace F] in
/-- If the matrix elements of operators with a common bound converge to those of a bounded
operator between the vectors of a set with dense span, then they converge for all vectors. -/
theorem tendsto_inner_apply_of_dense_span {T : Type*} {l : Filter T} {A : T → E →L[ℂ] E}
    {L : E →L[ℂ] E} {C : ℝ} (hA : ∀ t, ‖A t‖ ≤ C) {s : Set E} (hs : Dense (span ℂ s : Set E))
    (hc : ∀ x ∈ s, ∀ y ∈ s, Tendsto (fun t => ⟪x, A t y⟫_ℂ) l (𝓝 ⟪x, L y⟫_ℂ)) (x y : E) :
    Tendsto (fun t => ⟪x, A t y⟫_ℂ) l (𝓝 ⟪x, L y⟫_ℂ) := by
  have h1 : ∀ y ∈ s, ∀ x, Tendsto (fun t => ⟪x, A t y⟫_ℂ) l (𝓝 ⟪x, L y⟫_ℂ) := by
    intro y hy x
    have h : Tendsto (fun t => innerSL ℂ (A t y) x) l (𝓝 (innerSL ℂ (L y) x)) := by
      refine tendsto_apply_of_dense_span (C := C * ‖y‖) (fun t => ?_) hs (fun z hz => ?_) x
      · rw [innerSL_apply_norm]
        exact (A t).le_of_opNorm_le (hA t) y
      · simpa only [Function.comp_def, innerSL_apply_apply, inner_conj_symm] using
          (Complex.continuous_conj.tendsto _).comp (hc z hz y hy)
    simpa only [Function.comp_def, innerSL_apply_apply, inner_conj_symm] using
      (Complex.continuous_conj.tendsto _).comp h
  refine tendsto_apply_of_dense_span (A := fun t => innerSL ℂ x ∘L A t) (L := innerSL ℂ x ∘L L)
    (C := ‖x‖ * C) (fun t => ?_) hs (fun z hz => h1 z hz x) y
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [innerSL_apply_norm]
  exact mul_le_mul_of_nonneg_left (hA t) (norm_nonneg _)

end PhysicsMath.Mathematics
