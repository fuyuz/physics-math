module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import PhysicsMath.Mathematics.OperatorSemigroup

/-!
# Two facts about positive operators

Pure linear algebra; no physical assumption is used.

## Main results
- `isClosed_isPositive`: the positive operators form a closed set
- `exists_sum_rankOne_of_isPositive`: a positive operator that vanishes on a vector `w ≠ 0` is a
  sum of fewer than `dim E` operators `|v⟩⟨v|` with `v ⊥ w`
- `exists_eq_compression_add`: a self-adjoint operator is its compression to `Ω^⊥` plus
  `|x⟩⟨Ω| + |Ω⟩⟨x|`
- `isPositive_compression_of_hasDerivWithinAt`: the derivative of a family of positive operators
  that starts at `|Ω⟩⟨Ω|` is positive on `Ω^⊥`
-/

@[expose] public section

open InnerProductSpace Set
open scoped ComplexOrder InnerProductSpace

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The positive operators form a closed set. -/
theorem isClosed_isPositive : IsClosed {T : E →L[ℂ] E | T.IsPositive} := by
  simp only [ContinuousLinearMap.isPositive_iff_complex, Set.ofPred_forall, Set.ofPred_and]
  refine isClosed_iInter fun x => ?_
  have hc : Continuous fun T : E →L[ℂ] E => inner ℂ (T x) x :=
    (ContinuousLinearMap.apply ℂ E x).continuous.inner continuous_const
  exact (isClosed_eq (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hc)) hc).inter
    (isClosed_le continuous_const (Complex.continuous_re.comp hc))

/-- **A positive operator that vanishes on `w ≠ 0`** is a sum of fewer than `dim E` operators
`|v⟩⟨v|` whose vectors are orthogonal to `w`. -/
theorem exists_sum_rankOne_of_isPositive [FiniteDimensional ℂ E] {A : E →L[ℂ] E}
    (hA : A.IsPositive) {w : E} (hw : w ≠ 0) (hAw : A w = 0) :
    ∃ n < Module.finrank ℂ E, ∃ v : Fin n → E,
      (∀ i, inner ℂ w (v i) = 0) ∧ A = ∑ i, rankOne ℂ (v i) (v i) := by
  have hs : (A : E →ₗ[ℂ] E).IsSymmetric := hA.isSymmetric
  set e := hs.eigenvectorBasis rfl with he
  set μ := hs.eigenvalues rfl with hμ
  have hAe : ∀ i, A (e i) = (μ i : ℂ) • e i := fun i => hs.apply_eigenvectorBasis rfl i
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => by
    have h := hA.re_inner_nonneg_right (e i)
    rw [hAe, inner_smul_right, inner_self_eq_norm_sq_to_K, e.norm_eq_one] at h
    simpa using h
  set v : Fin (Module.finrank ℂ E) → E := fun i => (Real.sqrt (μ i) : ℂ) • e i with hv
  have hsq : ∀ i, (Real.sqrt (μ i) : ℂ) * Real.sqrt (μ i) = μ i := fun i => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hμ0 i)]
  have hsum : A = ∑ i, rankOne ℂ (v i) (v i) := by
    refine ContinuousLinearMap.ext fun x => ?_
    conv_lhs => rw [← e.sum_repr' x]
    simp only [map_sum, map_smul, hAe, _root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rankOne_apply, hv]
    simp only [inner_smul_left, Complex.conj_ofReal, smul_smul]
    congr 1
    linear_combination (-(inner ℂ (e i) x)) * hsq i
  have horth : ∀ i, inner ℂ w (v i) = 0 := fun i => by
    by_cases h : μ i = 0
    · simp [hv, h]
    have h1 : inner ℂ w (A (e i)) = 0 := by
      rw [← ContinuousLinearMap.coe_coe, ← hs, ContinuousLinearMap.coe_coe, hAw, inner_zero_left]
    rw [hAe, inner_smul_right] at h1
    have h2 := (mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr h)
    rw [hv]
    simp only [inner_smul_right, h2, mul_zero]
  -- drop the vanishing terms: there is at least one
  obtain ⟨i₀, hi₀⟩ : ∃ i, μ i = 0 := by
    by_contra h
    push Not at h
    refine hw ?_
    have h1 : ∀ i, inner ℂ (e i) w = 0 := fun i => by
      have h2 := horth i
      simp only [hv, inner_smul_right] at h2
      refine inner_eq_zero_symm.mp ((mul_eq_zero.mp h2).resolve_left ?_)
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr ((hμ0 i).lt_of_ne' (h i)))
    rw [← e.sum_repr' w]
    simp [h1]
  set s := {i : Fin (Module.finrank ℂ E) // μ i ≠ 0}
  set f := (Fintype.equivFin s).symm
  refine ⟨Fintype.card s, ?_, fun k => v (f k).1, fun k => horth _, ?_⟩
  · exact (Fintype.card_subtype_lt (p := fun i => μ i ≠ 0) (x := i₀) (by simpa using hi₀)).trans_eq
      (Fintype.card_fin _)
  · rw [f.sum_comp (fun i : s => rankOne ℂ (v i.1) (v i.1)), hsum]
    refine (Finset.sum_subtype (Finset.univ.filter fun i => μ i ≠ 0) (by simp)
      (fun i => rankOne ℂ (v i) (v i))).symm.trans ?_ |>.symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    have h : μ i = 0 := by simpa using hi
    simp [hv, h]

/-- The projection onto the orthogonal complement of the vector `Ω ≠ 0`. -/
noncomputable def complementProjection (Ω : E) : E →L[ℂ] E :=
  1 - rankOne ℂ ((‖Ω‖ : ℂ)⁻¹ • Ω) ((‖Ω‖ : ℂ)⁻¹ • Ω)

theorem complementProjection_apply_of_inner_eq_zero {Ω w : E} (h : ⟪Ω, w⟫_ℂ = 0) :
    complementProjection Ω w = w := by
  simp [complementProjection, rankOne_apply, h]

private theorem smul_rankOne_normalized {Ω : E} (hΩ : Ω ≠ 0) (w : E) :
    rankOne ℂ ((‖Ω‖ : ℂ)⁻¹ • Ω) ((‖Ω‖ : ℂ)⁻¹ • Ω) w = (⟪Ω, w⟫_ℂ / (‖Ω‖ : ℂ) ^ 2) • Ω := by
  have hn : (‖Ω‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hΩ)
  rw [rankOne_apply, inner_smul_left, map_inv₀, Complex.conj_ofReal, smul_smul]
  congr 1
  field_simp

theorem inner_complementProjection {Ω : E} (hΩ : Ω ≠ 0) (w : E) :
    ⟪Ω, complementProjection Ω w⟫_ℂ = 0 := by
  have hn : (‖Ω‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hΩ)
  rw [complementProjection, _root_.sub_apply, one_apply_eq_self, smul_rankOne_normalized hΩ,
    inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp only [Complex.coe_algebraMap]
  field_simp
  ring

theorem complementProjection_self {Ω : E} (hΩ : Ω ≠ 0) : complementProjection Ω Ω = 0 := by
  have hn : (‖Ω‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hΩ)
  rw [complementProjection, _root_.sub_apply, one_apply_eq_self, smul_rankOne_normalized hΩ,
    inner_self_eq_norm_sq_to_K]
  simp only [Complex.coe_algebraMap]
  rw [div_self (pow_ne_zero 2 hn), one_smul, sub_self]

theorem isSelfAdjoint_complementProjection [CompleteSpace E] (Ω : E) :
    IsSelfAdjoint (complementProjection Ω) :=
  (IsSelfAdjoint.one _).sub (isPositive_rankOne_self _).isSelfAdjoint

/-- A self-adjoint operator is its compression to the complement of `Ω` plus `|x⟩⟨Ω| + |Ω⟩⟨x|`
for some vector `x`. -/
theorem exists_eq_compression_add [CompleteSpace E] {C : E →L[ℂ] E} (hC : IsSelfAdjoint C)
    (Ω : E) : ∃ x : E, C = complementProjection Ω * C * complementProjection Ω
      + rankOne ℂ x Ω + rankOne ℂ Ω x := by
  set n : ℂ := (‖Ω‖ : ℂ)⁻¹ with hn
  set w := n • Ω with hw
  have hCs : ∀ a b, ⟪C a, b⟫_ℂ = ⟪a, C b⟫_ℂ := hC.isSymmetric
  have hreal : (starRingEnd ℂ) ⟪w, C w⟫_ℂ = ⟪w, C w⟫_ℂ := by
    rw [inner_conj_symm, hCs]
  have hconj : (starRingEnd ℂ) n = n := by rw [hn, map_inv₀, Complex.conj_ofReal]
  set x := C w - (⟪w, C w⟫_ℂ / 2) • w with hx
  refine ⟨n • x, ContinuousLinearMap.ext fun y => ?_⟩
  have h1 : rankOne ℂ (n • x) Ω y = rankOne ℂ x w y := by
    simp only [hw, rankOne_apply, inner_smul_left, hconj, smul_smul, mul_comm n]
  have h2 : rankOne ℂ Ω (n • x) y = rankOne ℂ w x y := by
    simp only [hw, rankOne_apply, inner_smul_left, hconj, smul_smul, mul_comm n]
  have hP : complementProjection Ω = 1 - rankOne ℂ w w := rfl
  simp only [_root_.add_apply, h1, h2]
  clear_value x
  simp only [hP, mul_apply_eq_comp, _root_.sub_apply, one_apply_eq_self, rankOne_apply, map_sub,
    map_smul]
  rw [hx]
  simp only [inner_sub_left, inner_smul_left, map_div₀, hreal, map_ofNat, hCs]
  module

/-- Let `C t` be positive for `t ≥ 0` with `C 0 = |Ω⟩⟨Ω|`. Then its derivative at `0` is
self-adjoint and positive on the orthogonal complement of `Ω`. -/
theorem isPositive_compression_of_hasDerivWithinAt [CompleteSpace E] {C : ℝ → E →L[ℂ] E}
    {C' : E →L[ℂ] E} (hd : HasDerivWithinAt C C' (Ici 0) 0) (hpos : ∀ t, 0 ≤ t → (C t).IsPositive)
    {Ω : E} (hΩ : Ω ≠ 0) (h0 : C 0 = rankOne ℂ Ω Ω) :
    IsSelfAdjoint C'
      ∧ (complementProjection Ω * C' * complementProjection Ω).IsPositive
      ∧ (complementProjection Ω * C' * complementProjection Ω) Ω = 0 := by
  have hsa : IsSelfAdjoint C' :=
    (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd.star
      (hd.congr (fun t ht => (hpos t ht).isSelfAdjoint.star_eq)
        (hpos 0 le_rfl).isSelfAdjoint.star_eq)
  have hcond : ∀ w, ⟪Ω, w⟫_ℂ = 0 → 0 ≤ (⟪w, C' w⟫_ℂ).re := fun w hw => by
    let e : (E →L[ℂ] E) →L[ℂ] ℂ := (innerSL ℂ w).comp (ContinuousLinearMap.apply ℂ _ w)
    have hg := (Complex.reCLM.comp (e.restrictScalars ℝ)).hasFDerivAt.comp_hasDerivWithinAt
      (0 : ℝ) hd
    refine le_deriv_of_nonneg_on_Ici hg ?_ fun t ht => (hpos t ht).re_inner_nonneg_right w
    have hw' : ⟪w, Ω⟫_ℂ = 0 := inner_eq_zero_symm.mp hw
    change (⟪w, C 0 w⟫_ℂ).re = 0
    rw [h0, rankOne_apply, inner_smul_right, hw', mul_zero, Complex.zero_re]
  have hPsa := isSelfAdjoint_complementProjection Ω
  have hAsa : IsSelfAdjoint (complementProjection Ω * C' * complementProjection Ω) :=
    hsa.conjugate_self hPsa
  refine ⟨hsa, ContinuousLinearMap.isPositive_def'.mpr ⟨hAsa, fun x => ?_⟩, ?_⟩
  · have e : ⟪(complementProjection Ω * C' * complementProjection Ω) x, x⟫_ℂ
        = ⟪C' (complementProjection Ω x), complementProjection Ω x⟫_ℂ := hPsa.isSymmetric _ _
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, e, inner_re_symm]
    exact hcond _ (inner_complementProjection hΩ x)
  · rw [mul_apply_eq_comp, complementProjection_self hΩ, map_zero]

end PhysicsMath.Mathematics
