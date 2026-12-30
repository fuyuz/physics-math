module

public import PhysicsMath.Mathematics.CompactGroupHaar
public import PhysicsMath.Mathematics.CompactMatrixGroups
public import PhysicsMath.Mathematics.ComplexSphereMoments
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Moments of the entries of a random unitary matrix

A probability measure on the unitary group that is invariant under multiplication from both sides
exists (the Haar measure), and the invariance alone gives the second and fourth moments of the
entries that occur in the statistics of a random scattering matrix or a random basis. Pure
mathematics; no physical assumption is used.

## Main definitions
- `IsInvariantUnitaryMeasure μ`

## Main results
- `exists_isInvariantUnitaryMeasure`
- `integral_sq_norm_entry`: `E |U_ij|² = 1/N`
- `integral_sq_norm_entry_mul`: `E |U_ij|² |U_kl|²` in all cases
- `integral_entry_mul_conj`: `E U_ij Ū_kj U_kl Ū_il` in all cases
- `isInvariantSphereMeasure_column`: a column is a random unit vector

## Not covered
Higher moments (Weingarten's functions).
-/

@[expose] public section

open MeasureTheory Matrix WithLp
open scoped ComplexConjugate InnerProductSpace

namespace PhysicsMath.Mathematics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Borel σ-algebra of the unitary group. -/
noncomputable instance : MeasurableSpace (unitaryGroup ι ℂ) := borel _

instance : BorelSpace (unitaryGroup ι ℂ) := ⟨rfl⟩

/-- A probability measure on the unitary group that multiplication by a unitary matrix, from the
left or from the right, does not change. -/
structure IsInvariantUnitaryMeasure (μ : Measure (unitaryGroup ι ℂ)) : Prop where
  /-- The total probability is `1`. -/
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- Invariance under multiplication from the left. -/
  left : ∀ V : unitaryGroup ι ℂ, MeasurePreserving (fun U => V * U) μ μ
  /-- Invariance under multiplication from the right. -/
  right : ∀ V : unitaryGroup ι ℂ, MeasurePreserving (fun U => U * V) μ μ

/-- **Such a measure exists**: the Haar probability measure. -/
theorem exists_isInvariantUnitaryMeasure :
    ∃ μ : Measure (unitaryGroup ι ℂ), IsInvariantUnitaryMeasure μ :=
  ⟨haarProb (unitaryGroup ι ℂ), inferInstance, fun V => measurePreserving_mul_left _ V,
    fun V => measurePreserving_mul_right _ V⟩

/-- The entries are continuous functions on the unitary group. -/
@[fun_prop]
theorem continuous_unitary_apply (i j : ι) :
    Continuous fun U : unitaryGroup ι ℂ => (U : Matrix ι ι ℂ) i j :=
  continuous_subtypeVal.matrix_elem i j

/-- The transpose of a unitary matrix. -/
def unitaryTranspose (U : unitaryGroup ι ℂ) : unitaryGroup ι ℂ :=
  ⟨(U : Matrix ι ι ℂ)ᵀ, transpose_mem_unitaryGroup_iff.2 U.2⟩

theorem continuous_unitaryTranspose : Continuous (unitaryTranspose (ι := ι)) :=
  Continuous.subtype_mk (continuous_subtypeVal.matrix_transpose) _

namespace IsInvariantUnitaryMeasure

variable {μ : Measure (unitaryGroup ι ℂ)} (hμ : IsInvariantUnitaryMeasure μ)
include hμ

/-- A continuous function is integrable. -/
theorem integrable {E : Type*} [NormedAddCommGroup E] {f : unitaryGroup ι ℂ → E}
    (hf : Continuous f) : Integrable f μ := by
  have := hμ.isProbabilityMeasure
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound (hf.stronglyMeasurable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace f)).aestronglyMeasurable C
    (.of_forall fun U => hC U (Set.mem_univ _))

/-- `E F(V U W) = E F(U)`. -/
theorem integral_mul_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V W : unitaryGroup ι ℂ) (F : unitaryGroup ι ℂ → E) :
    ∫ U, F (V * U * W) ∂μ = ∫ U, F U ∂μ := by
  rw [(hμ.left V).integral_comp (Homeomorph.mulLeft V).measurableEmbedding (fun U => F (U * W)),
    (hμ.right W).integral_comp (Homeomorph.mulRight W).measurableEmbedding F]

/-- The transposed matrix has the same kind of distribution. -/
theorem map_unitaryTranspose : IsInvariantUnitaryMeasure (μ.map unitaryTranspose) := by
  have := hμ.isProbabilityMeasure
  have hm : Measurable (unitaryTranspose (ι := ι)) := continuous_unitaryTranspose.measurable
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 this, fun V => ?_, fun V => ?_⟩
  · refine ⟨measurable_const_mul V, ?_⟩
    rw [Measure.map_map (measurable_const_mul V) hm]
    have e : (fun U => V * U) ∘ unitaryTranspose
        = unitaryTranspose ∘ fun U => U * unitaryTranspose V := by
      funext U
      exact Subtype.ext (by
        simp only [Function.comp_apply, unitaryTranspose, UnitaryGroup.mul_val, transpose_mul,
          transpose_transpose])
    rw [e, ← Measure.map_map hm (hμ.right _).measurable, (hμ.right _).map_eq]
  · refine ⟨measurable_mul_const V, ?_⟩
    rw [Measure.map_map (measurable_mul_const V) hm]
    have e : (fun U => U * V) ∘ unitaryTranspose
        = unitaryTranspose ∘ fun U => unitaryTranspose V * U := by
      funext U
      exact Subtype.ext (by
        simp only [Function.comp_apply, unitaryTranspose, UnitaryGroup.mul_val, transpose_mul,
          transpose_transpose])
    rw [e, ← Measure.map_map hm (hμ.left _).measurable, (hμ.left _).map_eq]

omit hμ in
theorem integral_comp_unitaryTranspose {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : unitaryGroup ι ℂ → E} (hF : Continuous F) :
    ∫ U, F U ∂(μ.map unitaryTranspose) = ∫ U, F (unitaryTranspose U) ∂μ :=
  integral_map continuous_unitaryTranspose.measurable.aemeasurable
    (hF.stronglyMeasurable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace F)).aestronglyMeasurable

/-! ### A column is a random unit vector -/

/-- **A column of a random unitary matrix is a random unit vector** without any preferred
direction. -/
theorem isInvariantSphereMeasure_column (j : ι) :
    IsInvariantSphereMeasure
      (μ.map fun U : unitaryGroup ι ℂ => toLp 2 fun i => (U : Matrix ι ι ℂ) i j) := by
  have := hμ.isProbabilityMeasure
  set c : unitaryGroup ι ℂ → EuclideanSpace ℂ ι :=
    fun U => toLp 2 fun i => (U : Matrix ι ι ℂ) i j with hc
  have hcc : Continuous c := by
    rw [hc]
    fun_prop
  have hcm : Measurable c := hcc.measurable
  refine ⟨(Measure.isProbabilityMeasure_map_iff hcm.aemeasurable).2 this, ?_, fun W => ?_⟩
  · have hS : MeasurableSet {x : EuclideanSpace ℂ ι | ‖x‖ = 1} :=
      (isClosed_eq continuous_norm continuous_const).measurableSet
    refine (ae_map_iff hcm.aemeasurable hS).2 (.of_forall fun U => ?_)
    have h : ∑ i, ‖(U : Matrix ι ι ℂ) i j‖ ^ 2 = 1 := by
      have h := congrFun (congrFun (mem_unitaryGroup_iff'.1 U.2) j) j
      rw [Matrix.mul_apply, one_apply_eq] at h
      simp only [star_apply, RCLike.star_def, Complex.conj_mul'] at h
      exact_mod_cast h
    rw [EuclideanSpace.norm_eq]
    change √(∑ i, ‖(U : Matrix ι ι ℂ) i j‖ ^ 2) = 1
    rw [h, Real.sqrt_one]
  · set T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
      W.toContinuousLinearEquiv.toContinuousLinearMap with hT
    set M : Matrix ι ι ℂ := (toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm T with hM
    have hMT : toEuclideanCLM (n := ι) (𝕜 := ℂ) M = T := by
      rw [hM, StarAlgEquiv.apply_symm_apply]
    have hMu : M ∈ unitaryGroup ι ℂ := by
      have hTu : T ∈ unitary (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
        (Unitary.linearIsometryEquiv.symm W).2
      exact Unitary.map_mem (toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm hTu
    refine ⟨W.continuous.measurable, ?_⟩
    rw [Measure.map_map W.continuous.measurable hcm]
    have e : W ∘ c = c ∘ fun U => (⟨M, hMu⟩ : unitaryGroup ι ℂ) * U := by
      funext U
      have h : W (c U) = toEuclideanCLM (n := ι) (𝕜 := ℂ) M (c U) := by
        rw [hMT]
        rfl
      rw [Function.comp_apply, h]
      rfl
    have hm' : Measurable fun U => (⟨M, hMu⟩ : unitaryGroup ι ℂ) * U := (hμ.left _).measurable
    rw [e, ← Measure.map_map hcm hm', (hμ.left _).map_eq]

omit hμ in
/-- The average of a function of a column, as an integral over the sphere. -/
theorem integral_column {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ι)
    {F : EuclideanSpace ℂ ι → E} (hF : Continuous F) :
    ∫ U, F (toLp 2 fun i => (U : Matrix ι ι ℂ) i j) ∂μ
      = ∫ ψ, F ψ ∂(μ.map fun U : unitaryGroup ι ℂ => toLp 2 fun i => (U : Matrix ι ι ℂ) i j) := by
  have hc : Continuous fun U : unitaryGroup ι ℂ => toLp 2 fun i => (U : Matrix ι ι ℂ) i j := by
    fun_prop
  have : SecondCountableTopologyEither (EuclideanSpace ℂ ι) E := inferInstance
  exact (integral_map hc.measurable.aemeasurable hF.aestronglyMeasurable).symm

/-! ### Second and fourth moments -/

/-- `E |U_ij|² = 1/N`. -/
theorem integral_sq_norm_entry (i j : ι) :
    ∫ U, ‖(U : Matrix ι ι ℂ) i j‖ ^ 2 ∂μ = (Fintype.card ι : ℝ)⁻¹ := by
  have h := (hμ.isInvariantSphereMeasure_column j).integral_sq_norm_coord
    (EuclideanSpace.basisFun ι ℂ) i
  rw [← integral_column (μ := μ) j (F := fun ψ => ‖⟪EuclideanSpace.basisFun ι ℂ i, ψ⟫_ℂ‖ ^ 2)
    (by fun_prop)] at h
  simpa only [EuclideanSpace.basisFun_inner] using h

/-- `E |U_ij|² |U_kj|² = (1 + δ_ik)/(N (N + 1))`: two entries of one column. -/
theorem integral_sq_norm_column_mul (i k j : ι) :
    ∫ U, ‖(U : Matrix ι ι ℂ) i j‖ ^ 2 * ‖(U : Matrix ι ι ℂ) k j‖ ^ 2 ∂μ
      = (1 + if i = k then 1 else 0) / (Fintype.card ι * (Fintype.card ι + 1)) := by
  have h := (hμ.isInvariantSphereMeasure_column j).integral_sq_norm_coord_mul
    (EuclideanSpace.basisFun ι ℂ) i k
  rw [← integral_column (μ := μ) j (F := fun ψ => ‖⟪EuclideanSpace.basisFun ι ℂ i, ψ⟫_ℂ‖ ^ 2
    * ‖⟪EuclideanSpace.basisFun ι ℂ k, ψ⟫_ℂ‖ ^ 2) (by fun_prop)] at h
  simpa only [EuclideanSpace.basisFun_inner] using h

/-- `E |U_ij|² |U_il|² = (1 + δ_jl)/(N (N + 1))`: two entries of one row. -/
theorem integral_sq_norm_row_mul (i j l : ι) :
    ∫ U, ‖(U : Matrix ι ι ℂ) i j‖ ^ 2 * ‖(U : Matrix ι ι ℂ) i l‖ ^ 2 ∂μ
      = (1 + if j = l then 1 else 0) / (Fintype.card ι * (Fintype.card ι + 1)) := by
  have h := hμ.map_unitaryTranspose.integral_sq_norm_column_mul j l i
  rw [integral_comp_unitaryTranspose (μ := μ) (by fun_prop)] at h
  exact h

omit hμ in
private theorem permMatrix_mem (σ : Equiv.Perm ι) : σ.permMatrix ℂ ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_permMatrix, ← permMatrix_mul,
    inv_mul_cancel, permMatrix_one]

/-- **Permuting rows and columns does not change the statistics.** -/
theorem integral_comp_perm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ τ : Equiv.Perm ι) (F : Matrix ι ι ℂ → E) :
    ∫ U, F ((U : Matrix ι ι ℂ).submatrix σ τ) ∂μ = ∫ U, F U ∂μ := by
  rw [← hμ.integral_mul_mul ⟨_, permMatrix_mem σ⟩ ⟨_, permMatrix_mem τ⁻¹⟩ fun U => F U]
  refine integral_congr_ae (.of_forall fun U => congrArg F ?_)
  simp only [UnitaryGroup.mul_val, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv, submatrix_submatrix, Function.comp_id, Function.id_comp]
  rfl

/-- **Changing the phase of one column does not change the statistics.** -/
theorem integral_comp_phase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ι)
    {z : ℂ} (hz : conj z * z = 1) (F : Matrix ι ι ℂ → E) :
    ∫ U, F (of fun i j => (U : Matrix ι ι ℂ) i j * if j = k then z else 1) ∂μ
      = ∫ U, F U ∂μ := by
  have hD : diagonal (fun j => if j = k then z else 1) ∈ unitaryGroup ι ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1
    funext j
    by_cases h : j = k <;> simp [h, hz]
  rw [← hμ.integral_mul_mul 1 ⟨_, hD⟩ fun U => F U]
  refine integral_congr_ae (.of_forall fun U => congrArg F ?_)
  ext i j
  simp only [one_mul, UnitaryGroup.mul_val, mul_diagonal, of_apply]

/-- `E |U_ij|² |U_kl|² = 1/(N² - 1)` for entries in different rows and columns. -/
theorem integral_sq_norm_mul_of_ne {i j k l : ι} (hik : i ≠ k) (hjl : j ≠ l) :
    ∫ U, ‖(U : Matrix ι ι ℂ) i j‖ ^ 2 * ‖(U : Matrix ι ι ℂ) k l‖ ^ 2 ∂μ
      = 1 / ((Fintype.card ι : ℝ) ^ 2 - 1) := by
  have hN : 1 < Fintype.card ι := Fintype.one_lt_card_iff.2 ⟨i, k, hik⟩
  have hN' : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  set f : ι → ℝ := fun m =>
    ∫ U, ‖(U : Matrix ι ι ℂ) i j‖ ^ 2 * ‖(U : Matrix ι ι ℂ) m l‖ ^ 2 ∂μ with hf
  have hconst : ∀ m, m ≠ i → f m = f k := fun m hm => by
    have h := hμ.integral_comp_perm (Equiv.swap m k) (Equiv.refl ι)
      fun M => ‖M i j‖ ^ 2 * ‖M m l‖ ^ 2
    simp only [submatrix_apply, Equiv.refl_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hm.symm hik] at h
    exact h.symm
  have hfi : f i = 1 / (Fintype.card ι * (Fintype.card ι + 1)) := by
    rw [hf]
    simp only [hμ.integral_sq_norm_row_mul, ite_eq_right hjl, add_zero]
  have hsum : ∑ m, f m = (Fintype.card ι : ℝ)⁻¹ := by
    rw [← hμ.integral_sq_norm_entry i j, hf]
    rw [← integral_finsetSum _ fun m _ => hμ.integrable (by fun_prop)]
    refine integral_congr_ae (.of_forall fun U => ?_)
    have h : ∑ m, ‖(U : Matrix ι ι ℂ) m l‖ ^ 2 = 1 := by
      have h := congrFun (congrFun (mem_unitaryGroup_iff'.1 U.2) l) l
      rw [Matrix.mul_apply, one_apply_eq] at h
      simp only [star_apply, RCLike.star_def, Complex.conj_mul'] at h
      exact_mod_cast h
    simp only [← Finset.mul_sum, h, mul_one]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_congr rfl fun m hm =>
    hconst m (Finset.ne_of_mem_erase hm), Finset.sum_const, Finset.card_erase_of_mem
    (Finset.mem_univ i), Finset.card_univ, nsmul_eq_mul, hfi,
    Nat.cast_sub hN.le, Nat.cast_one] at hsum
  change f k = _
  have h2 : (Fintype.card ι : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have h3 : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  have h4 : (Fintype.card ι : ℝ) + 1 ≠ 0 := by linarith
  rw [eq_div_iff h2]
  apply mul_left_cancel₀ h3
  field_simp at hsum
  linear_combination hsum

/-- **The moments `E |U_ij|² |U_kl|²`** in all four cases. -/
theorem integral_sq_norm_entry_mul (i j k l : ι) :
    ∫ U, ‖(U : Matrix ι ι ℂ) i j‖ ^ 2 * ‖(U : Matrix ι ι ℂ) k l‖ ^ 2 ∂μ
      = if i = k then
          (if j = l then 2 else 1) / ((Fintype.card ι : ℝ) * (Fintype.card ι + 1))
        else if j = l then 1 / ((Fintype.card ι : ℝ) * (Fintype.card ι + 1))
        else 1 / ((Fintype.card ι : ℝ) ^ 2 - 1) := by
  split_ifs with hik hjl hjl
  · subst hik hjl
    rw [hμ.integral_sq_norm_row_mul, ite_eq_left rfl, one_add_one_eq_two]
  · subst hik
    rw [hμ.integral_sq_norm_row_mul, ite_eq_right hjl, add_zero]
  · subst hjl
    rw [hμ.integral_sq_norm_column_mul, ite_eq_right hik, add_zero]
  · exact hμ.integral_sq_norm_mul_of_ne hik hjl

/-- `E U_ik U_jk conj (U_il U_jl) = 0` for two different columns `k` and `l`. -/
theorem integral_entry_mul_conj_of_ne_column (i j : ι) {k l : ι} (hkl : k ≠ l) :
    ∫ U, (U : Matrix ι ι ℂ) i k * (U : Matrix ι ι ℂ) j k
      * conj ((U : Matrix ι ι ℂ) i l * (U : Matrix ι ι ℂ) j l) ∂μ = 0 := by
  have h := hμ.integral_comp_phase k (z := Complex.I) (by simp)
    fun M => M i k * M j k * conj (M i l * M j l)
  have e : ∀ U : unitaryGroup ι ℂ,
      ((U : Matrix ι ι ℂ) i k * if k = k then Complex.I else 1)
          * ((U : Matrix ι ι ℂ) j k * if k = k then Complex.I else 1)
          * conj (((U : Matrix ι ι ℂ) i l * if l = k then Complex.I else 1)
            * ((U : Matrix ι ι ℂ) j l * if l = k then Complex.I else 1))
        = -((U : Matrix ι ι ℂ) i k * (U : Matrix ι ι ℂ) j k
          * conj ((U : Matrix ι ι ℂ) i l * (U : Matrix ι ι ℂ) j l)) := fun U => by
    rw [ite_eq_left rfl, ite_eq_right hkl.symm, mul_one, mul_one]
    linear_combination ((U : Matrix ι ι ℂ) i k * (U : Matrix ι ι ℂ) j k
      * conj ((U : Matrix ι ι ℂ) i l * (U : Matrix ι ι ℂ) j l)) * Complex.I_mul_I
  have h' := (integral_congr_ae (μ := μ) (.of_forall e)).symm.trans h
  rw [integral_neg] at h'
  exact CharZero.neg_eq_self_iff.1 h'

/-- **The moments `E U_ij Ū_kj U_kl Ū_il`** in all cases; in particular `-1/(N (N² - 1))` for
two different rows and two different columns. -/
theorem integral_entry_mul_conj (i j k l : ι) :
    ∫ U, (U : Matrix ι ι ℂ) i j * conj ((U : Matrix ι ι ℂ) k j) * (U : Matrix ι ι ℂ) k l
        * conj ((U : Matrix ι ι ℂ) i l) ∂μ
      = ((if i = k then
            (if j = l then 2 else 1) / ((Fintype.card ι : ℝ) * (Fintype.card ι + 1))
          else if j = l then 1 / ((Fintype.card ι : ℝ) * (Fintype.card ι + 1))
          else -1 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) ^ 2 - 1)) : ℝ) : ℂ) := by
  have hsq : ∀ a b c d : ι, (∫ U, ((‖(U : Matrix ι ι ℂ) a b‖ ^ 2
        * ‖(U : Matrix ι ι ℂ) c d‖ ^ 2 : ℝ) : ℂ) ∂μ)
      = ((∫ U, ‖(U : Matrix ι ι ℂ) a b‖ ^ 2 * ‖(U : Matrix ι ι ℂ) c d‖ ^ 2 ∂μ : ℝ) : ℂ) :=
    fun a b c d => integral_complex_ofReal
  have hrow : ∀ a : ι, a = i → ∫ U, (U : Matrix ι ι ℂ) i j * conj ((U : Matrix ι ι ℂ) a j)
        * (U : Matrix ι ι ℂ) a l * conj ((U : Matrix ι ι ℂ) i l) ∂μ
      = ((∫ U, ‖(U : Matrix ι ι ℂ) i j‖ ^ 2 * ‖(U : Matrix ι ι ℂ) i l‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rintro a rfl
    rw [← hsq]
    refine integral_congr_ae (.of_forall fun U => ?_)
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
    ring
  split_ifs with hik hjl hjl
  · rw [hrow k hik.symm, hμ.integral_sq_norm_entry_mul, ite_eq_left rfl, ite_eq_left hjl]
  · rw [hrow k hik.symm, hμ.integral_sq_norm_entry_mul, ite_eq_left rfl, ite_eq_right hjl]
  · subst hjl
    have h := hμ.integral_sq_norm_entry_mul i j k j
    rw [ite_eq_right hik, ite_eq_left rfl] at h
    rw [← h, ← hsq]
    refine integral_congr_ae (.of_forall fun U => ?_)
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
    ring
  · have hN : 1 < Fintype.card ι := Fintype.one_lt_card_iff.2 ⟨i, k, hik⟩
    have hN' : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hN
    set f : ι → ℂ := fun m => ∫ U, (U : Matrix ι ι ℂ) i j * conj ((U : Matrix ι ι ℂ) m j)
      * (U : Matrix ι ι ℂ) m l * conj ((U : Matrix ι ι ℂ) i l) ∂μ with hf
    have hconst : ∀ m, m ≠ i → f m = f k := fun m hm => by
      have h := hμ.integral_comp_perm (Equiv.swap m k) (Equiv.refl ι)
        fun M => M i j * conj (M m j) * M m l * conj (M i l)
      simp only [submatrix_apply, Equiv.refl_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hm.symm hik] at h
      exact h.symm
    have hfi : f i = ((1 / (Fintype.card ι * (Fintype.card ι + 1)) : ℝ) : ℂ) := by
      rw [hf]
      simp only
      rw [hrow i rfl, hμ.integral_sq_norm_entry_mul, ite_eq_left rfl, ite_eq_right hjl]
    have hsum : ∑ m, f m = 0 := by
      rw [hf, ← integral_finsetSum _ fun m _ => hμ.integrable (by fun_prop)]
      refine integral_eq_zero_of_ae (.of_forall fun U => ?_)
      have h : ∑ m, conj ((U : Matrix ι ι ℂ) m j) * (U : Matrix ι ι ℂ) m l = 0 := by
        have h := congrFun (congrFun (mem_unitaryGroup_iff'.1 U.2) j) l
        rw [Matrix.mul_apply, one_apply_ne hjl] at h
        simpa only [star_apply, RCLike.star_def] using h
      have e : ∀ m, (U : Matrix ι ι ℂ) i j * conj ((U : Matrix ι ι ℂ) m j)
            * (U : Matrix ι ι ℂ) m l * conj ((U : Matrix ι ι ℂ) i l)
          = (U : Matrix ι ι ℂ) i j * conj ((U : Matrix ι ι ℂ) i l)
            * (conj ((U : Matrix ι ι ℂ) m j) * (U : Matrix ι ι ℂ) m l) := fun m => by ring
      simp only [e, ← Finset.mul_sum, h, mul_zero, Pi.zero_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_congr rfl fun m hm =>
      hconst m (Finset.ne_of_mem_erase hm), Finset.sum_const, Finset.card_erase_of_mem
      (Finset.mem_univ i), Finset.card_univ, nsmul_eq_mul, hfi,
      Nat.cast_sub hN.le, Nat.cast_one] at hsum
    change f k = _
    have h1 : (Fintype.card ι : ℂ) - 1 ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast hN.ne'
    have h2 : (Fintype.card ι : ℂ) ^ 2 - 1 ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast (Nat.one_lt_pow two_ne_zero hN).ne'
    have h3 : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h4 : (Fintype.card ι : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
    push_cast at hsum ⊢
    field_simp at hsum ⊢
    linear_combination hsum

end IsInvariantUnitaryMeasure

/-- A sum over two indices of a function that only depends on whether they are equal. -/
theorem sum_sum_ite_eq {γ : Type*} [Fintype γ] [DecidableEq γ] (a b : ℝ) :
    ∑ i : γ, ∑ k : γ, (if i = k then a else b)
      = Fintype.card γ * (a + (Fintype.card γ - 1) * b) := by
  have h : ∀ i : γ, ∑ k : γ, (if i = k then a else b) = a + (Fintype.card γ - 1) * b := by
    intro i
    have e : ∀ k : γ, (if i = k then a else b) = b + if i = k then a - b else 0 := fun k => by
      split_ifs <;> ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_const, 
      Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    ring
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end PhysicsMath.Mathematics
