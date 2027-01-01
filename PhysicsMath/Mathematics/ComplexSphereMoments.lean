module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Random unit vectors of a finite-dimensional complex space

A probability measure on the unit sphere that is invariant under all unitary operators exists (the
normalized surface measure), and the first two moments of `⟪ψ, A ψ⟫` follow from the invariance
alone:
`E ⟪ψ, A ψ⟫ = Tr A / d`,
`E |⟪ψ, A ψ⟫ - Tr A / d|² = (Tr (A†A) - |Tr A|²/d) / (d (d + 1))`.
Pure mathematics; no physical assumption is used.

## Main definitions
- `IsInvariantSphereMeasure μ`: `μ` is a probability measure on the unit sphere, invariant under
  all unitary operators

## Main results
- `exists_isInvariantSphereMeasure`: such a measure exists
- `integral_inner_apply`, `integral_sq_norm_inner_apply_sub`: the two moments
- `measureReal_le_norm_inner_apply_sub`: `P (|⟪ψ, A ψ⟫ - Tr A/d| ≥ ε) ≤ ‖A‖² / ((d+1) ε²)`

## Not covered
Exponential concentration (Lévy's lemma).
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped InnerProductSpace ComplexConjugate Pointwise

namespace PhysicsMath.Mathematics

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [MeasurableSpace K] [BorelSpace K]

/-- `μ` is a probability measure on the unit sphere of `K` that no unitary operator changes: the
distribution of a random unit vector without any preferred direction. -/
structure IsInvariantSphereMeasure (μ : Measure K) : Prop where
  /-- The total probability is `1`. -/
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- The vectors are normalized. -/
  ae_norm_eq_one : ∀ᵐ ψ ∂μ, ‖ψ‖ = 1
  /-- Invariance under unitary operators. -/
  measurePreserving : ∀ U : K ≃ₗᵢ[ℂ] K, MeasurePreserving U μ μ

variable [FiniteDimensional ℂ K]

/-- **A unitarily invariant probability measure on the unit sphere exists**: the normalized surface
measure. -/
theorem exists_isInvariantSphereMeasure [Nontrivial K] :
    ∃ μ : Measure K, IsInvariantSphereMeasure μ := by
  let +nondep : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K
  have : FiniteDimensional ℝ K := FiniteDimensional.trans ℝ ℂ K
  set σ : Measure K := ((volume : Measure K).toSphere).map ((↑) : sphere (0 : K) 1 → K) with hσ
  have hm : Measurable ((↑) : sphere (0 : K) 1 → K) := measurable_subtypeVal
  have happly : ∀ s : Set K, MeasurableSet s →
      σ s = Module.finrank ℝ K * volume (Ioo (0 : ℝ) 1 • (sphere (0 : K) 1 ∩ s)) := by
    intro s hs
    rw [hσ, Measure.map_apply hm hs, Measure.toSphere_apply' _ (hm hs),
      Subtype.image_preimage_coe]
  have hfin : IsFiniteMeasure σ := by rw [hσ]; infer_instance
  have hne : σ univ ≠ 0 := by
    obtain ⟨x, hx⟩ := NormedSpace.sphere_nonempty (E := K) (x := 0).mpr zero_le_one
    have : Nonempty (sphere (0 : K) 1) := ⟨⟨x, hx⟩⟩
    rw [hσ, Measure.map_apply hm MeasurableSet.univ, preimage_univ]
    exact Measure.measure_univ_ne_zero.mpr
      (Measure.toSphere_ne_zero (volume : Measure K))
  have hinv : ∀ U : K ≃ₗᵢ[ℂ] K, MeasurePreserving U σ σ := by
    intro U
    refine ⟨U.continuous.measurable, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply U.continuous.measurable hs, happly _ (U.continuous.measurable hs),
      happly s hs]
    congr 1
    have h1 : sphere (0 : K) 1 ∩ U ⁻¹' s = U ⁻¹' (sphere (0 : K) 1 ∩ s) := by
      ext x
      simp
    have h2 : Ioo (0 : ℝ) 1 • (U ⁻¹' (sphere (0 : K) 1 ∩ s))
        = U ⁻¹' (Ioo (0 : ℝ) 1 • (sphere (0 : K) 1 ∩ s)) := by
      have hsmul : ∀ (V : K ≃ₗᵢ[ℂ] K) (r : ℝ) (x : K), V (r • x) = r • V x := fun V r x => by
        exact (V.toLinearEquiv.restrictScalars ℝ).map_smul r x
      refine Subset.antisymm ?_ fun x hx => ?_
      · rintro _ ⟨r, hr, y, hy, rfl⟩
        simp only [mem_preimage, hsmul]
        exact smul_mem_smul hr hy
      · obtain ⟨r, hr, y, hy, hxy⟩ := mem_smul.mp hx
        refine mem_smul.mpr ⟨r, hr, U.symm y, by simpa using hy, ?_⟩
        rw [← hsmul]
        exact (congrArg U.symm hxy).trans (U.symm_apply_apply x)
    rw [h1, h2]
    let V : K ≃ₗᵢ[ℝ] K :=
      { toLinearEquiv := U.toLinearEquiv.restrictScalars ℝ, norm_map' := U.norm_map }
    exact V.measurePreserving.measure_preimage_emb V.toHomeomorph.measurableEmbedding _
  refine ⟨(σ univ)⁻¹ • σ, ⟨?_⟩, ?_, fun U => (hinv U).smul_measure _⟩
  · rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hne (measure_ne_top _ _)]
  · refine Measure.ae_smul_measure ?_ _
    have hS : MeasurableSet {x : K | ‖x‖ = 1} :=
      (isClosed_eq continuous_norm continuous_const).measurableSet
    exact (ae_map_iff hm.aemeasurable hS).2
      (Filter.Eventually.of_forall fun x => norm_eq_of_mem_sphere x)

omit [MeasurableSpace K] [BorelSpace K] [FiniteDimensional ℂ K] in
/-- The two self-adjoint parts of an operator. -/
private theorem exists_selfAdjoint_add_I_smul [CompleteSpace K] (A : K →L[ℂ] K) :
    ∃ B C : K →L[ℂ] K, IsSelfAdjoint B ∧ IsSelfAdjoint C ∧ A = B + Complex.I • C ∧
      star A = B - Complex.I • C := by
  refine ⟨(realPart A : K →L[ℂ] K), (imaginaryPart A : K →L[ℂ] K), (realPart A).2,
    (imaginaryPart A).2, (realPart_add_I_smul_imaginaryPart A).symm, ?_⟩
  conv_lhs => rw [← realPart_add_I_smul_imaginaryPart A]
  rw [star_add, star_smul, (realPart A).2.star_eq, (imaginaryPart A).2.star_eq, Complex.star_def,
    Complex.conj_I, neg_smul, sub_eq_add_neg]

namespace IsInvariantSphereMeasure

variable {μ : Measure K} (hμ : IsInvariantSphereMeasure μ)
include hμ

/-- A continuous function is integrable. -/
theorem integrable {E : Type*} [NormedAddCommGroup E] {f : K → E} (hf : Continuous f) :
    Integrable f μ := by
  have := hμ.isProbabilityMeasure
  have : ProperSpace K := FiniteDimensional.proper ℂ K
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : K) 1).exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [hμ.ae_norm_eq_one] with x hx
  exact hC x (mem_sphere_zero_iff_norm.mpr hx)

omit [BorelSpace K] in
/-- A space that carries such a measure has positive dimension. -/
theorem finrank_pos : 0 < Module.finrank ℂ K := by
  have := hμ.isProbabilityMeasure
  obtain ⟨ψ, hψ⟩ := hμ.ae_norm_eq_one.exists
  exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨ψ, norm_ne_zero_iff.mp (by simp [hψ])⟩

variable {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℂ K] in
/-- **The distribution of the coordinates is the same in every orthonormal basis.** -/
theorem integral_comp_basis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b b' : OrthonormalBasis ι ℂ K) (F : (ι → ℂ) → E) :
    ∫ ψ, F (fun i => ⟪b' i, ψ⟫_ℂ) ∂μ = ∫ ψ, F (fun i => ⟪b i, ψ⟫_ℂ) ∂μ := by
  set U : K ≃ₗᵢ[ℂ] K := b.equiv b' (Equiv.refl ι) with hU
  have hUb : ∀ i, U (b i) = b' i := fun i => by
    rw [hU, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply]
  rw [← (hμ.measurePreserving U).integral_comp U.toHomeomorph.measurableEmbedding]
  simp only [← hUb, U.inner_map_map]

private theorem integrable_coord (b : OrthonormalBasis ι ℂ K) (i j : ι) :
    Integrable (fun ψ => ‖⟪b i, ψ⟫_ℂ‖ ^ 2 * ‖⟪b j, ψ⟫_ℂ‖ ^ 2) μ :=
  hμ.integrable (by fun_prop)

/-- `E |⟪b i, ψ⟫|² = 1/d`. -/
theorem integral_sq_norm_coord (b : OrthonormalBasis ι ℂ K) (i : ι) :
    ∫ ψ, ‖⟪b i, ψ⟫_ℂ‖ ^ 2 ∂μ = (Fintype.card ι : ℝ)⁻¹ := by
  classical
  have := hμ.isProbabilityMeasure
  have heq : ∀ j, ∫ ψ, ‖⟪b j, ψ⟫_ℂ‖ ^ 2 ∂μ = ∫ ψ, ‖⟪b i, ψ⟫_ℂ‖ ^ 2 ∂μ := fun j => by
    have h := hμ.integral_comp_basis b (b.reindex (Equiv.swap i j)) fun z => ‖z i‖ ^ 2
    simpa only [OrthonormalBasis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_left] using h
  have hsum : ∑ j, ∫ ψ, ‖⟪b j, ψ⟫_ℂ‖ ^ 2 ∂μ = 1 := by
    rw [← integral_finsetSum _ fun j _ => hμ.integrable (by fun_prop)]
    have h : ∀ᵐ ψ ∂μ, ∑ j, ‖⟪b j, ψ⟫_ℂ‖ ^ 2 = 1 := by
      filter_upwards [hμ.ae_norm_eq_one] with ψ hψ
      rw [b.sum_sq_norm_inner_right, hψ, one_pow]
    rw [integral_congr_ae h, integral_const, probReal_univ, one_smul]
  simp only [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact eq_inv_of_mul_eq_one_right hsum

omit [MeasurableSpace K] [BorelSpace K] hμ in
private theorem exists_basis_of_orthonormal (b : OrthonormalBasis ι ℂ K) (v : ι → K)
    (hv : Orthonormal ℂ v) : ∃ b' : OrthonormalBasis ι ℂ K, ⇑b' = v := by
  have hcard : Fintype.card ι = Module.finrank ℂ K :=
    (Module.finrank_eq_card_basis b.toBasis).symm
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨b, funext fun i => (h.false i).elim⟩
  exact ⟨OrthonormalBasis.mk hv
    (hv.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge, OrthonormalBasis.coe_mk _ _⟩

omit [MeasurableSpace K] [BorelSpace K] hμ in
/-- The basis in which `b k`, `b l` are rotated by an angle of 45 degrees. -/
private theorem exists_basis_rotate [DecidableEq ι] (b : OrthonormalBasis ι ℂ K) {k l : ι}
    (hkl : k ≠ l) {c : ℂ} (hcc : c * c = 1 / 2) (hcs : conj c = c) :
    ∃ b' : OrthonormalBasis ι ℂ K, (∀ ψ, ⟪b' k, ψ⟫_ℂ = c * (⟪b k, ψ⟫_ℂ + ⟪b l, ψ⟫_ℂ))
      ∧ ∀ ψ, ⟪b' l, ψ⟫_ℂ = c * (⟪b k, ψ⟫_ℂ - ⟪b l, ψ⟫_ℂ) := by
  obtain ⟨b', hb'⟩ := exists_basis_of_orthonormal b (fun n => if n = k then c • (b k + b l)
      else if n = l then c • (b k - b l) else b n) (by
    rw [orthonormal_iff_ite]
    intro n n'
    have h3 : ∀ x y : K, ⟪c • x, y⟫_ℂ = c * ⟪x, y⟫_ℂ := fun x y => by
      rw [inner_smul_left, hcs]
    have h4 : ∀ x y : K, ⟪x, c • y⟫_ℂ = c * ⟪x, y⟫_ℂ := fun x y => inner_smul_right _ _ _
    have e : ∀ n, n = k ∨ n = l ∨ n ≠ k ∧ n ≠ l := fun n => by tauto
    have hlk := hkl.symm
    rcases e n with h | h | ⟨hk, hl⟩ <;> rcases e n' with h' | h' | ⟨hk', hl'⟩
    all_goals simp only [*, ite_true, ite_false, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, b.inner_eq_ite]
    all_goals norm_num [← mul_assoc, ← mul_add, ← mul_sub, hcc, *, Ne.symm])
  refine ⟨b', fun ψ => ?_, fun ψ => ?_⟩
  · rw [hb']
    simp only [ite_true]
    rw [inner_smul_left, inner_add_left, hcs]
  · rw [hb']
    simp only [ite_eq_right hkl.symm, ite_true]
    rw [inner_smul_left, inner_sub_left, hcs]

omit [MeasurableSpace K] [BorelSpace K] hμ in
/-- The basis in which `b l` is multiplied by `i`. -/
private theorem exists_basis_phase [DecidableEq ι] (b : OrthonormalBasis ι ℂ K) {k l : ι}
    (hkl : k ≠ l) :
    ∃ b'' : OrthonormalBasis ι ℂ K, (∀ ψ, ⟪b'' k, ψ⟫_ℂ = ⟪b k, ψ⟫_ℂ)
      ∧ ∀ ψ, ⟪b'' l, ψ⟫_ℂ = -Complex.I * ⟪b l, ψ⟫_ℂ := by
  obtain ⟨b'', hb''⟩ := exists_basis_of_orthonormal b
    (fun n => if n = l then Complex.I • b l else b n) (by
    rw [orthonormal_iff_ite]
    intro n n'
    have h0 : ∀ x y, x ≠ y → ⟪b x, b y⟫_ℂ = 0 := fun x y h => by
      rw [b.inner_eq_ite, ite_eq_right h]
    have h1 : ∀ x, ⟪b x, b x⟫_ℂ = 1 := fun x => by rw [b.inner_eq_ite, ite_eq_left rfl]
    by_cases h : n = l <;> by_cases h' : n' = l
    · simp only [h, h', ite_true, inner_smul_left, inner_smul_right, h1, Complex.conj_I]
      simp
    · simp only [h, h', ite_true, ite_false, inner_smul_left, h0 l n' (Ne.symm h'),
        mul_zero, ite_eq_right (Ne.symm h')]
    · simp only [h, h', ite_true, ite_false, inner_smul_right, h0 n l h, mul_zero]
    · simp only [h, h', ite_false, b.inner_eq_ite])
  refine ⟨b'', fun ψ => ?_, fun ψ => ?_⟩
  · rw [hb'']
    simp only [ite_eq_right hkl]
  · rw [hb'']
    simp only [ite_true]
    rw [inner_smul_left, Complex.conj_I]

/-- A rotation of two basis vectors and a change of phase: `E |ψ_k|⁴ = 2 E |ψ_k|² |ψ_l|²`. -/
private theorem integral_coord_self_eq_two_mul [DecidableEq ι] (b : OrthonormalBasis ι ℂ K)
    {k l : ι} (hkl : k ≠ l) :
    ∫ ψ, ‖⟪b k, ψ⟫_ℂ‖ ^ 2 * ‖⟪b k, ψ⟫_ℂ‖ ^ 2 ∂μ
      = 2 * ∫ ψ, ‖⟪b k, ψ⟫_ℂ‖ ^ 2 * ‖⟪b l, ψ⟫_ℂ‖ ^ 2 ∂μ := by
  set m : ι → ι → ℝ := fun k l => ∫ ψ, ‖⟪b k, ψ⟫_ℂ‖ ^ 2 * ‖⟪b l, ψ⟫_ℂ‖ ^ 2 ∂μ with hm
  change m k k = 2 * m k l
  set c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with hc
  have hcc : c * c = 1 / 2 := by
    rw [hc, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]
    norm_num
  have hcs : conj c = c := Complex.conj_ofReal _
  obtain ⟨b', hk', hl'⟩ := exists_basis_rotate b hkl hcc hcs
  obtain ⟨b'', hk'', hl''⟩ := exists_basis_phase b hkl
  have h4 : ∀ n, ∫ ψ, ‖⟪b' n, ψ⟫_ℂ‖ ^ 2 * ‖⟪b' n, ψ⟫_ℂ‖ ^ 2 ∂μ = m n n := fun n =>
    hμ.integral_comp_basis b b' fun z => ‖z n‖ ^ 2 * ‖z n‖ ^ 2
  set R : ℝ := ∫ ψ, (⟪b k, ψ⟫_ℂ * conj ⟪b l, ψ⟫_ℂ).re ^ 2 ∂μ with hR
  have hRe : Integrable (fun ψ => (⟪b k, ψ⟫_ℂ * conj ⟪b l, ψ⟫_ℂ).re ^ 2) μ :=
    hμ.integrable (by fun_prop)
  have hIm : Integrable (fun ψ => (⟪b k, ψ⟫_ℂ * conj ⟪b l, ψ⟫_ℂ).im ^ 2) μ :=
    hμ.integrable (by fun_prop)
  have hphase : ∫ ψ, (⟪b k, ψ⟫_ℂ * conj ⟪b l, ψ⟫_ℂ).im ^ 2 ∂μ = R := by
    have h := hμ.integral_comp_basis b b'' fun z => (z k * conj (z l)).re ^ 2
    rw [← hR] at h
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ψ => ?_)
    simp only [hk'', hl'', map_mul, map_neg, Complex.conj_I, neg_neg]
    rw [mul_left_comm, Complex.I_mul_re, neg_sq]
  have hRm : R + R = m k l := by
    conv_lhs => arg 2; rw [← hphase]
    rw [hR, ← integral_add hRe hIm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ψ => ?_)
    simp only
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_mul, Complex.normSq_conj,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have hpt : ∀ ψ, ‖⟪b' k, ψ⟫_ℂ‖ ^ 2 * ‖⟪b' k, ψ⟫_ℂ‖ ^ 2
        + ‖⟪b' l, ψ⟫_ℂ‖ ^ 2 * ‖⟪b' l, ψ⟫_ℂ‖ ^ 2
      = (‖⟪b k, ψ⟫_ℂ‖ ^ 2 * ‖⟪b k, ψ⟫_ℂ‖ ^ 2) / 2
        + (‖⟪b l, ψ⟫_ℂ‖ ^ 2 * ‖⟪b l, ψ⟫_ℂ‖ ^ 2) / 2
        + ‖⟪b k, ψ⟫_ℂ‖ ^ 2 * ‖⟪b l, ψ⟫_ℂ‖ ^ 2
        + 2 * (⟪b k, ψ⟫_ℂ * conj ⟪b l, ψ⟫_ℂ).re ^ 2 := by
    intro ψ
    have hn : ‖c‖ ^ 2 = 1 / 2 := by
      rw [hc, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt zero_le_two, one_div]
    rw [hk', hl', norm_mul, norm_mul, mul_pow, mul_pow, hn]
    set x := ⟪b k, ψ⟫_ℂ
    set y := ⟪b l, ψ⟫_ℂ
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_sub]
    ring
  have h := integral_congr_ae (μ := μ) (Filter.Eventually.of_forall hpt)
  have i1 := hμ.integrable_coord b k k
  have i2 := hμ.integrable_coord b l l
  have i3 := hμ.integrable_coord b k l
  have J : ∫ ψ, ((‖⟪b k, ψ⟫_ℂ‖ ^ 2 * ‖⟪b k, ψ⟫_ℂ‖ ^ 2) / 2
        + (‖⟪b l, ψ⟫_ℂ‖ ^ 2 * ‖⟪b l, ψ⟫_ℂ‖ ^ 2) / 2
        + ‖⟪b k, ψ⟫_ℂ‖ ^ 2 * ‖⟪b l, ψ⟫_ℂ‖ ^ 2
        + 2 * (⟪b k, ψ⟫_ℂ * conj ⟪b l, ψ⟫_ℂ).re ^ 2) ∂μ
      = m k k / 2 + m l l / 2 + m k l + 2 * R := by
    rw [integral_add, integral_add, integral_add, integral_div, integral_div,
      integral_const_mul]
    all_goals exact hμ.integrable (by fun_prop)
  rw [integral_add (hμ.integrable (by fun_prop)) (hμ.integrable (by fun_prop)), h4, h4, J] at h
  have hll : m l l = m k k := by
    have h := hμ.integral_comp_basis b (b.reindex (Equiv.swap k l)) fun z => ‖z k‖ ^ 2 * ‖z k‖ ^ 2
    simpa only [OrthonormalBasis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_left] using h
  linarith

/-- `E |⟪b i, ψ⟫|² |⟪b j, ψ⟫|² = (1 + δ_ij) / (d (d + 1))`. -/
theorem integral_sq_norm_coord_mul [DecidableEq ι] (b : OrthonormalBasis ι ℂ K) (i j : ι) :
    ∫ ψ, ‖⟪b i, ψ⟫_ℂ‖ ^ 2 * ‖⟪b j, ψ⟫_ℂ‖ ^ 2 ∂μ
      = (1 + if i = j then 1 else 0) / (Fintype.card ι * (Fintype.card ι + 1)) := by
  have := hμ.isProbabilityMeasure
  set m : ι → ι → ℝ := fun k l => ∫ ψ, ‖⟪b k, ψ⟫_ℂ‖ ^ 2 * ‖⟪b l, ψ⟫_ℂ‖ ^ 2 ∂μ with hm
  -- permutations of the basis
  have hperm : ∀ (σ : Equiv.Perm ι) k l, m (σ k) (σ l) = m k l := fun σ k l => by
    have h := hμ.integral_comp_basis b (b.reindex σ.symm) fun z => ‖z k‖ ^ 2 * ‖z l‖ ^ 2
    simpa only [OrthonormalBasis.reindex_apply, Equiv.symm_symm] using h
  have hdiag : ∀ k, m k k = m i i := fun k => by
    have h := hperm (Equiv.swap i k) i i
    rwa [Equiv.swap_apply_left] at h
  -- all pairs of different indices are alike
  have hoff : ∀ k l, k ≠ l → m k l = m i i / 2 := fun k l hkl => by
    rw [← hdiag k, show m k k = 2 * m k l from hμ.integral_coord_self_eq_two_mul b hkl]
    ring
  have hsum : ∑ k, ∑ l, m k l = 1 := by
    have h : ∀ᵐ ψ ∂μ, ∑ k, ∑ l, ‖⟪b k, ψ⟫_ℂ‖ ^ 2 * ‖⟪b l, ψ⟫_ℂ‖ ^ 2 = 1 := by
      filter_upwards [hμ.ae_norm_eq_one] with ψ hψ
      rw [← Finset.sum_mul_sum, b.sum_sq_norm_inner_right, hψ, one_pow, mul_one]
    have h1 := integral_congr_ae h
    rw [integral_const, probReal_univ, one_smul,
      integral_finsetSum _ fun k _ => hμ.integrable (by fun_prop)] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun k _ =>
      (integral_finsetSum _ fun l _ => hμ.integrable_coord b k l).symm
  obtain ⟨q, hq⟩ : ∃ q, q = m i i := ⟨_, rfl⟩
  have hm' : ∀ k l, m k l = q / 2 * (1 + if k = l then 1 else 0) := fun k l => by
    split_ifs with h
    · rw [h, hdiag, hq]
      ring
    · rw [hoff k l h, hq]
      ring
  simp only [hm', ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hsum
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  change m i j = _
  rw [hm' i j, eq_div_iff (by positivity)]
  linear_combination (1 + (if i = j then (1 : ℝ) else 0)) * hsum

/-! ### Moments of `⟪ψ, A ψ⟫` -/

variable [CompleteSpace K]

private theorem moments_of_isSelfAdjoint {A : K →L[ℂ] K} (hA : IsSelfAdjoint A) :
    ∃ t q : ℝ, LinearMap.trace ℂ K A = t ∧ LinearMap.trace ℂ K (A * A : K →L[ℂ] K) = q ∧
      (∀ ψ, ⟪ψ, A ψ⟫_ℂ = ((⟪ψ, A ψ⟫_ℂ).re : ℂ)) ∧
      ∫ ψ, (⟪ψ, A ψ⟫_ℂ).re ∂μ = t / Module.finrank ℂ K ∧
      ∫ ψ, ((⟪ψ, A ψ⟫_ℂ).re - t / Module.finrank ℂ K) ^ 2 ∂μ
        = (q - t ^ 2 / Module.finrank ℂ K)
          / (Module.finrank ℂ K * (Module.finrank ℂ K + 1)) := by
  have := hμ.isProbabilityMeasure
  have hsym : (A : K →ₗ[ℂ] K).IsSymmetric := hA.isSymmetric
  set d := Module.finrank ℂ K with hd
  set b := hsym.eigenvectorBasis hd.symm with hb
  set a := hsym.eigenvalues hd.symm with ha
  have hAb : ∀ i, A (b i) = (a i : ℂ) • b i := fun i => hsym.apply_eigenvectorBasis hd.symm i
  have hbb : ∀ i, ⟪b i, b i⟫_ℂ = 1 := fun i => by rw [b.inner_eq_ite, ite_eq_left rfl]
  have hval : ∀ ψ, ⟪ψ, A ψ⟫_ℂ = ((∑ i, a i * ‖⟪b i, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    intro ψ
    rw [← b.sum_inner_mul_inner ψ (A ψ), Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : ⟪b i, A ψ⟫_ℂ = (a i : ℂ) * ⟪b i, ψ⟫_ℂ := by
      rw [show ⟪b i, A ψ⟫_ℂ = ⟪A (b i), ψ⟫_ℂ from (hsym _ _).symm, hAb, inner_smul_left,
        Complex.conj_ofReal]
    rw [h, mul_left_comm, ← inner_conj_symm ψ, Complex.conj_mul', Complex.ofReal_mul,
      Complex.ofReal_pow]
  have hre : ∀ ψ, (⟪ψ, A ψ⟫_ℂ).re = ∑ i, a i * ‖⟪b i, ψ⟫_ℂ‖ ^ 2 := fun ψ => by
    rw [hval, Complex.ofReal_re]
  have htr : LinearMap.trace ℂ K A = ((∑ i, a i : ℝ) : ℂ) := by
    rw [LinearMap.trace_eq_sum_inner _ b, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.coe_coe, hAb, inner_smul_right, hbb, mul_one]
  have htr2 : LinearMap.trace ℂ K (A * A : K →L[ℂ] K) = ((∑ i, a i ^ 2 : ℝ) : ℂ) := by
    rw [LinearMap.trace_eq_sum_inner _ b, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.coe_coe, mul_apply_eq_comp, hAb, map_smul, hAb,
      inner_smul_right, inner_smul_right, hbb, mul_one, Complex.ofReal_pow, sq]
  have h1 : ∫ ψ, (⟪ψ, A ψ⟫_ℂ).re ∂μ = (∑ i, a i) / d := by
    simp only [hre]
    rw [integral_finsetSum _ fun i _ => hμ.integrable (by fun_prop), Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, hμ.integral_sq_norm_coord, Fintype.card_fin, div_eq_mul_inv]
  have h2 : ∫ ψ, (⟪ψ, A ψ⟫_ℂ).re ^ 2 ∂μ
      = ((∑ i, a i) ^ 2 + ∑ i, a i ^ 2) / (d * (d + 1)) := by
    have hsq : ∀ ψ, (⟪ψ, A ψ⟫_ℂ).re ^ 2
        = ∑ i, ∑ j, a i * a j * (‖⟪b i, ψ⟫_ℂ‖ ^ 2 * ‖⟪b j, ψ⟫_ℂ‖ ^ 2) := fun ψ => by
      rw [hre, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [hsq]
    rw [integral_finsetSum _ fun i _ => hμ.integrable (by fun_prop)]
    have h : ∀ i, ∫ ψ, ∑ j, a i * a j * (‖⟪b i, ψ⟫_ℂ‖ ^ 2 * ‖⟪b j, ψ⟫_ℂ‖ ^ 2) ∂μ
        = (a i * ∑ j, a j + a i ^ 2) / (d * (d + 1)) := fun i => by
      rw [integral_finsetSum _ fun j _ => hμ.integrable (by fun_prop), sq (a i)]
      simp only [integral_const_mul, hμ.integral_sq_norm_coord_mul, Fintype.card_fin,
        mul_div_assoc', ← Finset.sum_div, mul_add, mul_one, mul_ite, mul_zero,
        Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.sum_div, Finset.sum_add_distrib,
      ← Finset.sum_mul]
    simp only [sq]
  refine ⟨∑ i, a i, ∑ i, a i ^ 2, htr, htr2, fun ψ => by rw [hre]; exact hval ψ, h1, ?_⟩
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hμ.finrank_pos.ne'
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  set t := ∑ i, a i with ht
  have i1 : Integrable (fun ψ => (⟪ψ, A ψ⟫_ℂ).re) μ := hμ.integrable (by fun_prop)
  have i2 : Integrable (fun ψ => (⟪ψ, A ψ⟫_ℂ).re ^ 2) μ := hμ.integrable (by fun_prop)
  have hexp : ∀ ψ, ((⟪ψ, A ψ⟫_ℂ).re - t / d) ^ 2
      = (⟪ψ, A ψ⟫_ℂ).re ^ 2 - 2 * (t / d) * (⟪ψ, A ψ⟫_ℂ).re + (t / d) ^ 2 := fun ψ => by ring
  simp only [hexp]
  rw [integral_add, integral_sub i2 (i1.const_mul _), integral_const_mul, integral_const,
    probReal_univ, one_smul, h1, h2]
  · field_simp
    ring
  · exact i2.sub (i1.const_mul _)
  · exact integrable_const _

omit [CompleteSpace K] in
/-- **First moment**: `E ⟪ψ, A ψ⟫ = Tr A / d`. -/
theorem integral_inner_apply (A : K →L[ℂ] K) :
    ∫ ψ, ⟪ψ, A ψ⟫_ℂ ∂μ = LinearMap.trace ℂ K A / Module.finrank ℂ K := by
  have : CompleteSpace K := FiniteDimensional.completeSpace ℂ K
  obtain ⟨B, C, hB, hC, hA, _⟩ := exists_selfAdjoint_add_I_smul A
  obtain ⟨tB, _, htB, _, hBr, hB1, _⟩ := hμ.moments_of_isSelfAdjoint hB
  obtain ⟨tC, _, htC, _, hCr, hC1, _⟩ := hμ.moments_of_isSelfAdjoint hC
  have h : ∀ ψ, ⟪ψ, A ψ⟫_ℂ
      = (((⟪ψ, B ψ⟫_ℂ).re : ℝ) : ℂ) + Complex.I * (((⟪ψ, C ψ⟫_ℂ).re : ℝ) : ℂ) := fun ψ => by
    rw [← hBr, ← hCr, hA, add_apply, smul_apply, inner_add_right, inner_smul_right]
  have htr : LinearMap.trace ℂ K A = tB + Complex.I * tC := by
    rw [hA, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
      map_smul, htB, htC, smul_eq_mul]
  simp only [h]
  rw [integral_add (hμ.integrable (by fun_prop)) (hμ.integrable (by fun_prop)),
    integral_const_mul, integral_complex_ofReal, integral_complex_ofReal, hB1, hC1, htr]
  push_cast
  ring

/-- **Second moment**:
`E |⟪ψ, A ψ⟫ - Tr A / d|² = (Tr (A†A) - |Tr A|²/d) / (d (d + 1))`. -/
theorem integral_sq_norm_inner_apply_sub (A : K →L[ℂ] K) :
    ∫ ψ, ‖⟪ψ, A ψ⟫_ℂ - LinearMap.trace ℂ K A / Module.finrank ℂ K‖ ^ 2 ∂μ
      = ((LinearMap.trace ℂ K (star A * A : K →L[ℂ] K)).re
          - ‖LinearMap.trace ℂ K A‖ ^ 2 / Module.finrank ℂ K)
        / (Module.finrank ℂ K * (Module.finrank ℂ K + 1)) := by
  obtain ⟨B, C, hB, hC, hA, hA'⟩ := exists_selfAdjoint_add_I_smul A
  obtain ⟨tB, qB, htB, hqB, hBr, _, hB2⟩ := hμ.moments_of_isSelfAdjoint hB
  obtain ⟨tC, qC, htC, hqC, hCr, _, hC2⟩ := hμ.moments_of_isSelfAdjoint hC
  set d := Module.finrank ℂ K with hd
  have htr : LinearMap.trace ℂ K A = tB + Complex.I * tC := by
    rw [hA, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
      map_smul, htB, htC, smul_eq_mul]
  have hnorm : ∀ x y : ℝ, ‖(x : ℂ) + Complex.I * y‖ ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
    rw [mul_comm, Complex.sq_norm, Complex.normSq_add_mul_I]
  have h : ∀ ψ, ‖⟪ψ, A ψ⟫_ℂ - LinearMap.trace ℂ K A / d‖ ^ 2
      = ((⟪ψ, B ψ⟫_ℂ).re - tB / d) ^ 2 + ((⟪ψ, C ψ⟫_ℂ).re - tC / d) ^ 2 := fun ψ => by
    rw [← hnorm]
    congr 2
    push_cast
    rw [← hBr, ← hCr, htr, hA, add_apply, smul_apply, inner_add_right, inner_smul_right]
    ring
  have hsq : (LinearMap.trace ℂ K (star A * A : K →L[ℂ] K)).re = qB + qC := by
    have h1 : (star A * A : K →L[ℂ] K)
        = B * B + C * C + Complex.I • (B * C - C * B) := by
      rw [hA', hA]
      simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I,
        smul_sub, neg_one_smul]
      abel
    have h2 : LinearMap.trace ℂ K (B * C - C * B : K →L[ℂ] K) = 0 := by
      rw [ContinuousLinearMap.toLinearMap_sub, map_sub, sub_eq_zero]
      exact LinearMap.trace_mul_comm ℂ (B : K →ₗ[ℂ] K) (C : K →ₗ[ℂ] K)
    rw [h1, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_add,
      ContinuousLinearMap.toLinearMap_smul, map_add, map_add, map_smul, h2, hqB, hqC, smul_zero,
      add_zero, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
  simp only [h]
  rw [integral_add (hμ.integrable (by fun_prop)) (hμ.integrable (by fun_prop)), hB2, hC2, hsq,
    htr, hnorm]
  ring

/-- `E |⟪ψ, A ψ⟫ - Tr A / d|² ≤ Tr (A†A) / (d (d + 1))`. -/
theorem integral_sq_norm_inner_apply_sub_le (A : K →L[ℂ] K) :
    ∫ ψ, ‖⟪ψ, A ψ⟫_ℂ - LinearMap.trace ℂ K A / Module.finrank ℂ K‖ ^ 2 ∂μ
      ≤ (LinearMap.trace ℂ K (star A * A : K →L[ℂ] K)).re
        / (Module.finrank ℂ K * (Module.finrank ℂ K + 1)) := by
  rw [hμ.integral_sq_norm_inner_apply_sub]
  gcongr
  exact sub_le_self _ (by positivity)

omit [CompleteSpace K] in
/-- **Concentration**: `P (|⟪ψ, A ψ⟫ - Tr A / d| ≥ ε) ≤ ‖A‖² / ((d + 1) ε²)`. -/
theorem measureReal_le_norm_inner_apply_sub (A : K →L[ℂ] K) {ε : ℝ}
    (hε : 0 < ε) :
    μ.real {ψ | ε ≤ ‖⟪ψ, A ψ⟫_ℂ - LinearMap.trace ℂ K A / Module.finrank ℂ K‖}
      ≤ ‖A‖ ^ 2 / ((Module.finrank ℂ K + 1) * ε ^ 2) := by
  have : CompleteSpace K := FiniteDimensional.completeSpace ℂ K
  have := hμ.isProbabilityMeasure
  set d := Module.finrank ℂ K with hd
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hμ.finrank_pos
  have htr : (LinearMap.trace ℂ K (star A * A : K →L[ℂ] K)).re ≤ d * ‖A‖ ^ 2 := by
    have b := stdOrthonormalBasis ℂ K
    rw [LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
    have h : ∀ i, (⟪b i, (star A * A : K →L[ℂ] K) (b i)⟫_ℂ).re ≤ ‖A‖ ^ 2 := fun i => by
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, ← RCLike.re_to_complex,
        inner_self_eq_norm_sq]
      have := A.le_opNorm (b i)
      rw [b.norm_eq_one, mul_one] at this
      exact pow_le_pow_left₀ (norm_nonneg _) this 2
    refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hvar : ∫ ψ, ‖⟪ψ, A ψ⟫_ℂ - LinearMap.trace ℂ K A / d‖ ^ 2 ∂μ ≤ ‖A‖ ^ 2 / (d + 1) := by
    refine (hμ.integral_sq_norm_inner_apply_sub_le A).trans ?_
    rw [← hd]
    refine (div_le_div_of_nonneg_right htr (by positivity)).trans_eq ?_
    field_simp
  have h := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (f := fun ψ => ‖⟪ψ, A ψ⟫_ℂ - LinearMap.trace ℂ K A / d‖ ^ 2)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hμ.integrable (by fun_prop)) (ε ^ 2)
  have hset : {ψ : K | ε ≤ ‖⟪ψ, A ψ⟫_ℂ - LinearMap.trace ℂ K A / d‖}
      = {ψ | ε ^ 2 ≤ ‖⟪ψ, A ψ⟫_ℂ - LinearMap.trace ℂ K A / d‖ ^ 2} := by
    ext ψ
    exact (pow_le_pow_iff_left₀ hε.le (norm_nonneg _) two_ne_zero).symm
  rw [hset, ← div_div, le_div_iff₀ (pow_pos hε 2), mul_comm]
  exact h.trans hvar

end IsInvariantSphereMeasure

end PhysicsMath.Mathematics
