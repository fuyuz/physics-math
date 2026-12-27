module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import PhysicsMath.Mathematics.QuadraticMeasures

/-!
# Projection-valued measures and the integrals of bounded functions

A projection-valued measure on a measurable space `α` assigns to every measurable set an orthogonal
projection on a complex Hilbert space, strongly σ-additively and with `E(s ∩ t) = E(s) E(t)`.
It gives the finite measures `μ_ψ(s) = ⟪ψ, E(s) ψ⟫` and, for every bounded measurable `f`, the
operator `∫ f dE`. Pure mathematics; no physical assumption is used.

## Main definitions
- `ProjectionValuedMeasure α H`
- `ProjectionValuedMeasure.measure ψ`: the measure `μ_ψ`
- `ProjectionValuedMeasure.integral f`: the operator `∫ f dE`
- `QuadraticMeasures.toPVM`, `ProjectionValuedMeasure.map`, `ProjectionValuedMeasure.unitaryConj`

## Main results
- `real_measure_univ`: `μ_ψ` has total mass `‖ψ‖²`
- `inner_integral_self`: `⟪ψ, (∫f dE) ψ⟫ = ∫ f dμ_ψ`
- `integral_mul`, `adjoint_integral`: `∫fg = ∫f ∫g`, `(∫f)* = ∫conj f`
- `norm_sq_integral`: `‖(∫f dE) ψ‖² = ∫ ‖f‖² dμ_ψ`

## References
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* I, §VII.3 and §VIII.3
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped InnerProductSpace ComplexConjugate Topology ENNReal

namespace PhysicsMath.Mathematics

/-- A projection-valued measure on `α` with values in the operators of `H`. -/
structure ProjectionValuedMeasure (α H : Type*) [MeasurableSpace α] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- The projection `E(s)`. -/
  proj : Set α → H →L[ℂ] H
  /-- By convention `E(s) = 0` if `s` is not measurable, so that two projection-valued measures
  that agree on measurable sets are equal. -/
  proj_of_not_measurable : ∀ s, ¬MeasurableSet s → proj s = 0
  /-- Each `E(s)` is an orthogonal projection. -/
  isStarProjection : ∀ s, IsStarProjection (proj s)
  /-- `E(α) = 1`. -/
  proj_univ : proj univ = 1
  /-- `E(s ∩ t) = E(s) E(t)`. -/
  proj_inter : ∀ s t, MeasurableSet s → MeasurableSet t → proj (s ∩ t) = proj s * proj t
  /-- Strong σ-additivity. -/
  hasSum_proj : ∀ s : ℕ → Set α, (∀ n, MeasurableSet (s n)) → Pairwise (Function.onFun Disjoint s) →
    ∀ ψ, HasSum (fun n => proj (s n) ψ) (proj (⋃ n, s n) ψ)

namespace ProjectionValuedMeasure

variable {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
variable (E : ProjectionValuedMeasure α H) {f g : α → ℂ}

/-- Two projection-valued measures that agree on measurable sets are equal. -/
theorem ext_of_measurable {E F : ProjectionValuedMeasure α H}
    (h : ∀ s, MeasurableSet s → E.proj s = F.proj s) : E = F := by
  have : E.proj = F.proj := by
    funext s
    by_cases hs : MeasurableSet s
    · exact h s hs
    · rw [E.proj_of_not_measurable s hs, F.proj_of_not_measurable s hs]
  cases E
  cases F
  congr

/-- `E(∅) = 0`. -/
theorem proj_empty : E.proj ∅ = 0 := by
  refine ContinuousLinearMap.ext fun ψ => ?_
  have h := E.hasSum_proj (fun _ => ∅) (fun _ => MeasurableSet.empty)
    (fun _ _ _ => disjoint_bot_left) ψ
  rw [iUnion_empty] at h
  have := h.summable.tendsto_atTop_zero
  exact tendsto_nhds_unique tendsto_const_nhds this

/-- `⟪ψ, E(s) ψ⟫ = ‖E(s) ψ‖²`. -/
theorem inner_proj_self (s : Set α) (ψ : H) :
    ⟪ψ, E.proj s ψ⟫_ℂ = ((‖E.proj s ψ‖ ^ 2 : ℝ) : ℂ) := by
  have hsymm := (E.isStarProjection s).isSelfAdjoint.isSymmetric ψ (E.proj s ψ)
  have hidem : E.proj s (E.proj s ψ) = E.proj s ψ := by
    rw [← mul_apply_eq_comp, (E.isStarProjection s).isIdempotentElem.eq]
  simp only [ContinuousLinearMap.coe_coe] at hsymm
  rw [hidem] at hsymm
  rw [← hsymm, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

/-- The squared norms `‖E(s n) ψ‖²` of disjoint sets add up. -/
theorem hasSum_norm_sq_proj (s : ℕ → Set α) (hs : ∀ n, MeasurableSet (s n))
    (hd : Pairwise (Function.onFun Disjoint s)) (ψ : H) :
    HasSum (fun n => ‖E.proj (s n) ψ‖ ^ 2) (‖E.proj (⋃ n, s n) ψ‖ ^ 2) := by
  have h := ((E.hasSum_proj s hs hd ψ).mapL (innerSL ℂ ψ)).mapL Complex.reCLM
  simpa only [innerSL_apply_apply, Complex.reCLM_apply, E.inner_proj_self, Complex.ofReal_re]
    using h

/-- The measure `μ_ψ(s) = ⟪ψ, E(s) ψ⟫`. -/
noncomputable def measure (ψ : H) : Measure α :=
  Measure.ofMeasurable (fun s _ => ‖E.proj s ψ‖ₑ ^ 2) (by simp [E.proj_empty])
    (fun s hs hd => by
      have h := E.hasSum_norm_sq_proj s hs hd ψ
      have h2 := ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg _) h.summable
      rw [h.tsum_eq] at h2
      simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using h2)

/-- `μ_ψ(s) = ‖E(s) ψ‖²`. -/
theorem measure_apply (ψ : H) {s : Set α} (hs : MeasurableSet s) :
    E.measure ψ s = ‖E.proj s ψ‖ₑ ^ 2 := Measure.ofMeasurable_apply s hs

instance (ψ : H) : IsFiniteMeasure (E.measure ψ) := by
  refine ⟨?_⟩
  rw [E.measure_apply ψ MeasurableSet.univ]
  exact ENNReal.pow_lt_top eNorm_lt_top

/-- `μ_ψ(s) = ‖E(s) ψ‖²`, as a real number. -/
theorem real_measure (ψ : H) {s : Set α} (hs : MeasurableSet s) :
    (E.measure ψ).real s = ‖E.proj s ψ‖ ^ 2 := by
  rw [measureReal_def, E.measure_apply ψ hs, ENNReal.toReal_pow, toReal_eNorm]

/-- `μ_ψ` has total mass `‖ψ‖²`. -/
theorem real_measure_univ (ψ : H) : (E.measure ψ).real univ = ‖ψ‖ ^ 2 := by
  rw [E.real_measure ψ MeasurableSet.univ, E.proj_univ, one_apply_eq_self]

/-- `μ_ψ` is a probability measure for a unit vector `ψ`. -/
theorem isProbabilityMeasure_measure {ψ : H} (hψ : ‖ψ‖ = 1) :
    IsProbabilityMeasure (E.measure ψ) := by
  refine ⟨?_⟩
  rw [E.measure_apply ψ MeasurableSet.univ, E.proj_univ, one_apply_eq_self, ← ofReal_norm, hψ]
  simp

/-- `⟪ψ, E(s) ψ⟫ = μ_ψ(s)`. -/
theorem inner_proj_eq_measure (ψ : H) {s : Set α} (hs : MeasurableSet s) :
    ⟪ψ, E.proj s ψ⟫_ℂ = ((E.measure ψ).real s : ℂ) := by
  rw [E.inner_proj_self, E.real_measure ψ hs]

/-- The measures of a projection-valued measure. -/
noncomputable def toQuadraticMeasures : QuadraticMeasures α H where
  measure := E.measure
  isFiniteMeasure _ := inferInstance
  real_univ := E.real_measure_univ
  compat n c χ h s hs := by
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (h (E.proj s))
    rw [integral_indicator_one_complex _ hs, E.inner_proj_eq_measure _ hs]

/-- The operator `∫ f dE` for a bounded measurable `f`; zero for other `f`. -/
noncomputable def integral (f : α → ℂ) : H →L[ℂ] H := E.toQuadraticMeasures.op f

/-- **The quadratic form of `∫ f dE`** is `∫ f dμ_ψ`. -/
theorem inner_integral_self (hf : IsBddMeasurable f) (ψ : H) :
    ⟪ψ, E.integral f ψ⟫_ℂ = ∫ x, f x ∂E.measure ψ := E.toQuadraticMeasures.inner_op_self hf ψ

/-- `∫ 1_s dE = E(s)`. -/
theorem integral_indicator {s : Set α} (hs : MeasurableSet s) :
    E.integral (s.indicator 1) = E.proj s := by
  refine clm_ext_inner_self fun ψ => ?_
  rw [E.inner_integral_self (IsBddMeasurable.indicator hs),
    integral_indicator_one_complex _ hs, E.inner_proj_eq_measure ψ hs]

/-- `∫ (f + g) dE = ∫ f dE + ∫ g dE`. -/
theorem integral_add (hf : IsBddMeasurable f) (hg : IsBddMeasurable g) :
    E.integral (f + g) = E.integral f + E.integral g := E.toQuadraticMeasures.op_add hf hg

/-- `∫ (f - g) dE = ∫ f dE - ∫ g dE`. -/
theorem integral_sub (hf : IsBddMeasurable f) (hg : IsBddMeasurable g) :
    E.integral (f - g) = E.integral f - E.integral g := E.toQuadraticMeasures.op_sub hf hg

/-- `∫ a f dE = a ∫ f dE`. -/
theorem integral_smul (a : ℂ) (hf : IsBddMeasurable f) :
    E.integral (a • f) = a • E.integral f := E.toQuadraticMeasures.op_smul a hf

/-- `∫ 1 dE = 1`. -/
theorem integral_one : E.integral 1 = 1 := E.toQuadraticMeasures.op_one

/-- `(∫ f dE)* = ∫ conj f dE`. -/
theorem adjoint_integral (hf : IsBddMeasurable f) :
    ContinuousLinearMap.adjoint (E.integral f) = E.integral (fun x => conj (f x)) :=
  E.toQuadraticMeasures.adjoint_op hf

/-- **Multiplicativity**: `∫ f g dE = ∫ f dE ∫ g dE`. -/
theorem integral_mul (hf : IsBddMeasurable f) (hg : IsBddMeasurable g) :
    E.integral (f * g) = E.integral f * E.integral g := by
  refine E.toQuadraticMeasures.op_mul (fun s t hs ht => ?_) hf hg
  change E.integral _ = E.integral _ * E.integral _
  rw [← inter_indicator_one, E.integral_indicator (hs.inter ht), E.integral_indicator hs,
    E.integral_indicator ht, E.proj_inter s t hs ht]

/-- The integrals commute with each other. -/
theorem commute_integral (hf : IsBddMeasurable f) (hg : IsBddMeasurable g) :
    Commute (E.integral f) (E.integral g) := by
  rw [commute_iff_eq, ← E.integral_mul hf hg, ← E.integral_mul hg hf, mul_comm]

/-- `‖(∫ f dE) ψ‖² = ∫ ‖f‖² dμ_ψ`. -/
theorem norm_sq_integral (hf : IsBddMeasurable f) (ψ : H) :
    ‖E.integral f ψ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂E.measure ψ := by
  have h : ⟪E.integral f ψ, E.integral f ψ⟫_ℂ = ∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂E.measure ψ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, E.adjoint_integral hf, ← mul_apply_eq_comp,
      ← E.integral_mul hf.star hf, E.inner_integral_self (hf.star.mul hf)]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, Complex.conj_mul', Complex.ofReal_pow]
  rw [integral_complex_ofReal, inner_self_eq_norm_sq_to_K] at h
  exact Complex.ofReal_injective (by rw [Complex.ofReal_pow]; exact h)

/-- `‖∫ f dE ψ‖ ≤ C ‖ψ‖` if `‖f‖ ≤ C`. -/
theorem norm_integral_apply_le (hf : IsBddMeasurable f) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x, ‖f x‖ ≤ C) (ψ : H) : ‖E.integral f ψ‖ ≤ C * ‖ψ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))).mp ?_
  rw [E.norm_sq_integral hf, mul_pow, ← E.real_measure_univ ψ, mul_comm, ← smul_eq_mul,
    ← MeasureTheory.integral_const]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) (integrable_const _)
    (Eventually.of_forall fun x => ?_)
  exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2

/-- The measure of the vector `(∫ g dE) ψ` has the density `‖g‖²` with respect to `μ_ψ`. -/
theorem measure_integral_apply (hg : IsBddMeasurable g) (ψ : H) :
    E.measure (E.integral g ψ) = (E.measure ψ).withDensity (fun x => ‖g x‖ₑ ^ 2) := by
  refine Measure.ext fun s hs => ?_
  have hS := IsBddMeasurable.indicator (α := α) hs
  rw [withDensity_apply _ hs]
  have hint : Integrable (fun x => ‖g x‖ ^ 2) (E.measure ψ) := by
    obtain ⟨C, hC0, hC⟩ := hg.exists_nonneg_bound
    refine Integrable.of_bound ((hg.measurable.norm.pow_const 2).aestronglyMeasurable) (C ^ 2)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2
  have h1 : (E.measure (E.integral g ψ)).real s = ∫ x in s, ‖g x‖ ^ 2 ∂E.measure ψ := by
    rw [E.real_measure _ hs, ← E.integral_indicator hs, ← mul_apply_eq_comp,
      ← E.integral_mul hS hg, E.norm_sq_integral (hS.mul hg), ← MeasureTheory.integral_indicator hs]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ s <;> simp [hx]
  rw [← ofReal_measureReal, h1, ofReal_integral_eq_lintegral_ofReal hint.integrableOn
    (Eventually.of_forall fun _ => sq_nonneg _)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The image of a projection-valued measure under a measurable map: `(g_* E)(s) = E(g⁻¹ s)`. -/
noncomputable def map {β : Type*} [MeasurableSpace β] (g : α → β) (hg : Measurable g) :
    ProjectionValuedMeasure β H := by
  classical
  exact
  { proj := fun s => if MeasurableSet s then E.proj (g ⁻¹' s) else 0
    proj_of_not_measurable := fun s hs => ite_eq_right hs
    isStarProjection := fun s => by
      split_ifs
      exacts [E.isStarProjection _, IsStarProjection.zero _]
    proj_univ := by simp [E.proj_univ]
    proj_inter := fun s t hs ht => by
      simp only [ite_eq_left hs, ite_eq_left ht, ite_eq_left (hs.inter ht),
        preimage_inter]
      exact E.proj_inter _ _ (hg hs) (hg ht)
    hasSum_proj := fun s hs hd ψ => by
      simp only [ite_eq_left (hs _), ite_eq_left (MeasurableSet.iUnion hs),
        preimage_iUnion]
      exact E.hasSum_proj _ (fun n => hg (hs n)) (fun i j h => (hd h).preimage g) ψ }

/-- `(g_* E)(s) = E(g⁻¹ s)`. -/
theorem map_proj {β : Type*} [MeasurableSpace β] {g : α → β} (hg : Measurable g) {s : Set β}
    (hs : MeasurableSet s) : (E.map g hg).proj s = E.proj (g ⁻¹' s) := ite_eq_left hs

/-- The measures of `g_* E` are the image measures. -/
theorem measure_map {β : Type*} [MeasurableSpace β] {g : α → β} (hg : Measurable g) (ψ : H) :
    (E.map g hg).measure ψ = (E.measure ψ).map g := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hg hs, (E.map g hg).measure_apply ψ hs, E.measure_apply ψ (hg hs),
    E.map_proj hg hs]

/-- `∫ f d(g_* E) = ∫ f ∘ g dE`. -/
theorem integral_map {β : Type*} [MeasurableSpace β] {g : α → β} (hg : Measurable g)
    {f : β → ℂ} (hf : IsBddMeasurable f) : (E.map g hg).integral f = E.integral (f ∘ g) := by
  have hfg : IsBddMeasurable (f ∘ g) := by
    obtain ⟨C, hC⟩ := hf.bound
    exact ⟨hf.measurable.comp hg, C, fun x => hC (g x)⟩
  refine clm_ext_inner_self fun ψ => ?_
  rw [(E.map g hg).inner_integral_self hf, E.inner_integral_self hfg, E.measure_map hg,
    MeasureTheory.integral_map hg.aemeasurable hf.measurable.aestronglyMeasurable]
  rfl

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The projection-valued measure `W E W⁻¹` obtained by a unitary `W`. -/
noncomputable def unitaryConj (W : H ≃ₗᵢ[ℂ] K) : ProjectionValuedMeasure α K where
  proj s := W.conjStarAlgEquiv (E.proj s)
  proj_of_not_measurable s hs := by rw [E.proj_of_not_measurable s hs, map_zero]
  isStarProjection s := (E.isStarProjection s).map W.conjStarAlgEquiv
  proj_univ := by rw [E.proj_univ, map_one]
  proj_inter s t hs ht := by rw [E.proj_inter s t hs ht, map_mul]
  hasSum_proj s hs hd ψ := by
    have h := (E.hasSum_proj s hs hd (W.symm ψ)).mapL
      (W.toContinuousLinearEquiv : H →L[ℂ] K)
    exact h

/-- `(W E W⁻¹)(s) ψ = W E(s) W⁻¹ ψ`. -/
theorem unitaryConj_proj_apply (W : H ≃ₗᵢ[ℂ] K) (s : Set α) (ψ : K) :
    (E.unitaryConj W).proj s ψ = W (E.proj s (W.symm ψ)) := rfl

/-- The measures of `W E W⁻¹`. -/
theorem measure_unitaryConj (W : H ≃ₗᵢ[ℂ] K) (ψ : K) :
    (E.unitaryConj W).measure ψ = E.measure (W.symm ψ) := by
  refine Measure.ext fun s hs => ?_
  rw [(E.unitaryConj W).measure_apply ψ hs, E.measure_apply _ hs, E.unitaryConj_proj_apply,
    ← ofReal_norm, W.norm_map, ofReal_norm]

/-- `∫ f d(W E W⁻¹) = W (∫ f dE) W⁻¹`. -/
theorem integral_unitaryConj_apply (W : H ≃ₗᵢ[ℂ] K) (hf : IsBddMeasurable f) (ψ : K) :
    (E.unitaryConj W).integral f ψ = W (E.integral f (W.symm ψ)) := by
  have : (E.unitaryConj W).integral f = W.conjStarAlgEquiv (E.integral f) := by
    refine clm_ext_inner_self fun χ => ?_
    rw [(E.unitaryConj W).inner_integral_self hf, E.measure_unitaryConj,
      ← E.inner_integral_self hf (W.symm χ), ← W.inner_map_map, W.apply_symm_apply]
    rfl
  rw [this]
  rfl

end ProjectionValuedMeasure

namespace QuadraticMeasures

variable {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
variable (μ : QuadraticMeasures α H)
  (h : ∀ s t : Set α, MeasurableSet s → MeasurableSet t →
    μ.op (s.indicator 1 * t.indicator 1) = μ.op (s.indicator 1) * μ.op (t.indicator 1))

/-- `‖(∫ 1_s) ψ‖² = μ_ψ(s)`, if the integral is multiplicative. -/
theorem norm_sq_op_indicator
    (h : ∀ s t : Set α, MeasurableSet s → MeasurableSet t →
      μ.op (s.indicator 1 * t.indicator 1) = μ.op (s.indicator 1) * μ.op (t.indicator 1))
    {s : Set α} (hs : MeasurableSet s) (ψ : H) :
    ‖μ.op (s.indicator 1) ψ‖ ^ 2 = (μ.measure ψ).real s := by
  have hS := IsBddMeasurable.indicator (α := α) hs
  have hsa : ContinuousLinearMap.adjoint (μ.op (s.indicator 1)) = μ.op (s.indicator 1) := by
    rw [μ.adjoint_op hS]
    congr 1
    funext x
    by_cases hx : x ∈ s <;> simp [hx]
  have key : ⟪μ.op (s.indicator 1) ψ, μ.op (s.indicator 1) ψ⟫_ℂ = ((μ.measure ψ).real s : ℂ) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hsa, ← mul_apply_eq_comp, ← h s s hs hs,
      ← inter_indicator_one, inter_self, μ.inner_op_self hS, integral_indicator_one_complex _ hs]
  rw [inner_self_eq_norm_sq_to_K] at key
  exact Complex.ofReal_injective (by rw [Complex.ofReal_pow]; exact key)

open Classical in
/-- **The projection-valued measure of a family of measures** whose integral is multiplicative. -/
noncomputable def toPVM : ProjectionValuedMeasure α H where
  proj s := if MeasurableSet s then μ.op (s.indicator 1) else 0
  proj_of_not_measurable s hs := ite_eq_right hs
  isStarProjection s := by
    split_ifs with hs
    swap
    · exact IsStarProjection.zero _
    have hS := IsBddMeasurable.indicator (α := α) hs
    constructor
    · rw [IsIdempotentElem, ← h s s hs hs, ← inter_indicator_one, inter_self]
    · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, μ.adjoint_op hS]
      congr 1
      funext x
      by_cases hx : x ∈ s <;> simp [hx]
  proj_univ := by rw [ite_eq_left MeasurableSet.univ, indicator_univ, μ.op_one]
  proj_inter s t hs ht := by
    rw [ite_eq_left hs, ite_eq_left ht, ite_eq_left (hs.inter ht),
      inter_indicator_one, h s t hs ht]
  hasSum_proj s hs hd ψ := by
    have hU := MeasurableSet.iUnion hs
    simp only [ite_eq_left (hs _), ite_eq_left hU]
    set U : ℕ → Set α := fun N => ⋃ n ∈ Finset.range N, s n with hUN
    have hUm : ∀ N, MeasurableSet (U N) := fun N =>
      Finset.measurableSet_biUnion _ fun n _ => hs n
    have hsum : ∀ N, ∑ n ∈ Finset.range N, μ.op ((s n).indicator 1) = μ.op ((U N).indicator 1) := by
      intro N
      induction N with
      | zero =>
        have : U 0 = ∅ := by simp [hUN]
        rw [Finset.sum_range_zero, this, indicator_empty]
        have := μ.op_smul 0 (IsBddMeasurable.one (α := α))
        rw [zero_smul, zero_smul] at this
        exact this.symm
      | succ N ih =>
        have hU' : U (N + 1) = U N ∪ s N := by
          simp only [hUN, Finset.range_add_one, Finset.set_biUnion_insert, union_comm]
        have hdis : Disjoint (U N) (s N) := by
          rw [hUN]
          simp only [disjoint_iUnion_left]
          exact fun n hn => hd (Finset.mem_range.mp hn).ne
        rw [Finset.sum_range_succ, ih, hU', indicator_union_of_disjoint hdis,
          ← μ.op_add (IsBddMeasurable.indicator (hUm N)) (IsBddMeasurable.indicator (hs N))]
        rfl
    have htend : Tendsto (fun N => μ.op ((U N).indicator 1) ψ) atTop
        (𝓝 (μ.op ((⋃ n, s n).indicator 1) ψ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsub : ∀ N, U N ⊆ ⋃ n, s n := fun N => iUnion₂_subset fun n _ => subset_iUnion s n
      have hD : ∀ N, MeasurableSet ((⋃ n, s n) \ U N) := fun N => hU.diff (hUm N)
      have hnorm : ∀ N, ‖μ.op ((U N).indicator 1) ψ - μ.op ((⋃ n, s n).indicator 1) ψ‖
          = Real.sqrt ((μ.measure ψ).real ((⋃ n, s n) \ U N)) := by
        intro N
        rw [← μ.norm_sq_op_indicator h (hD N), Real.sqrt_sq (norm_nonneg _), norm_sub_rev,
          indicator_sdiff (hsub N), μ.op_sub (IsBddMeasurable.indicator hU)
            (IsBddMeasurable.indicator (hUm N))]
        rfl
      simp only [hnorm]
      have h0 : Tendsto (fun N => μ.measure ψ ((⋃ n, s n) \ U N)) atTop (𝓝 0) := by
        have hanti : Antitone fun N => (⋃ n, s n) \ U N := fun a b hab =>
          sdiff_subset_sdiff_right (biUnion_subset_biUnion_left
            (Finset.range_subset_range.mpr hab))
        have := tendsto_measure_iInter_atTop (μ := μ.measure ψ)
          (fun N => (hD N).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
        have he : ⋂ N, (⋃ n, s n) \ U N = ∅ := by
          refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
          rw [mem_iInter] at hx
          obtain ⟨n, hn⟩ := mem_iUnion.mp (hx 0).1
          exact (hx (n + 1)).2 (mem_biUnion (Finset.self_mem_range_succ n) hn)
        rwa [he, measure_empty] at this
      have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
      have h2 := h1.sqrt
      rwa [ENNReal.toReal_zero, Real.sqrt_zero] at h2
    have hcongr : ∀ N, ∑ n ∈ Finset.range N, μ.op ((s n).indicator 1) ψ
        = μ.op ((U N).indicator 1) ψ := fun N => by rw [← sum_apply, hsum]
    have hsq : Summable fun n => ‖μ.op ((s n).indicator 1) ψ‖ ^ 2 := by
      refine summable_of_sum_range_le (c := (μ.measure ψ).real univ) (fun _ => sq_nonneg _)
        fun N => ?_
      simp only [μ.norm_sq_op_indicator h (hs _)]
      rw [← measureReal_biUnion_finset (fun a _ b _ hab => hd hab) (fun n _ => hs n)]
      exact measureReal_mono (subset_univ _)
    have hsm : Summable fun n => μ.op ((s n).indicator 1) ψ := by
      have horth : OrthogonalFamily ℂ (fun n => (μ.op ((s n).indicator 1 : α → ℂ)).range)
          fun n => (μ.op ((s n).indicator 1 : α → ℂ)).range.subtypeₗᵢ := by
        intro i j hij x y
        obtain ⟨a, ha⟩ := x.2
        obtain ⟨b, hb⟩ := y.2
        change ⟪(x : H), (y : H)⟫_ℂ = 0
        rw [← ha, ← hb]
        have hsa : ContinuousLinearMap.adjoint (μ.op ((s i).indicator 1))
            = μ.op ((s i).indicator 1) := by
          rw [μ.adjoint_op (IsBddMeasurable.indicator (hs i))]
          congr 1
          funext x
          by_cases hx : x ∈ s i <;> simp [hx]
        change ⟪μ.op ((s i).indicator 1) a, μ.op ((s j).indicator 1) b⟫_ℂ = 0
        rw [← ContinuousLinearMap.adjoint_inner_right, hsa, ← mul_apply_eq_comp,
          ← h _ _ (hs i) (hs j), ← inter_indicator_one, (hd hij).inter_eq, indicator_empty]
        have h0 := μ.op_smul 0 (IsBddMeasurable.one (α := α))
        rw [zero_smul, zero_smul] at h0
        change ⟪a, μ.op 0 b⟫_ℂ = 0
        rw [h0, zero_apply, inner_zero_right]
      exact (horth.summable_iff_norm_sq_summable
        (fun n => ⟨μ.op ((s n).indicator 1) ψ, ψ, rfl⟩)).mpr hsq
    have := tendsto_nhds_unique (hsm.hasSum.tendsto_sum_nat) (htend.congr fun N => (hcongr N).symm)
    exact this ▸ hsm.hasSum

/-- `E(s) = ∫ 1_s`. -/
theorem toPVM_proj {s : Set α} (hs : MeasurableSet s) :
    (μ.toPVM h).proj s = μ.op (s.indicator 1) := ite_eq_left hs

/-- The measures of `toPVM` are the given ones. -/
theorem measure_toPVM (ψ : H) : (μ.toPVM h).measure ψ = μ.measure ψ := by
  refine Measure.ext fun s hs => ?_
  rw [(μ.toPVM h).measure_apply ψ hs, μ.toPVM_proj h hs, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), μ.norm_sq_op_indicator h hs, ofReal_measureReal]

/-- The integrals of `toPVM` are the given operators. -/
theorem integral_toPVM {f : α → ℂ} (hf : IsBddMeasurable f) :
    (μ.toPVM h).integral f = μ.op f := by
  refine clm_ext_inner_self fun ψ => ?_
  rw [(μ.toPVM h).inner_integral_self hf, μ.inner_op_self hf, μ.measure_toPVM]

end QuadraticMeasures

end PhysicsMath.Mathematics
