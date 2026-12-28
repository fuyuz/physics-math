module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space
public import PhysicsMath.Mathematics.SpectralTheorem

/-!
# Multiplication operators on `L²`

For a measurable real function `g` on a measure space `(α, ν)`, multiplication by `g` with the
domain `{ψ | g ψ ∈ L²}` is self-adjoint, and its spectral measure `E(s)` is multiplication by the
indicator function of `g⁻¹(s)`. Hence `μ_ψ` is the image of `|ψ|² ν` under `g`. Pure mathematics;
no physical assumption is used.

## Main definitions
- `mulCLM h`: multiplication by a bounded measurable `h`
- `multiplicationPVM hg`: the projection-valued measure of `g`
- `multiplicationPMap hg`: the operator of multiplication by `g`

## Main results
- `isSelfAdjoint_multiplicationPMap`
- `mem_domain_multiplicationPMap_iff`, `multiplicationPMap_ae`: domain and values
- `spectralMeasure_multiplicationPMap`: the spectral measure
- `measure_multiplicationPVM`: `μ_ψ = g_*(|ψ|² ν)`

## References
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* I, §VIII.3
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped InnerProductSpace ComplexConjugate Topology ENNReal

namespace PhysicsMath.Mathematics

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {h k : α → ℂ}

/-- A bounded measurable multiple of an `L²` function is in `L²`. -/
theorem memLp_bdd_mul (hh : IsBddMeasurable h) (ψ : Lp ℂ 2 ν) :
    MemLp (fun x => h x * ψ x) 2 ν := by
  obtain ⟨C, hC⟩ := hh.bound
  refine MemLp.of_le_mul (c := C) (Lp.memLp ψ)
    (hh.measurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ))
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-- Multiplication by a bounded measurable function, as a linear map. -/
noncomputable def mulLinear (hh : IsBddMeasurable h) : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ν where
  toFun ψ := (memLp_bdd_mul hh ψ).toLp _
  map_add' ψ φ := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_add ψ φ] with x hx
    rw [hx]
    simp only [Pi.add_apply, mul_add]
  map_smul' a ψ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_smul a ψ] with x hx
    rw [hx]
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]

open Classical in
/-- Multiplication by `h` on `L²`. It is zero if `h` is not bounded and measurable. -/
noncomputable def mulCLM (h : α → ℂ) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  if hh : IsBddMeasurable h then
    LinearMap.mkContinuous (mulLinear hh) hh.exists_nonneg_bound.choose fun ψ => by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_bdd_mul hh ψ)] with x hx
      change ‖(memLp_bdd_mul hh ψ).toLp _ x‖ ≤ _
      rw [hx, norm_mul]
      exact mul_le_mul_of_nonneg_right (hh.exists_nonneg_bound.choose_spec.2 x) (norm_nonneg _)
  else 0

/-- `(h ψ)(x) = h(x) ψ(x)` almost everywhere. -/
theorem mulCLM_ae (hh : IsBddMeasurable h) (ψ : Lp ℂ 2 ν) :
    mulCLM h ψ =ᵐ[ν] fun x => h x * ψ x := by
  rw [mulCLM, dite_eq_left_of_eq_true (eq_true hh)]
  exact MemLp.coeFn_toLp (memLp_bdd_mul hh ψ)

/-- `h (k ψ) = (h k) ψ`. -/
theorem mulCLM_mul (hh : IsBddMeasurable h) (hk : IsBddMeasurable k) :
    mulCLM (ν := ν) (h * k) = mulCLM h * mulCLM k := by
  refine ContinuousLinearMap.ext fun ψ => Lp.ext ?_
  rw [mul_apply_eq_comp]
  filter_upwards [mulCLM_ae (hh.mul hk) ψ, mulCLM_ae hh (mulCLM k ψ), mulCLM_ae hk ψ]
    with x h1 h2 h3
  rw [h1, h2, h3, Pi.mul_apply, mul_assoc]

/-- Multiplication by a real bounded measurable function is symmetric. -/
theorem inner_mulCLM_real {h : α → ℂ} (hh : IsBddMeasurable h) (hr : ∀ x, conj (h x) = h x)
    (φ ψ : Lp ℂ 2 ν) : ⟪mulCLM h φ, ψ⟫_ℂ = ⟪φ, mulCLM h ψ⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulCLM_ae hh φ, mulCLM_ae hh ψ] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, hr]
  ring

/-- The density `|ψ|² ν`. -/
noncomputable def densityMeasure (ψ : Lp ℂ 2 ν) : Measure α := ν.withDensity fun x => ‖ψ x‖ₑ ^ 2

/-- `∫ h |ψ|² dν = ⟪ψ, h ψ⟫`. -/
theorem integral_densityMeasure (hh : IsBddMeasurable h) (ψ : Lp ℂ 2 ν) :
    ∫ x, h x ∂densityMeasure ψ = ⟪ψ, mulCLM h ψ⟫_ℂ := by
  rw [densityMeasure, integral_withDensity_eq_integral_toReal_smul₀
    ((Lp.aestronglyMeasurable ψ).aemeasurable.eNorm.pow_const 2)
    (Eventually.of_forall fun _ => ENNReal.pow_lt_top eNorm_lt_top), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulCLM_ae hh ψ] with x hx
  rw [hx, RCLike.inner_apply, mul_assoc, Complex.mul_conj', ENNReal.toReal_pow, toReal_eNorm,
    Complex.real_smul, Complex.ofReal_pow, mul_comm]

/-- `|ψ|² ν` has total mass `‖ψ‖²`. -/
theorem densityMeasure_univ (ψ : Lp ℂ 2 ν) : densityMeasure ψ univ = ‖ψ‖ₑ ^ 2 := by
  rw [densityMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, Lp.eNorm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable ψ), ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  simp

instance (ψ : Lp ℂ 2 ν) : IsFiniteMeasure (densityMeasure ψ) :=
  ⟨by rw [densityMeasure_univ]; exact ENNReal.pow_lt_top eNorm_lt_top⟩

section

variable {g : α → ℝ} (hg : Measurable g)

/-- A bounded measurable function of a measurable function is bounded measurable. -/
private theorem isBddMeasurable_comp {f : ℝ → ℂ} (hf : IsBddMeasurable f) (hg : Measurable g) :
    IsBddMeasurable (f ∘ g) := by
  obtain ⟨C, hC⟩ := hf.bound
  exact ⟨hf.measurable.comp hg, C, fun x => hC (g x)⟩

/-- `∫ f d(g_*(|ψ|²ν)) = ⟪ψ, (f ∘ g) ψ⟫`. -/
theorem integral_map_densityMeasure {f : ℝ → ℂ} (hf : IsBddMeasurable f) (hg : Measurable g)
    (ψ : Lp ℂ 2 ν) :
    ∫ y, f y ∂(densityMeasure ψ).map g = ⟪ψ, mulCLM (f ∘ g) ψ⟫_ℂ := by
  rw [MeasureTheory.integral_map hg.aemeasurable hf.measurable.aestronglyMeasurable,
    ← integral_densityMeasure (isBddMeasurable_comp hf hg)]
  rfl

/-- The measures `g_*(|ψ|² ν)` behave like quadratic forms. -/
noncomputable def multiplicationMeasures : QuadraticMeasures ℝ (Lp ℂ 2 ν) where
  measure ψ := (densityMeasure ψ).map g
  isFiniteMeasure _ := inferInstance
  real_univ ψ := by
    rw [map_measureReal_apply hg MeasurableSet.univ, preimage_univ, measureReal_def,
      densityMeasure_univ, ENNReal.toReal_pow, toReal_eNorm]
  compat n c χ H0 s hs := by
    simp only [integral_map_densityMeasure (IsBddMeasurable.indicator hs) hg]
    exact H0 _

/-- The integral of a bounded function against these measures is multiplication by `f ∘ g`. -/
theorem op_multiplicationMeasures {f : ℝ → ℂ} (hf : IsBddMeasurable f) :
    (multiplicationMeasures (ν := ν) hg).op f = mulCLM (f ∘ g) := by
  refine clm_ext_inner_self fun ψ => ?_
  rw [(multiplicationMeasures hg).inner_op_self hf]
  exact integral_map_densityMeasure hf hg ψ

/-- **The projection-valued measure of a real function**: `E(s)` is multiplication by the indicator
function of `g⁻¹ s`. -/
noncomputable def multiplicationPVM : ProjectionValuedMeasure ℝ (Lp ℂ 2 ν) :=
  (multiplicationMeasures hg).toPVM fun s t hs ht => by
    have h1 := IsBddMeasurable.indicator (α := ℝ) hs
    have h2 := IsBddMeasurable.indicator (α := ℝ) ht
    rw [op_multiplicationMeasures hg (h1.mul h2), op_multiplicationMeasures hg h1,
      op_multiplicationMeasures hg h2,
      ← mulCLM_mul (isBddMeasurable_comp h1 hg) (isBddMeasurable_comp h2 hg)]
    rfl

/-- `μ_ψ` is the image of `|ψ|² ν` under `g`. -/
theorem measure_multiplicationPVM (ψ : Lp ℂ 2 ν) :
    (multiplicationPVM (ν := ν) hg).measure ψ = (densityMeasure ψ).map g :=
  (multiplicationMeasures hg).measure_toPVM _ ψ

/-- `∫ f dE` is multiplication by `f ∘ g`. -/
theorem integral_multiplicationPVM {f : ℝ → ℂ} (hf : IsBddMeasurable f) :
    (multiplicationPVM (ν := ν) hg).integral f = mulCLM (f ∘ g) := by
  rw [multiplicationPVM, QuadraticMeasures.integral_toPVM _ _ hf, op_multiplicationMeasures hg hf]

/-- `E(s) ψ = 1_s(g) ψ`. -/
theorem proj_multiplicationPVM_ae {s : Set ℝ} (hs : MeasurableSet s) (ψ : Lp ℂ 2 ν) :
    (multiplicationPVM hg).proj s ψ =ᵐ[ν] (g ⁻¹' s).indicator ψ := by
  have h1 := IsBddMeasurable.indicator (α := ℝ) hs
  rw [← (multiplicationPVM hg).integral_indicator hs, integral_multiplicationPVM hg h1]
  filter_upwards [mulCLM_ae (isBddMeasurable_comp h1 hg) ψ] with x hx
  rw [hx]
  by_cases h : g x ∈ s
  · rw [Function.comp_apply, indicator_of_mem h, indicator_of_mem (show x ∈ g ⁻¹' s from h),
      Pi.one_apply, one_mul]
  · rw [Function.comp_apply, indicator_of_notMem h,
      indicator_of_notMem (show x ∉ g ⁻¹' s from h), zero_mul]

/-- **Multiplication by `g`** as an operator on `L²`, with its maximal domain. -/
noncomputable def multiplicationPMap : Lp ℂ 2 ν →ₗ.[ℂ] Lp ℂ 2 ν :=
  positionIntegral (multiplicationPVM hg)

/-- **Multiplication by a real function is self-adjoint**. -/
theorem isSelfAdjoint_multiplicationPMap :
    IsSelfAdjoint (multiplicationPMap (ν := ν) hg) := isSelfAdjoint_positionIntegral _

/-- The spectral measure of multiplication by `g`. -/
theorem spectralMeasure_multiplicationPMap :
    spectralMeasure (isSelfAdjoint_multiplicationPMap (ν := ν) hg) = multiplicationPVM hg :=
  spectralMeasure_positionIntegral _

/-- **The domain**: `ψ` is in the domain exactly if `g ψ` is square integrable. -/
theorem mem_domain_multiplicationPMap_iff (ψ : Lp ℂ 2 ν) :
    ψ ∈ (multiplicationPMap hg).domain ↔ MemLp (fun x => (g x : ℂ) * ψ x) 2 ν := by
  have hgc : Measurable fun x => (g x : ℂ) := Complex.measurable_ofReal.comp hg
  have hm : AEStronglyMeasurable (fun x => (g x : ℂ) * ψ x) ν :=
    hgc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ)
  change MemLp (fun y : ℝ => (y : ℂ)) 2 ((multiplicationPVM hg).measure ψ) ↔ _
  rw [measure_multiplicationPVM,
    memLp_map_measure_iff Complex.measurable_ofReal.aestronglyMeasurable hg.aemeasurable,
    memLp_two_iff_integrable_sq_norm (Complex.measurable_ofReal.comp hg).aestronglyMeasurable,
    memLp_two_iff_integrable_sq_norm hm, densityMeasure,
    integrable_withDensity_iff_integrable_smul₀'
      ((Lp.aestronglyMeasurable ψ).aemeasurable.eNorm.pow_const 2)
      (Eventually.of_forall fun _ => ENNReal.pow_lt_top eNorm_lt_top)]
  refine integrable_congr (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply, smul_eq_mul, ENNReal.toReal_pow, toReal_eNorm, norm_mul, mul_pow,
    mul_comm]

/-- **The values**: `(A ψ)(x) = g(x) ψ(x)` almost everywhere. -/
theorem multiplicationPMap_ae (ψ : (multiplicationPMap (ν := ν) hg).domain) :
    multiplicationPMap hg ψ =ᵐ[ν] fun x => (g x : ℂ) * (ψ : Lp ℂ 2 ν) x := by
  have hlim := (multiplicationPVM hg).tendsto_integralPMap Complex.measurable_ofReal ψ
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hcut : ∀ᵐ x ∂ν, ∀ n, (multiplicationPVM hg).integral
      (ProjectionValuedMeasure.cut (fun y : ℝ => (y : ℂ)) n) (ψ : Lp ℂ 2 ν) x
        = ProjectionValuedMeasure.cut (fun y : ℝ => (y : ℂ)) n (g x) * (ψ : Lp ℂ 2 ν) x := by
    refine ae_all_iff.mpr fun n => ?_
    have hc := ProjectionValuedMeasure.isBddMeasurable_cut (α := ℝ) Complex.measurable_ofReal n
    rw [integral_multiplicationPVM hg hc]
    exact mulCLM_ae (isBddMeasurable_comp hc hg) _
  filter_upwards [hae, hcut] with x hx hc
  refine tendsto_nhds_unique hx (tendsto_const_nhds.congr' ?_)
  filter_upwards [hns.tendsto_atTop.eventually
    (ProjectionValuedMeasure.eventually_cut_eq (f := fun y : ℝ => (y : ℂ)) (g x))] with n hn
  rw [hc, hn]

/-- A function whose level sets are null sets has no eigenvectors in `L²`. -/
theorem eq_zero_of_multiplicationPMap_eq_smul (hnull : ∀ c : ℝ, ν (g ⁻¹' {c}) = 0)
    (ψ : (multiplicationPMap (ν := ν) hg).domain) {l : ℂ}
    (h : multiplicationPMap hg ψ = l • (ψ : Lp ℂ 2 ν)) : (ψ : Lp ℂ 2 ν) = 0 := by
  refine (Lp.eq_zero_iff_ae_eq_zero).mpr ?_
  have hlevel : ∀ᵐ x ∂ν, (g x : ℂ) ≠ l := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    refine measure_mono_null (fun x (hx : (g x : ℂ) = l) => ?_) (hnull l.re)
    simp [← hx]
  have hv := multiplicationPMap_ae hg ψ
  rw [h] at hv
  filter_upwards [hv, Lp.coeFn_smul l (ψ : Lp ℂ 2 ν), hlevel] with x h1 h2 h3
  rw [h2, Pi.smul_apply, smul_eq_mul] at h1
  by_contra hne
  exact h3 (mul_right_cancel₀ hne h1.symm)

end

/-- The image of the density `f` with respect to Lebesgue measure under `x ↦ a x`. -/
theorem map_mul_left_withDensity {a : ℝ} (ha : a ≠ 0) {f : ℝ → ℝ≥0∞} :
    (volume.withDensity f).map (a * ·)
      = volume.withDensity fun y => ENNReal.ofReal |a⁻¹| * f (a⁻¹ * y) := by
  have hm : Measurable fun x : ℝ => a * x := measurable_const.mul measurable_id
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), withDensity_apply _ hs,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have key : ∫⁻ y in s, f (a⁻¹ * y) ∂(volume.map (a * ·))
      = ∫⁻ x in (a * ·) ⁻¹' s, f x := by
    have e : MeasurableEmbedding fun x : ℝ => a * x :=
      (Homeomorph.mulLeft₀ a ha).measurableEmbedding
    rw [e.restrict_map, e.lintegral_map]
    simp only [inv_mul_cancel_left₀ ha]
  rw [Real.map_volume_mul_left ha, Measure.restrict_smul, lintegral_smul_measure] at key
  exact key.symm

end PhysicsMath.Mathematics
