module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import PhysicsMath.Mathematics.DirichletIntegral
public import PhysicsMath.StatisticalMechanics.LinearResponse.Basic

/-!
# Causality and the Kramers–Kronig relations

A response function `χ` acts only after its cause: the susceptibility involves it at `t > 0` only,
`χ̂(z) = ∫₀^∞ χ(t) e^{izt} dt`. Hence `χ̂` is analytic in the upper half-plane, and its real and
imaginary parts on a horizontal line determine each other:

`Re χ̂(x) = (1/π) P∫ Im χ̂(x') / (x' - x) dx'`, `Im χ̂(x) = -(1/π) P∫ Re χ̂(x') / (x' - x) dx'`.

The principal value is the limit `δ → 0⁺`, `R → ∞` of the integral over `δ < |x' - x| < R`, written
here as `∫_δ^R (g(x + u) - g(x - u)) / u du`. On the real axis the relations hold for every
integrable `χ`; no further regularity and no decay of `χ̂` is needed.

A finite system oscillates forever, so its response function is not integrable. The relations then
hold on every line `Im z = η > 0`, that is, for the damped function `χ(t) e^{-ηt}`
(`kramers_kronig_responseFunction`). The limit `η → 0⁺`, in which `χ̂` becomes a distribution, is
**not covered**; neither are response functions with an instantaneous part `δ(t)`.

## Physical assumptions
Causality, which is built into the definition of `responseTransform`.

## Main results
- `differentiableOn_responseTransform`: analyticity in the upper half-plane
- `tendsto_hilbert_responseTransform`: `P∫ χ̂(x + u)/u du = iπ χ̂(x)`
- `kramers_kronig_re`, `kramers_kronig_im`: the Kramers–Kronig relations
- `kramers_kronig_responseFunction`: for the response function of a finite system, `η > 0`

## References
- H. A. Kramers, Atti Congr. Int. Fis. Como **2**, 545 (1927)
- R. de L. Kronig, J. Opt. Soc. Am. **12**, 547 (1926)
- J. S. Toll, Phys. Rev. **104**, 1760 (1956)
-/

@[expose] public section

open Real MeasureTheory Set Filter intervalIntegral
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.LinearResponse

open PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.Foundations
open PhysicsMath.QuantumMechanics.MixedStates

/-- The **susceptibility** `χ̂(z) = ∫₀^∞ χ(t) e^{izt} dt` of the causal response function `χ`. -/
noncomputable def responseTransform (χ : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), χ t * Complex.exp (Complex.I * z * t)

variable {χ : ℝ → ℂ}

private theorem norm_exp_I_mul (z : ℂ) (t : ℝ) :
    ‖Complex.exp (Complex.I * z * t)‖ = Real.exp (-(z.im * t)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

private theorem norm_exp_I_mul_le_one {z : ℂ} (hz : 0 ≤ z.im) {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.exp (Complex.I * z * t)‖ ≤ 1 := by
  rw [norm_exp_I_mul, Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg hz ht

private theorem integrable_transform (hχ : IntegrableOn χ (Ioi 0)) {z : ℂ} (hz : 0 ≤ z.im) :
    IntegrableOn (fun t => χ t * Complex.exp (Complex.I * z * t)) (Ioi 0) := by
  refine Integrable.mono' hχ.norm (hχ.aestronglyMeasurable.mul
    (Continuous.aestronglyMeasurable (by fun_prop))) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_exp_I_mul_le_one hz (le_of_lt ht))

/-- **Causality implies analyticity**: `χ̂` is complex differentiable in the upper half-plane. -/
theorem differentiableOn_responseTransform (hχ : IntegrableOn χ (Ioi 0)) :
    DifferentiableOn ℂ (responseTransform χ) {z | 0 < z.im} := by
  intro z₀ hz₀
  refine DifferentiableAt.differentiableWithinAt ?_
  set r := z₀.im / 2 with hr
  have hr0 : 0 < r := half_pos hz₀
  have hball : ∀ z ∈ Metric.ball z₀ r, r ≤ z.im := by
    intro z hz
    have h1 := Complex.abs_im_le_norm (z - z₀)
    rw [Metric.mem_ball, dist_eq_norm] at hz
    rw [Complex.sub_im, abs_le] at h1
    linarith [h1.1]
  set F' := fun (z : ℂ) (t : ℝ) =>
    χ t * (Complex.exp (Complex.I * z * t) * (Complex.I * t)) with hF'
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun z t => χ t * Complex.exp (Complex.I * z * t)) (F' := F')
    (bound := fun t => ‖χ t‖ * r⁻¹) (x₀ := z₀) (s := Metric.ball z₀ r)
    (Metric.ball_mem_nhds _ hr0)
    (Eventually.of_forall fun z => hχ.aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by fun_prop)))
    (integrable_transform hχ (le_of_lt hz₀))
    (hχ.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
    (hχ.norm.mul_const _) ?_
  · exact h.2.differentiableAt
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht z hz => ?_)
    have ht0 : 0 ≤ t := le_of_lt ht
    rw [hF']
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
    rw [norm_exp_I_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h1 : Real.exp (-(z.im * t)) ≤ Real.exp (-(r * t)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      exact mul_le_mul_of_nonneg_right (hball z hz) ht0
    refine (mul_le_mul_of_nonneg_right h1 ht0).trans ?_
    have h2 := Real.add_one_le_exp (r * t)
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), ← div_eq_mul_inv, le_div_iff₀ hr0]
    linarith
  · refine Eventually.of_forall fun t z _ => ?_
    have h1 : HasDerivAt (fun z => Complex.I * z * (t : ℂ)) (Complex.I * t) z := by
      simpa using ((hasDerivAt_id z).const_mul Complex.I).mul_const (t : ℂ)
    exact h1.cexp.const_mul (χ t)

/-- `χ̂` is continuous up to the real axis. -/
theorem continuousOn_responseTransform (hχ : IntegrableOn χ (Ioi 0)) :
    ContinuousOn (responseTransform χ) {z | 0 ≤ z.im} := by
  refine continuousOn_of_dominated (bound := fun t => ‖χ t‖)
    (fun z _ => hχ.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)))
    (fun z hz => (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
    hχ.norm (Eventually.of_forall fun t => Continuous.continuousOn (by fun_prop))
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_exp_I_mul_le_one hz (le_of_lt ht))

/-- **The principal value of `∫ χ̂(x + u) / u du` is `iπ χ̂(x)`** on the real axis. -/
theorem tendsto_hilbert_responseTransform (hχ : IntegrableOn χ (Ioi 0)) (x : ℝ) :
    Tendsto (fun p : ℝ × ℝ => ∫ u in p.1..p.2,
        (responseTransform χ ((x + u : ℝ) : ℂ) - responseTransform χ ((x - u : ℝ) : ℂ)) / u)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (π * Complex.I * responseTransform χ x)) := by
  set g := fun t : ℝ => χ t * Complex.exp (Complex.I * x * t) with hg
  have hgi : IntegrableOn g (Ioi 0) := integrable_transform hχ (by simp)
  set S := fun R : ℝ => ∫ v in (0 : ℝ)..R, sinc v with hS
  obtain ⟨C, hC⟩ := exists_abs_integral_sinc_le
  have hSc : Continuous S :=
    continuous_primitive (fun _ _ => continuous_sinc.intervalIntegrable _ _) 0
  -- the truncated integral after exchanging the order of integration
  have hmain : ∀ δ R : ℝ, 0 < δ → δ ≤ R →
      ∫ u in δ..R, (responseTransform χ ((x + u : ℝ) : ℂ)
          - responseTransform χ ((x - u : ℝ) : ℂ)) / u
        = ∫ t in Ioi (0 : ℝ), 2 * Complex.I * g t * ((S (R * t) - S (δ * t) : ℝ) : ℂ) := by
    intro δ R hδ hδR
    set F : ℝ → ℝ → ℂ := fun u t => 2 * Complex.I * g t * ((t * sinc (u * t) : ℝ) : ℂ) with hF
    have h1 : ∀ u ∈ Ioc δ R, (responseTransform χ ((x + u : ℝ) : ℂ)
          - responseTransform χ ((x - u : ℝ) : ℂ)) / u = ∫ t in Ioi (0 : ℝ), F u t := by
      intro u hu
      have hu0 : u ≠ 0 := (hδ.trans hu.1).ne'
      rw [responseTransform, responseTransform,
        ← MeasureTheory.integral_sub (integrable_transform hχ (by simp))
          (integrable_transform hχ (by simp)), ← MeasureTheory.integral_div]
      congr 1
      funext t
      have h2 : ((t * sinc (u * t) : ℝ) : ℂ) = Complex.sin (u * t) / u := by
        rcases eq_or_ne t 0 with rfl | ht
        · simp
        rw [sinc_of_ne_zero (mul_ne_zero hu0 ht)]
        push_cast
        field_simp
      have h3 : Complex.exp (Complex.I * ((x + u : ℝ) : ℂ) * t)
            - Complex.exp (Complex.I * ((x - u : ℝ) : ℂ) * t)
          = 2 * Complex.I * Complex.sin (u * t) * Complex.exp (Complex.I * x * t) := by
        have h4 : Complex.I * ((x + u : ℝ) : ℂ) * t = Complex.I * x * t + (u * t) * Complex.I := by
          push_cast
          ring
        have h5 : Complex.I * ((x - u : ℝ) : ℂ) * t
            = Complex.I * x * t + (-(u * t)) * Complex.I := by
          push_cast
          ring
        rw [h4, h5, Complex.exp_add, Complex.exp_add, Complex.exp_mul_I, Complex.exp_mul_I,
          Complex.cos_neg, Complex.sin_neg]
        ring
      change _ = 2 * Complex.I * g t * ((t * sinc (u * t) : ℝ) : ℂ)
      rw [h2, ← mul_sub, h3, hg]
      ring
    have hint : Integrable (Function.uncurry F)
        ((volume.restrict (Ioc δ R)).prod (volume.restrict (Ioi 0))) := by
      have hbound : Integrable (fun p : ℝ × ℝ => 2 / δ * ‖g p.2‖)
          ((volume.restrict (Ioc δ R)).prod (volume.restrict (Ioi 0))) :=
        (integrable_const (2 / δ)).mul_prod hgi.norm
      refine Integrable.mono' hbound ?_ ?_
      · have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.2)
            ((volume.restrict (Ioc δ R)).prod (volume.restrict (Ioi 0))) :=
          hgi.aestronglyMeasurable.comp_snd
        exact (h2.const_mul (2 * Complex.I)).mul
          (Continuous.aestronglyMeasurable (by fun_prop))
      rw [Measure.prod_restrict]
      refine (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioi)).2
        (Eventually.of_forall fun p hp => ?_)
      have hu0 : 0 < p.1 := hδ.trans hp.1.1
      have h2 : |p.2 * sinc (p.1 * p.2)| ≤ δ⁻¹ := by
        have ht0 : p.2 ≠ 0 := ne_of_gt hp.2
        rw [sinc_of_ne_zero (mul_ne_zero hu0.ne' ht0)]
        have h3 : p.2 * (Real.sin (p.1 * p.2) / (p.1 * p.2))
            = Real.sin (p.1 * p.2) / p.1 := by field_simp
        rw [h3, abs_div, abs_of_pos hu0, div_eq_mul_inv]
        refine (mul_le_of_le_one_left (inv_nonneg.2 hu0.le) (abs_sin_le_one _)).trans ?_
        exact inv_anti₀ hδ hp.1.1.le
      change ‖2 * Complex.I * g p.2 * ((p.2 * sinc (p.1 * p.2) : ℝ) : ℂ)‖ ≤ _
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
      ring
    rw [integral_of_le hδR, setIntegral_congr_fun measurableSet_Ioc h1,
      integral_integral_swap hint]
    congr 1
    funext t
    change ∫ u in Ioc δ R, 2 * Complex.I * g t * ((t * sinc (u * t) : ℝ) : ℂ) = _
    rw [MeasureTheory.integral_const_mul, integral_complex_ofReal, ← integral_of_le hδR,
      intervalIntegral.integral_const_mul, mul_integral_comp_mul_right]
    congr 2
    exact (integral_interval_sub_left (continuous_sinc.intervalIntegrable _ _)
      (continuous_sinc.intervalIntegrable _ _)).symm
  -- dominated convergence
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, 0 < p.1 ∧ p.1 ≤ p.2 := by
    have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ ≤ 1 := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)] with δ h h'
      exact ⟨h, h'⟩
    filter_upwards [h1.prod_mk (eventually_ge_atTop (1 : ℝ))] with p hp
    exact ⟨hp.1.1, hp.1.2.trans hp.2⟩
  have hlim : Tendsto (fun p : ℝ × ℝ => ∫ t in Ioi (0 : ℝ),
        2 * Complex.I * g t * ((S (p.2 * t) - S (p.1 * t) : ℝ) : ℂ))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (∫ t in Ioi (0 : ℝ), 2 * Complex.I * g t * ((π / 2 : ℝ) : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => 2 * ‖g t‖ * (2 * C))
      (Eventually.of_forall fun p => ?_) ?_ ((hgi.norm.const_mul 2).mul_const _) ?_
    · exact (hgi.aestronglyMeasurable.const_mul _).mul
        (Continuous.aestronglyMeasurable (by fun_prop))
    · filter_upwards [hev] with p hp
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (by positivity)
      rw [two_mul]
      exact add_le_add (hC _ (mul_nonneg (hp.1.le.trans hp.2) (le_of_lt ht)))
        (hC _ (mul_nonneg hp.1.le (le_of_lt ht)))
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      refine Tendsto.const_mul _ ((Complex.continuous_ofReal.tendsto _).comp ?_)
      have h1 : Tendsto (fun p : ℝ × ℝ => S (p.2 * t)) (𝓝[>] 0 ×ˢ atTop) (𝓝 (π / 2)) :=
        tendsto_integral_sinc.comp (Tendsto.atTop_mul_const ht tendsto_snd)
      have h2 : Tendsto (fun p : ℝ × ℝ => S (p.1 * t)) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
        have h3 : Tendsto (fun δ => S (δ * t)) (𝓝 0) (𝓝 (S (0 * t))) :=
          (hSc.comp (continuous_mul_const t)).tendsto 0
        have h4 : S (0 * t) = 0 := by rw [zero_mul, hS]; exact integral_same
        rw [h4] at h3
        exact (h3.mono_left nhdsWithin_le_nhds).comp tendsto_fst
      simpa using h1.sub h2
  have hval : ∫ t in Ioi (0 : ℝ), 2 * Complex.I * g t * ((π / 2 : ℝ) : ℂ)
      = π * Complex.I * responseTransform χ x := by
    rw [responseTransform, ← MeasureTheory.integral_const_mul]
    congr 1
    funext t
    rw [hg]
    push_cast
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [hev] with p hp
  exact (hmain p.1 p.2 hp.1 hp.2).symm

private theorem intervalIntegrable_hilbert (hχ : IntegrableOn χ (Ioi 0)) (x : ℝ) {δ R : ℝ}
    (hδ : 0 < δ) (hδR : δ ≤ R) :
    IntervalIntegrable (fun u : ℝ => (responseTransform χ ((x + u : ℝ) : ℂ)
      - responseTransform χ ((x - u : ℝ) : ℂ)) / u) volume δ R := by
  have h : Continuous fun y : ℝ => responseTransform χ y :=
    (continuousOn_responseTransform hχ).comp_continuous Complex.continuous_ofReal
      fun y => by simp
  refine ContinuousOn.intervalIntegrable (ContinuousOn.div ?_
    Complex.continuous_ofReal.continuousOn fun u hu => ?_)
  · exact ((h.comp (continuous_const.add continuous_id)).sub
      (h.comp (continuous_const.sub continuous_id))).continuousOn
  · rw [uIcc_of_le hδR] at hu
    exact Complex.ofReal_ne_zero.2 (hδ.trans_le hu.1).ne'

private theorem tendsto_hilbert_clm (hχ : IntegrableOn χ (Ioi 0)) (x : ℝ) (L : ℂ →L[ℝ] ℝ) :
    Tendsto (fun p : ℝ × ℝ => ∫ u in p.1..p.2,
        (L (responseTransform χ ((x + u : ℝ) : ℂ))
          - L (responseTransform χ ((x - u : ℝ) : ℂ))) / u)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (L (π * Complex.I * responseTransform χ x))) := by
  have h := (L.continuous.tendsto _).comp (tendsto_hilbert_responseTransform hχ x)
  refine h.congr' ?_
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, 0 < p.1 ∧ p.1 ≤ p.2 := by
    have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ ≤ 1 := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)] with δ h h'
      exact ⟨h, h'⟩
    filter_upwards [h1.prod_mk (eventually_ge_atTop (1 : ℝ))] with p hp
    exact ⟨hp.1.1, hp.1.2.trans hp.2⟩
  filter_upwards [hev] with p hp
  change L (∫ u in p.1..p.2, _) = _
  rw [← L.intervalIntegral_comp_comm (intervalIntegrable_hilbert hχ x hp.1 hp.2)]
  refine integral_congr fun u _ => ?_
  have h1 : ∀ z : ℂ, z / (u : ℂ) = u⁻¹ • z := fun z => by
    rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  change L ((_ - _) / (u : ℂ)) = _
  rw [h1, map_smul, map_sub, smul_eq_mul, inv_mul_eq_div]

/-- **Kramers–Kronig relation** for the real part:
`P∫ Im χ̂(x + u) / u du = π Re χ̂(x)`. -/
theorem kramers_kronig_re (hχ : IntegrableOn χ (Ioi 0)) (x : ℝ) :
    Tendsto (fun p : ℝ × ℝ => ∫ u in p.1..p.2,
        ((responseTransform χ ((x + u : ℝ) : ℂ)).im
          - (responseTransform χ ((x - u : ℝ) : ℂ)).im) / u)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (π * (responseTransform χ x).re)) := by
  have h := tendsto_hilbert_clm hχ x Complex.imCLM
  simp only [Complex.imCLM_apply] at h
  rwa [show (π * Complex.I * responseTransform χ x).im = π * (responseTransform χ x).re by
    simp [Complex.mul_im, Complex.mul_re]] at h

/-- **Kramers–Kronig relation** for the imaginary part:
`P∫ Re χ̂(x + u) / u du = -π Im χ̂(x)`. -/
theorem kramers_kronig_im (hχ : IntegrableOn χ (Ioi 0)) (x : ℝ) :
    Tendsto (fun p : ℝ × ℝ => ∫ u in p.1..p.2,
        ((responseTransform χ ((x + u : ℝ) : ℂ)).re
          - (responseTransform χ ((x - u : ℝ) : ℂ)).re) / u)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (-(π * (responseTransform χ x).im))) := by
  have h := tendsto_hilbert_clm hχ x Complex.reCLM
  simp only [Complex.reCLM_apply] at h
  rwa [show (π * Complex.I * responseTransform χ x).re = -(π * (responseTransform χ x).im) by
    simp [Complex.mul_im, Complex.mul_re]] at h

/-! ### Damping: a line in the upper half-plane -/

/-- The transform on the line `Im z = η` is the transform of the damped function. -/
theorem responseTransform_damped (χ : ℝ → ℂ) (η : ℝ) (z : ℂ) :
    responseTransform (fun t => χ t * Real.exp (-(η * t))) z
      = responseTransform χ (z + η * Complex.I) := by
  refine congrArg (fun f : ℝ → ℂ => ∫ t in Ioi (0 : ℝ), f t) (funext fun t => ?_)
  rw [mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  push_cast
  linear_combination -(η : ℂ) * (t : ℂ) * Complex.I_sq

/-- A bounded measurable function becomes integrable when damped. -/
theorem integrableOn_damped {χ : ℝ → ℂ} {M η : ℝ} (hη : 0 < η)
    (hm : AEStronglyMeasurable χ (volume.restrict (Ioi 0))) (hM : ∀ t, ‖χ t‖ ≤ M) :
    IntegrableOn (fun t => χ t * Real.exp (-(η * t))) (Ioi 0) := by
  have h : IntegrableOn (fun t => M * Real.exp (-η * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hη) 0).const_mul M
  refine Integrable.mono' h (hm.mul (Continuous.aestronglyMeasurable (by fun_prop)))
    (Eventually.of_forall fun t => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul]
  exact mul_le_mul_of_nonneg_right (hM t) (Real.exp_pos _).le

/-! ### The response function of a finite system -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]

/-- The response function of a finite system is bounded: `|χ_BA(t)| ≤ 2 ‖A‖ ‖B‖ / |ħ|`. -/
theorem abs_responseFunction_le (ħ : ℝ) (H₀ : Observable H) (ρ : DensityOperator H)
    (B A : H →L[ℂ] H) (t : ℝ) :
    |responseFunction ħ H₀ ρ B A t| ≤ 2 * ‖A‖ * ‖B‖ / |ħ| := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_div,
    inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ((norm_tr_densityOperator_mul_le _ _).trans ?_) (abs_nonneg _)
  rw [Ring.lie_def]
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_mul_le (freeEvolution ħ H₀ t B) A
  have h2 := norm_mul_le A (freeEvolution ħ H₀ t B)
  rw [norm_freeEvolution] at h1 h2
  nlinarith

/-- **Kramers–Kronig relations for the response function of a finite system**, on the line
`Im z = η > 0`. -/
theorem kramers_kronig_responseFunction (ħ : ℝ) (H₀ : Observable H) (ρ : DensityOperator H)
    (B A : H →L[ℂ] H) {η : ℝ} (hη : 0 < η) (x : ℝ) :
    let F := fun y : ℝ =>
      responseTransform (fun t => (responseFunction ħ H₀ ρ B A t : ℂ)) (y + η * Complex.I)
    Tendsto (fun p : ℝ × ℝ => ∫ u in p.1..p.2, ((F (x + u)).im - (F (x - u)).im) / u)
        (𝓝[>] 0 ×ˢ atTop) (𝓝 (π * (F x).re)) ∧
      Tendsto (fun p : ℝ × ℝ => ∫ u in p.1..p.2, ((F (x + u)).re - (F (x - u)).re) / u)
        (𝓝[>] 0 ×ˢ atTop) (𝓝 (-(π * (F x).im))) := by
  intro F
  have hi : IntegrableOn
      (fun t => (responseFunction ħ H₀ ρ B A t : ℂ) * Real.exp (-(η * t))) (Ioi 0) := by
    refine integrableOn_damped (M := 2 * ‖A‖ * ‖B‖ / |ħ|) hη
      (Continuous.aestronglyMeasurable ?_) fun t => ?_
    · exact Complex.continuous_ofReal.comp (continuous_responseFunction ħ H₀ ρ B A)
    · rw [Complex.norm_real]
      exact abs_responseFunction_le ħ H₀ ρ B A t
  have h1 := kramers_kronig_re hi x
  have h2 := kramers_kronig_im hi x
  simp only [responseTransform_damped] at h1 h2
  exact ⟨h1, h2⟩

end PhysicsMath.StatisticalMechanics.LinearResponse
