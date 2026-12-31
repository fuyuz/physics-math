module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Cross sections in the plane of the impact parameter

At high energy many partial waves take part, and the impact parameter `b = (l + ½)/k` becomes
continuous. With `S(b)` on the plane, `|S| ≤ 1`, `σ_tot = 2 ∫ (1 - Re S)`,
`σ_el = ∫ |1 - S|²` and `σ_inel = ∫ (1 - |S|²)`, which add up. A black disc has
`σ_el = σ_inel = πR²`. For an opaque target of range `1/μ`, `S(b) = exp(-A e^{-μ|b|})`,
`σ_tot/log² A → 2π/μ²` and `σ_el/σ_tot → 1/2` for `A → ∞`. So if `A` grows like a power of the
energy, `A = s^δ`, the cross section grows like `log² s` (Heisenberg; Cheng and Wu): the power of
the logarithm in Froissart's bound is reached by this model.

## Physical assumptions
**The eikonal picture**: the cross sections of a target given by `S(b)` in the plane of the impact
parameter are the integrals above; an input that describes high energy scattering and is not
derived from the partial waves here. The profile `exp(-A e^{-μ|b|})` and the growth of `A` are a
model. Units `ħ = c = 1`.

## Main definitions
- `IsImpactProfile S`
- `impactTotal S`, `impactElastic S`, `impactInelastic S`
- `discProfile R`, `opaqueProfile A μ`

## Main results
- `IsImpactProfile.impactTotal_eq_add`
- `crossSections_discProfile`
- `tendsto_impactTotal_opaque`: **`σ_tot/log² A → 2π/μ²`**
- `tendsto_elastic_div_total_opaque`: `σ_el/σ_tot → 1/2`
- `tendsto_impactTotal_power`: `σ_tot/log² s → 2πδ²/μ²`

## Not covered
The passage from the partial waves to the plane of the impact parameter, and a derivation of the
profile from a theory.

## References
- W. Heisenberg, *Mesonenerzeugung als Stoßwellenproblem*, Z. Phys. **133**, 65 (1952),
  doi 10.1007/BF01948683
- H. Cheng, T. T. Wu, *Limit of Cross Sections at Infinite Energy*, Phys. Rev. Lett. **24**, 1456
  (1970), doi 10.1103/PhysRevLett.24.1456
-/

@[expose] public section

open MeasureTheory Set Filter Metric Complex
open scoped Real Topology

namespace PhysicsMath.ParticlePhysics.ScatteringBounds

/-- The plane of the impact parameter. -/
abbrev ImpactPlane := EuclideanSpace ℝ (Fin 2)

/-- **A profile in the plane of the impact parameter** that conserves probability and has a finite
total cross section. -/
structure IsImpactProfile (S : ImpactPlane → ℂ) : Prop where
  /-- The profile is measurable. -/
  measurable : Measurable S
  /-- `|S(b)| ≤ 1`. -/
  norm_le : ∀ b, ‖S b‖ ≤ 1
  /-- The total cross section is finite. -/
  integrable : Integrable fun b => 1 - (S b).re

/-- **The total cross section** `2 ∫ (1 - Re S)`. -/
noncomputable def impactTotal (S : ImpactPlane → ℂ) : ℝ := 2 * ∫ b, (1 - (S b).re)

/-- **The elastic cross section** `∫ |1 - S|²`. -/
noncomputable def impactElastic (S : ImpactPlane → ℂ) : ℝ := ∫ b, ‖1 - S b‖ ^ 2

/-- **The inelastic cross section** `∫ (1 - |S|²)`. -/
noncomputable def impactInelastic (S : ImpactPlane → ℂ) : ℝ := ∫ b, (1 - ‖S b‖ ^ 2)

namespace IsImpactProfile

variable {S : ImpactPlane → ℂ} (h : IsImpactProfile S)

include h

private theorem pointwise (b : ImpactPlane) :
    ‖1 - S b‖ ^ 2 + (1 - ‖S b‖ ^ 2) = 2 * (1 - (S b).re) ∧ 0 ≤ 1 - ‖S b‖ ^ 2 := by
  refine ⟨?_, sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) (h.norm_le b))⟩
  rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
  simp only [sub_re, one_re, sub_im, one_im, zero_sub]
  ring

theorem integrable_elastic : Integrable fun b => ‖1 - S b‖ ^ 2 := by
  refine (h.integrable.const_mul 2).mono'
    (((measurable_const.sub h.measurable).norm.pow_const 2).aestronglyMeasurable)
    (.of_forall fun b => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have := h.pointwise b
  linarith [this.1, this.2]

theorem integrable_inelastic : Integrable fun b => 1 - ‖S b‖ ^ 2 := by
  refine (h.integrable.const_mul 2).mono'
    ((measurable_const.sub (h.measurable.norm.pow_const 2)).aestronglyMeasurable)
    (.of_forall fun b => ?_)
  rw [Real.norm_of_nonneg (h.pointwise b).2]
  linarith [(h.pointwise b).1, sq_nonneg ‖1 - S b‖]

/-- **The cross sections add up**: `σ_tot = σ_el + σ_inel`. -/
theorem impactTotal_eq_add : impactTotal S = impactElastic S + impactInelastic S := by
  rw [impactTotal, impactElastic, impactInelastic,
    ← integral_add h.integrable_elastic h.integrable_inelastic, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun b => (h.pointwise b).1.symm)

theorem impactInelastic_nonneg : 0 ≤ impactInelastic S :=
  integral_nonneg fun b => (h.pointwise b).2

end IsImpactProfile

/-! ### The black disc -/

/-- The black disc of radius `R`: `S = 0` inside, `S = 1` outside. -/
noncomputable def discProfile (R : ℝ) (b : ImpactPlane) : ℂ := if ‖b‖ < R then 0 else 1

/-- **The black disc**: `σ_tot = 2πR²`, half of it elastic. -/
theorem crossSections_discProfile {R : ℝ} (hR : 0 ≤ R) :
    IsImpactProfile (discProfile R) ∧ impactTotal (discProfile R) = 2 * π * R ^ 2 ∧
      impactElastic (discProfile R) = π * R ^ 2 ∧
      impactInelastic (discProfile R) = π * R ^ 2 := by
  have hvol : volume.real (ball (0 : ImpactPlane) R) = π * R ^ 2 := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hR, ENNReal.toReal_ofReal Real.pi_pos.le,
      mul_comm]
  have hi : ∀ f : ImpactPlane → ℝ, (∀ b, f b = (ball 0 R).indicator (fun _ => 1) b) →
      Integrable f ∧ ∫ b, f b = π * R ^ 2 := by
    intro f hf
    rw [funext hf]
    refine ⟨(integrable_indicator_iff measurableSet_ball).2
      (integrableOn_const measure_ball_lt_top.ne), ?_⟩
    rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_one, hvol]
  have h1 := hi (fun b => 1 - (discProfile R b).re) fun b => by
    by_cases h : ‖b‖ < R <;> simp [discProfile, h]
  have h2 := hi (fun b => ‖1 - discProfile R b‖ ^ 2) fun b => by
    by_cases h : ‖b‖ < R <;> simp [discProfile, h]
  have h3 := hi (fun b => 1 - ‖discProfile R b‖ ^ 2) fun b => by
    by_cases h : ‖b‖ < R <;> simp [discProfile, h]
  refine ⟨⟨Measurable.ite (measurableSet_lt measurable_norm measurable_const) measurable_const
    measurable_const, fun b => ?_,
    h1.1⟩, ?_, h2.2, h3.2⟩
  · unfold discProfile
    split_ifs <;> simp
  · rw [impactTotal, h1.2]
    ring

/-! ### An opaque target of finite range -/

/-- The profile `S(b) = exp(-A e^{-μ|b|})`. -/
noncomputable def opaqueProfile (A μ : ℝ) (b : ImpactPlane) : ℂ :=
  (Real.exp (-(A * Real.exp (-(μ * ‖b‖)))) : ℝ)

/-- `1 - exp(-e^u)`: from `0` for `u → -∞` to `1` for `u → ∞`. -/
private noncomputable def step (u : ℝ) : ℝ := 1 - Real.exp (-Real.exp u)

private theorem step_nonneg (u : ℝ) : 0 ≤ step u :=
  sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.exp_pos u).le))

private theorem step_le_one (u : ℝ) : step u ≤ 1 := sub_le_self _ (Real.exp_pos _).le

private theorem step_le_exp (u : ℝ) : step u ≤ Real.exp u := by
  have := Real.one_sub_le_exp_neg (Real.exp u)
  unfold step
  linarith

private theorem continuous_step : Continuous step := by
  unfold step
  fun_prop

/-- `∫₀^∞ ρ g(L(1 - ρ))ⁿ dρ → ∫₀^1 ρ dρ = 1/2` for `n ≥ 1`. -/
private theorem tendsto_integral_step {n : ℕ} (hn : n ≠ 0) :
    Tendsto (fun L : ℝ => ∫ ρ in Ioi (0 : ℝ), ρ * step (L * (1 - ρ)) ^ n) atTop (𝓝 (1 / 2)) := by
  have hval : ∫ ρ in Ioi (0 : ℝ), (Iio (1 : ℝ)).indicator id ρ = 1 / 2 := by
    rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    simp
  rw [← hval]
  have hbi : IntegrableOn (fun ρ : ℝ => ρ * min 1 (Real.exp (1 - ρ))) (Ioi 0) := by
    have h : IntegrableOn (fun ρ : ℝ => Real.exp 1 * (ρ * Real.exp (-ρ))) (Ioi 0) := by
      have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (by norm_num) one_pos
        one_pos
      simp only [Real.rpow_one, neg_mul, one_mul] at h
      exact h.const_mul _
    refine h.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ (hρ : 0 < ρ)
    rw [Real.norm_of_nonneg (mul_nonneg hρ.le (le_min zero_le_one (Real.exp_pos _).le))]
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hρ.le).trans_eq ?_
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ρ => ρ * min 1 (Real.exp (1 - ρ))) (.of_forall fun L => ?_) ?_ hbi ?_
  · exact (continuous_id.mul ((continuous_step.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).pow n)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 1] with L hL
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ (hρ : 0 < ρ)
    have h0 := step_nonneg (L * (1 - ρ))
    rw [Real.norm_of_nonneg (mul_nonneg hρ.le (pow_nonneg h0 n))]
    refine mul_le_mul_of_nonneg_left ((pow_le_of_le_one h0 (step_le_one _) hn).trans
      (le_min (step_le_one _) ?_)) hρ.le
    rcases le_or_gt ρ 1 with h | h
    · exact (step_le_one _).trans (Real.one_le_exp (sub_nonneg.2 h))
    · refine (step_le_exp _).trans (Real.exp_le_exp.2 ?_)
      nlinarith [mul_nonneg (sub_nonneg.2 hL) (sub_nonneg.2 h.le)]
  · have hne : ∀ᵐ ρ : ℝ ∂volume.restrict (Ioi 0), ρ ≠ 1 :=
      ae_restrict_of_ae (Measure.ae_ne volume 1)
    filter_upwards [hne] with ρ hρ
    rcases lt_or_gt_of_ne hρ with h | h
    · rw [indicator_of_mem (mem_Iio.2 h), id]
      have h1 : Tendsto (fun L : ℝ => step (L * (1 - ρ))) atTop (𝓝 1) := by
        have h2 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (sub_pos.2 h))))
        simpa [step, Function.comp_def] using h2.const_sub 1
      simpa using (h1.pow n).const_mul ρ
    · rw [indicator_of_notMem (notMem_Iio.2 h.le)]
      have h1 : Tendsto (fun L : ℝ => step (L * (1 - ρ))) atTop (𝓝 0) := by
        have h2 := Real.tendsto_exp_atBot.comp
          (tendsto_id.atTop_mul_const_of_neg (sub_neg.2 h))
        exact squeeze_zero (fun _ => step_nonneg _) (fun _ => step_le_exp _) h2
      simpa [zero_pow hn] using (h1.pow n).const_mul ρ

/-- The integral over the plane of a function of `|b|`. -/
private theorem integral_plane (f : ℝ → ℝ) :
    ∫ b : ImpactPlane, f ‖b‖ = 2 * π * ∫ r in Ioi (0 : ℝ), r * f r := by
  have hvol : volume.real (ball (0 : ImpactPlane) 1) = π := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
      ENNReal.toReal_ofReal Real.pi_pos.le, one_pow, one_mul]
  rw [integral_fun_norm_addHaar volume f, finrank_euclideanSpace_fin, hvol]
  simp only [Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  ring

private theorem one_sub_opaque {A μ : ℝ} (hA : 0 < A) (r : ℝ) :
    1 - Real.exp (-(A * Real.exp (-(μ * r)))) = step (Real.log A - μ * r) := by
  rw [step, sub_eq_add_neg (Real.log A), Real.exp_add, Real.exp_log hA]

/-- The integral of the `n`-th power of `1 - S` in terms of the scaled radius. -/
private theorem integral_opaque {A μ : ℝ} (hA : 1 < A) (hμ : 0 < μ) (n : ℕ) :
    ∫ b : ImpactPlane, (1 - (opaqueProfile A μ b).re) ^ n
      = 2 * π * (Real.log A / μ) ^ 2
        * ∫ ρ in Ioi (0 : ℝ), ρ * step (Real.log A * (1 - ρ)) ^ n := by
  have hA0 : 0 < A := zero_lt_one.trans hA
  have hL : 0 < Real.log A := Real.log_pos hA
  have hc : 0 < Real.log A / μ := div_pos hL hμ
  have e : ∀ b : ImpactPlane, (1 - (opaqueProfile A μ b).re) ^ n
      = step (Real.log A - μ * ‖b‖) ^ n := fun b => by
    rw [opaqueProfile, ofReal_re, one_sub_opaque hA0]
  rw [integral_congr_ae (.of_forall e),
    integral_plane fun r => step (Real.log A - μ * r) ^ n]
  have h := integral_comp_mul_left_Ioi (fun r => r * step (Real.log A - μ * r) ^ n) 0 hc
  rw [mul_zero, smul_eq_mul] at h
  have e2 : ∀ ρ : ℝ, Real.log A / μ * ρ * step (Real.log A - μ * (Real.log A / μ * ρ)) ^ n
      = Real.log A / μ * (ρ * step (Real.log A * (1 - ρ)) ^ n) := fun ρ => by
    have : Real.log A - μ * (Real.log A / μ * ρ) = Real.log A * (1 - ρ) := by
      field_simp
    rw [this, mul_assoc]
  simp only [e2] at h
  rw [integral_const_mul] at h
  have h' : ∫ r in Ioi (0 : ℝ), r * step (Real.log A - μ * r) ^ n
      = (Real.log A / μ) ^ 2 * ∫ ρ in Ioi (0 : ℝ), ρ * step (Real.log A * (1 - ρ)) ^ n := by
    have hc' := hc.ne'
    rw [eq_inv_mul_iff_mul_eq₀ hc'] at h
    rw [← h]
    ring
  rw [h']
  ring

theorem isImpactProfile_opaque {A μ : ℝ} (hA : 0 ≤ A) (hμ : 0 < μ) :
    IsImpactProfile (opaqueProfile A μ) := by
  have hm : Measurable (opaqueProfile A μ) := by
    unfold opaqueProfile
    fun_prop
  have hle : ∀ b : ImpactPlane, Real.exp (-(A * Real.exp (-(μ * ‖b‖)))) ≤ 1 := fun b =>
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hA (Real.exp_pos _).le))
  refine ⟨hm, fun b => ?_, ?_⟩
  · rw [opaqueProfile, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hle b
  have hexp : Integrable fun b : ImpactPlane => Real.exp (-(μ * ‖b‖)) := by
    rw [integrable_fun_norm_addHaar volume (f := fun r => Real.exp (-(μ * r))),
      finrank_euclideanSpace_fin]
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (by norm_num) one_pos hμ
    simp only [Real.rpow_one, neg_mul] at h
    simpa using h
  refine (hexp.const_mul A).mono'
    ((measurable_const.sub (Complex.measurable_re.comp hm)).aestronglyMeasurable)
    (.of_forall fun b => ?_)
  rw [opaqueProfile, ofReal_re, Real.norm_of_nonneg (sub_nonneg.2 (hle b))]
  have := Real.one_sub_le_exp_neg (A * Real.exp (-(μ * ‖b‖)))
  linarith

private theorem impactTotal_opaque {A μ : ℝ} (hA : 1 < A) (hμ : 0 < μ) :
    impactTotal (opaqueProfile A μ) = 4 * π * (Real.log A / μ) ^ 2
      * ∫ ρ in Ioi (0 : ℝ), ρ * step (Real.log A * (1 - ρ)) ^ 1 := by
  have h := integral_opaque hA hμ 1
  simp only [pow_one] at h ⊢
  rw [impactTotal, h]
  ring

private theorem impactElastic_opaque {A μ : ℝ} (hA : 1 < A) (hμ : 0 < μ) :
    impactElastic (opaqueProfile A μ) = 2 * π * (Real.log A / μ) ^ 2
      * ∫ ρ in Ioi (0 : ℝ), ρ * step (Real.log A * (1 - ρ)) ^ 2 := by
  rw [impactElastic, ← integral_opaque hA hμ 2]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [opaqueProfile, ofReal_re]
  rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, sq_abs]

/-- **The total cross section of the opaque target**: `σ_tot/log² A → 2π/μ²`. -/
theorem tendsto_impactTotal_opaque {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun A => impactTotal (opaqueProfile A μ) / Real.log A ^ 2) atTop
      (𝓝 (2 * π / μ ^ 2)) := by
  have h := ((tendsto_integral_step one_ne_zero).comp Real.tendsto_log_atTop).const_mul
    (4 * π / μ ^ 2)
  have e : 4 * π / μ ^ 2 * (1 / 2) = 2 * π / μ ^ 2 := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with A hA
  have := (Real.log_pos hA).ne'
  have := hμ.ne'
  rw [Function.comp_apply, impactTotal_opaque hA hμ]
  field_simp

/-- **Half of it is elastic**: `σ_el/σ_tot → 1/2`. -/
theorem tendsto_elastic_div_total_opaque {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun A => impactElastic (opaqueProfile A μ) / impactTotal (opaqueProfile A μ)) atTop
      (𝓝 (1 / 2)) := by
  have h := ((tendsto_integral_step two_ne_zero).div (tendsto_integral_step one_ne_zero)
    (by norm_num)).comp Real.tendsto_log_atTop |>.const_mul (1 / 2 : ℝ)
  rw [div_self (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with A hA
  have := (Real.log_pos hA).ne'
  have := hμ.ne'
  have := Real.pi_ne_zero
  rw [Function.comp_apply, Pi.div_apply, impactTotal_opaque hA hμ, impactElastic_opaque hA hμ]
  field_simp
  ring

/-- **The growth like `log² s`**: if the opacity grows like `A = s^δ`,
`σ_tot/log² s → 2πδ²/μ²`. -/
theorem tendsto_impactTotal_power {μ δ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ) :
    Tendsto (fun s => impactTotal (opaqueProfile (s ^ δ) μ) / Real.log s ^ 2) atTop
      (𝓝 (2 * π * δ ^ 2 / μ ^ 2)) := by
  have h := ((tendsto_impactTotal_opaque hμ).comp (tendsto_rpow_atTop hδ)).const_mul (δ ^ 2)
  have e : δ ^ 2 * (2 * π / μ ^ 2) = 2 * π * δ ^ 2 / μ ^ 2 := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with s hs
  have hs0 : 0 < s := zero_lt_one.trans hs
  have := (Real.log_pos hs).ne'
  have := hδ.ne'
  rw [Function.comp_apply, Real.log_rpow hs0]
  field_simp

end PhysicsMath.ParticlePhysics.ScatteringBounds
