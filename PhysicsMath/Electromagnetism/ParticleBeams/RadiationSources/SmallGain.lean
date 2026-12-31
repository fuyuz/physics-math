module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.Prod
public import PhysicsMath.Electromagnetism.ParticleBeams.RadiationSources.Pendulum

/-!
# The small gain of a free electron laser (Madey)

In the combined field of undulator and wave the phase `ψ` of an electron obeys the pendulum
`ψ' = ν`, `ν' = a cos ψ`, over the transit time `1`. Averaged over the initial phases, to lowest
order in the amplitude `a` of the wave,
`⟨(Δν)²⟩/a² → S(ν₀)/2` with the line shape `S = sinc²(ν₀/2)`, the spectrum of the spontaneous
radiation, and `⟨Δν⟩/a² → S'(ν₀)/4`: the mean change of the energy is half the derivative of the
mean square (**Madey's theorem**). There is no gain at resonance, gain above it (`ν₀ > 0`) and
absorption below.

## Physical assumptions
- Input that describes the system: the pendulum equation in scaled variables (one dimensional,
  constant amplitude of the wave, electrons uniformly distributed in phase). Its derivation from
  the Lorentz force is not done here.

## Main definitions
- `phaseAverage`, `lineShape` (the pendulum is in `Pendulum.lean`)

## Main results
- `abs_average_sq_sub_le`, `abs_average_sub_le`: the expansions with their errors
- `hasDerivAt_lineShape`, `tendsto_gain`
- `deriv_lineShape_neg`, `deriv_lineShape_zero`, `deriv_lineShape_odd`

## References
- J. M. J. Madey, *Stimulated emission of bremsstrahlung in a periodic magnetic field*,
  J. Appl. Phys. **42**, 1906 (1971), doi 10.1063/1.1660466
- J. M. J. Madey, *Relationship between mean radiated energy, mean squared radiated energy and
  spontaneous power spectrum in a power series expansion of the equations of motion in a
  free-electron laser*, Nuovo Cimento B **50**, 64 (1979), doi 10.1007/BF02737622
-/

@[expose] public section

open Real Filter MeasureTheory Set intervalIntegral
open scoped Topology NNReal

namespace PhysicsMath.Electromagnetism.ParticleBeams

/-- The mean over the initial phases. -/
noncomputable def phaseAverage (f : ℝ → ℝ) : ℝ := (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, f θ

/-- The **line shape** `sinc²(ν/2)`. -/
noncomputable def lineShape (ν : ℝ) : ℝ := sinc (ν / 2) ^ 2

variable {a ν₀ : ℝ} {P N : ℝ → ℝ → ℝ}

/-! ### The averages over the phases -/

private theorem integral_trig (c s : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, (cos θ * c - sin θ * s) = 0 := by
  rw [intervalIntegral.integral_sub ((continuous_cos.mul_const c).intervalIntegrable _ _)
    ((continuous_sin.mul_const s).intervalIntegrable _ _), intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, integral_cos, integral_sin, sin_two_pi, cos_two_pi]
  simp

private theorem integral_trig_mul (c s c' s' : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, (cos θ * c - sin θ * s) * (cos θ * c' - sin θ * s')
      = π * (c * c' + s * s') := by
  have e : ∀ θ, (cos θ * c - sin θ * s) * (cos θ * c' - sin θ * s')
      = cos θ ^ 2 * (c * c') + sin θ ^ 2 * (s * s') - sin θ * cos θ * (c * s' + s * c') :=
    fun θ => by ring
  have i1 : IntervalIntegrable (fun θ => cos θ ^ 2 * (c * c')) volume 0 (2 * π) :=
    ((continuous_cos.pow 2).mul_const _).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => sin θ ^ 2 * (s * s')) volume 0 (2 * π) :=
    ((continuous_sin.pow 2).mul_const _).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun θ => sin θ * cos θ * (c * s' + s * c')) volume 0 (2 * π) :=
    ((continuous_sin.mul continuous_cos).mul_const _).intervalIntegrable _ _
  simp only [e]
  rw [intervalIntegral.integral_sub (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, integral_cos_sq, integral_sin_sq, integral_sin_mul_cos₁,
    sin_two_pi, cos_two_pi]
  simp
  ring

private theorem freeFirst_eq (ν₀ θ : ℝ) :
    freeFirst ν₀ θ = cos θ * (∫ t in (0 : ℝ)..1, cos (ν₀ * t))
      - sin θ * ∫ t in (0 : ℝ)..1, sin (ν₀ * t) := by
  rw [freeFirst, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub]
  · simp only [cos_add]
  · exact (by fun_prop : Continuous fun t => cos θ * cos (ν₀ * t)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun t => sin θ * sin (ν₀ * t)).intervalIntegrable _ _

private theorem sq_add_sq_integrals (ν₀ : ℝ) :
    (∫ t in (0 : ℝ)..1, cos (ν₀ * t)) ^ 2 + (∫ t in (0 : ℝ)..1, sin (ν₀ * t)) ^ 2
      = lineShape ν₀ := by
  rcases eq_or_ne ν₀ 0 with rfl | h
  · simp [lineShape]
  rw [integral_comp_mul_left (fun x => cos x) h, integral_comp_mul_left (fun x => sin x) h,
    integral_cos, integral_sin, mul_zero, mul_one, sin_zero, cos_zero, sub_zero, lineShape,
    sinc_of_ne_zero (div_ne_zero h two_ne_zero)]
  have h1 : cos ν₀ = 1 - 2 * sin (ν₀ / 2) ^ 2 := by
    have := cos_two_mul' (ν₀ / 2)
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at this
    linear_combination this + sin_sq_add_cos_sq (ν₀ / 2)
  simp only [smul_eq_mul]
  field_simp
  linear_combination sin_sq_add_cos_sq ν₀ - 2 * h1

private theorem average_freeFirst_sq (ν₀ : ℝ) :
    phaseAverage (fun θ => freeFirst ν₀ θ ^ 2) = lineShape ν₀ / 2 := by
  simp only [phaseAverage, freeFirst_eq, sq (_ - _)]
  rw [integral_trig_mul, ← sq_add_sq_integrals]
  have := pi_pos.ne'
  field_simp

private theorem abs_phaseAverage_sub_le {f g : ℝ → ℝ} {C : ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ θ, |f θ - g θ| ≤ C) : |phaseAverage f - phaseAverage g| ≤ C := by
  have h2 : (0 : ℝ) < 2 * π := two_pi_pos
  rw [phaseAverage, phaseAverage, ← mul_sub, ← intervalIntegral.integral_sub
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _), abs_mul,
    abs_of_pos (inv_pos.2 h2), inv_mul_le_iff₀ h2]
  have := norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π) (C := C)
    (f := fun θ => f θ - g θ) fun θ _ => h θ
  rwa [sub_zero, abs_of_pos h2, mul_comm C] at this

private theorem continuous_freeFirst (ν₀ : ℝ) : Continuous (freeFirst ν₀) := by
  rw [funext (freeFirst_eq ν₀)]
  fun_prop

/-- **The mean square of the change** is `a² S(ν₀)/2`, up to `2|a|³`. -/
theorem abs_average_sq_sub_le (ha : a ≠ 0) (h : ∀ θ, IsPendulumMotion a (P θ) (N θ))
    (hP : ∀ θ, P θ 0 = θ) (hN : ∀ θ, N θ 0 = ν₀) :
    |phaseAverage (fun θ => (N θ 1 - ν₀) ^ 2) / a ^ 2 - lineShape ν₀ / 2| ≤ 2 * |a| := by
  have e : phaseAverage (fun θ => (N θ 1 - ν₀) ^ 2) / a ^ 2
      = phaseAverage (fun θ => ((N θ 1 - ν₀) / a) ^ 2) := by
    simp only [phaseAverage, div_pow, intervalIntegral.integral_div, mul_div_assoc]
  rw [e, ← average_freeFirst_sq]
  have hc := IsPendulumMotion.continuous_final_rate h hP hN
  refine abs_phaseAverage_sub_le (((hc.sub continuous_const).div_const a).pow 2)
    ((continuous_freeFirst ν₀).pow 2) fun θ => ?_
  obtain ⟨h1, h2, -⟩ := (h θ).expansion (hP θ) (hN θ)
  have ha' : 0 < |a| := abs_pos.2 ha
  have d1 : |(N θ 1 - ν₀) / a - freeFirst ν₀ θ| ≤ |a| := by
    rw [div_sub' ha, abs_div, div_le_iff₀ ha', abs_mul_abs_self, ← sq]
    exact h1
  have d2 : |(N θ 1 - ν₀) / a| ≤ 1 := by
    rwa [abs_div, div_le_one ha']
  have d3 : |freeFirst ν₀ θ| ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 1)
      (f := fun t => cos (θ + ν₀ * t)) fun t _ => abs_cos_le_one _
    simpa [freeFirst] using this
  rw [sq_sub_sq, abs_mul, mul_comm (2 : ℝ), mul_comm |_ + _|]
  refine mul_le_mul d1 ((abs_add_le _ _).trans ?_) (abs_nonneg _) (abs_nonneg _)
  linarith

/-- `∫₀¹ (1 - u) u sin νu du`. -/
private noncomputable def gainIntegral (ν : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, (1 - u) * u * sin (ν * u)

private theorem freeSecond_eq (ν₀ θ : ℝ) :
    freeSecond ν₀ θ = -∫ t in (0 : ℝ)..1, ∫ r in (0 : ℝ)..t,
      (t - r) * (sin (θ + ν₀ * t) * cos (θ + ν₀ * r)) := by
  rw [freeSecond, intervalIntegral.integral_neg]
  refine congrArg _ (intervalIntegral.integral_congr fun t _ => ?_)
  simp only [secondIntegral, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun r _ => by ring

/-- The average over the phase of `sin(θ + x) cos(θ + y)` is `sin(x - y)/2`. -/
private theorem integral_sin_mul_cos_shift (x y : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, sin (θ + x) * cos (θ + y) = π * sin (x - y) := by
  have e : ∀ θ, sin (θ + x) * cos (θ + y)
      = (cos θ * sin x - sin θ * -cos x) * (cos θ * cos y - sin θ * sin y) := fun θ => by
    rw [sin_add, cos_add]
    ring
  simp only [e]
  rw [integral_trig_mul, sin_sub]
  ring

private theorem integral_kernel (ν t : ℝ) :
    ∫ r in (0 : ℝ)..t, (t - r) * sin (ν * t - ν * r) = ∫ u in (0 : ℝ)..t, u * sin (ν * u) := by
  have h := intervalIntegral.integral_comp_sub_left (fun u => u * sin (ν * u)) (a := 0) (b := t) t
  rw [sub_self, sub_zero] at h
  rw [← h]
  simp only [mul_sub]

private theorem integral_primitive_kernel (ν : ℝ) :
    ∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..t, u * sin (ν * u) = gainIntegral ν := by
  have hc : Continuous fun u => u * sin (ν * u) := by fun_prop
  have hd : ∀ t : ℝ, HasDerivAt (fun t => (t - 1) * ∫ u in (0 : ℝ)..t, u * sin (ν * u))
      ((∫ u in (0 : ℝ)..t, u * sin (ν * u)) - (1 - t) * t * sin (ν * t)) t := fun t => by
    refine (((hasDerivAt_id' t).sub_const 1).mul
      (hc.integral_hasStrictDerivAt 0 t).hasDerivAt).congr_deriv ?_
    ring
  have hp : Continuous fun t => ∫ u in (0 : ℝ)..t, u * sin (ν * u) :=
    continuous_primitive (fun _ _ => hc.intervalIntegrable _ _) 0
  have hg : Continuous fun t => (1 - t) * t * sin (ν * t) := by fun_prop
  have h := integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => hd t)
    ((hp.sub hg).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hp.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    sub_self, zero_mul, intervalIntegral.integral_same, mul_zero, sub_zero, sub_eq_zero] at h
  exact h

private theorem average_freeSecond (ν₀ : ℝ) :
    phaseAverage (freeSecond ν₀) = -(gainIntegral ν₀) / 2 := by
  set F : ℝ → ℝ → ℝ := fun θ t => ∫ r in (0 : ℝ)..t,
    (t - r) * (sin (θ + ν₀ * t) * cos (θ + ν₀ * r)) with hF
  have hFc : Continuous (Function.uncurry F) :=
    continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℝ × ℝ) r => (p.2 - r) * (sin (p.1 + ν₀ * p.2) * cos (p.1 + ν₀ * r)))
      (by fun_prop) continuous_snd
  have inner : ∀ t, ∫ θ in (0 : ℝ)..2 * π, F θ t
      = π * ∫ u in (0 : ℝ)..t, u * sin (ν₀ * u) := fun t => by
    simp only [hF]
    rw [intervalIntegral_intervalIntegral_swap, ← integral_kernel,
      ← intervalIntegral.integral_const_mul]
    · refine intervalIntegral.integral_congr fun r _ => ?_
      simp only [intervalIntegral.integral_const_mul, integral_sin_mul_cos_shift]
      ring
    · exact ((by fun_prop : Continuous (Function.uncurry fun θ r : ℝ =>
        (t - r) * (sin (θ + ν₀ * t) * cos (θ + ν₀ * r)))).continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have swap : ∫ θ in (0 : ℝ)..2 * π, ∫ t in (0 : ℝ)..1, F θ t
      = π * gainIntegral ν₀ := by
    rw [intervalIntegral_intervalIntegral_swap]
    · simp only [inner]
      rw [intervalIntegral.integral_const_mul, integral_primitive_kernel]
    · exact (hFc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  rw [phaseAverage, funext (freeSecond_eq ν₀), intervalIntegral.integral_neg, swap]
  have := pi_pos.ne'
  field_simp

/-- **The mean change** is `-a²/2 ∫₀¹ (1-u) u sin ν₀u du`, up to `2|a|³`. -/
private theorem abs_average_sub_gain_le (ha : a ≠ 0) (h : ∀ θ, IsPendulumMotion a (P θ) (N θ))
    (hP : ∀ θ, P θ 0 = θ) (hN : ∀ θ, N θ 0 = ν₀) :
    |phaseAverage (fun θ => N θ 1 - ν₀) / a ^ 2 - -(gainIntegral ν₀) / 2| ≤ 2 * |a| := by
  have hfree : Continuous (freeSecond ν₀) := by
    rw [funext (freeSecond_eq ν₀)]
    exact (continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θ t => ∫ r in (0 : ℝ)..t, (t - r) * (sin (θ + ν₀ * t) * cos (θ + ν₀ * r)))
      (continuous_parametric_intervalIntegral_of_continuous
        (f := fun (p : ℝ × ℝ) r => (p.2 - r) * (sin (p.1 + ν₀ * p.2) * cos (p.1 + ν₀ * r)))
        (by fun_prop) continuous_snd) 0 1).neg
  have hc := IsPendulumMotion.continuous_final_rate h hP hN
  have e : phaseAverage (fun θ => N θ 1 - ν₀) / a ^ 2
      = phaseAverage (fun θ => (N θ 1 - ν₀ - a * freeFirst ν₀ θ) / a ^ 2) := by
    have i1 : IntervalIntegrable (fun θ => N θ 1 - ν₀) volume 0 (2 * π) :=
      (hc.sub continuous_const).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun θ => a * freeFirst ν₀ θ) volume 0 (2 * π) :=
      ((continuous_freeFirst ν₀).const_mul a).intervalIntegrable _ _
    have h0 : ∫ θ in (0 : ℝ)..2 * π, freeFirst ν₀ θ = 0 := by
      simp only [freeFirst_eq, integral_trig]
    simp only [phaseAverage, intervalIntegral.integral_div]
    rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul, h0, mul_zero,
      sub_zero, mul_div_assoc]
  rw [e, ← average_freeSecond]
  refine abs_phaseAverage_sub_le (((hc.sub continuous_const).sub
    ((continuous_freeFirst ν₀).const_mul a)).div_const _) hfree fun θ => ?_
  obtain ⟨-, -, h3⟩ := (h θ).expansion (hP θ) (hN θ)
  have ha2 : 0 < a ^ 2 := by positivity
  rw [div_sub' ha2.ne', abs_div, abs_of_pos ha2, div_le_iff₀ ha2]
  refine h3.trans_eq ?_
  rw [← sq_abs a]
  ring

/-! ### The line shape and Madey's theorem -/

private theorem lineShape_eq_integral (ν : ℝ) :
    lineShape ν = 2 * ∫ u in (0 : ℝ)..1, (1 - u) * cos (ν * u) := by
  rcases eq_or_ne ν 0 with rfl | h
  · simp only [lineShape, zero_div, sinc_zero, one_pow, zero_mul, cos_zero, mul_one]
    rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id]
    norm_num
  have hd : ∀ u : ℝ, HasDerivAt (fun u => (1 - u) * sin (ν * u) / ν - cos (ν * u) / ν ^ 2)
      ((1 - u) * cos (ν * u)) u := fun u => by
    have h1 : HasDerivAt (fun u => ν * u) ν u := by
      simpa using (hasDerivAt_id' u).const_mul ν
    refine (((((hasDerivAt_id' u).const_sub 1).mul h1.sin).div_const ν).sub
      (h1.cos.div_const (ν ^ 2))).congr_deriv ?_
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    ((by fun_prop : Continuous fun u => (1 - u) * cos (ν * u)).intervalIntegrable _ _),
    lineShape, sinc_of_ne_zero (div_ne_zero h two_ne_zero)]
  have h1 : cos ν = 1 - 2 * sin (ν / 2) ^ 2 := by
    have := cos_two_mul' (ν / 2)
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at this
    linear_combination this + sin_sq_add_cos_sq (ν / 2)
  simp only [sub_self, zero_mul, zero_div, mul_one, mul_zero, sin_zero, cos_zero, h1]
  field_simp
  ring

private theorem hasDerivAt_lineShape_integral (ν : ℝ) :
    HasDerivAt lineShape (-2 * gainIntegral ν) ν := by
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun ν u => (1 - u) * cos (ν * u)) (F' := fun ν u => -((1 - u) * u * sin (ν * u)))
    (μ := volume) (a := 0) (b := 1) (x₀ := ν) (s := univ) (bound := fun _ => 1) univ_mem
    (Eventually.of_forall fun x => (by fun_prop :
      Continuous fun u => (1 - u) * cos (x * u)).aestronglyMeasurable)
    ((by fun_prop : Continuous fun u => (1 - u) * cos (ν * u)).intervalIntegrable _ _)
    (by fun_prop : Continuous fun u => -((1 - u) * u * sin (ν * u))).aestronglyMeasurable
    (Eventually.of_forall fun u hu x _ => by
      rw [uIoc_of_le zero_le_one] at hu
      have h0 : 0 ≤ (1 - u) * u := mul_nonneg (sub_nonneg.2 hu.2) hu.1.le
      have h1 : (1 - u) * u ≤ 1 := by nlinarith [hu.1, hu.2]
      rw [norm_neg, norm_mul, norm_of_nonneg h0]
      exact (mul_le_mul h1 (abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
    intervalIntegrable_const
    (Eventually.of_forall fun u _ x _ => by
      have h1 : HasDerivAt (fun x => x * u) u x := by
        simpa using (hasDerivAt_id' x).mul_const u
      exact (h1.cos.const_mul (1 - u)).congr_deriv (by ring))
  have h := key.2.const_mul 2
  rw [intervalIntegral.integral_neg, mul_neg, ← neg_mul] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall lineShape_eq_integral)

/-- The line shape is differentiable. -/
theorem hasDerivAt_lineShape (ν : ℝ) : HasDerivAt lineShape (deriv lineShape ν) ν :=
  (hasDerivAt_lineShape_integral ν).differentiableAt.hasDerivAt

/-- **Madey's theorem** with its error: the mean change is `a² S'(ν₀)/4`, up to `2|a|³`. -/
theorem abs_average_sub_le (ha : a ≠ 0) (h : ∀ θ, IsPendulumMotion a (P θ) (N θ))
    (hP : ∀ θ, P θ 0 = θ) (hN : ∀ θ, N θ 0 = ν₀) :
    |phaseAverage (fun θ => N θ 1 - ν₀) / a ^ 2 - deriv lineShape ν₀ / 4| ≤ 2 * |a| := by
  rw [(hasDerivAt_lineShape_integral ν₀).deriv,
    show -2 * gainIntegral ν₀ / 4 = -(gainIntegral ν₀) / 2 by ring]
  exact abs_average_sub_gain_le ha h hP hN

/-- **The limits of a weak wave**: for families of motions for all amplitudes, the mean change
divided by `a²` tends to `S'(ν₀)/4`, the mean square to `S(ν₀)/2`. -/
theorem tendsto_gain {P N : ℝ → ℝ → ℝ → ℝ} (h : ∀ a θ, IsPendulumMotion a (P a θ) (N a θ))
    (hP : ∀ a θ, P a θ 0 = θ) (hN : ∀ a θ, N a θ 0 = ν₀) :
    Tendsto (fun a => phaseAverage (fun θ => N a θ 1 - ν₀) / a ^ 2) (𝓝[≠] 0)
        (𝓝 (deriv lineShape ν₀ / 4)) ∧
      Tendsto (fun a => phaseAverage (fun θ => (N a θ 1 - ν₀) ^ 2) / a ^ 2) (𝓝[≠] 0)
        (𝓝 (lineShape ν₀ / 2)) := by
  have h0 : Tendsto (fun a : ℝ => 2 * |a|) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun a : ℝ => 2 * |a|) (𝓝 0) (𝓝 (2 * |0|)) :=
      (continuous_const.mul continuous_abs).tendsto 0
    rw [abs_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  constructor <;> refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ?_ h0) <;>
    filter_upwards [self_mem_nhdsWithin] with a ha
  · exact abs_average_sub_le ha (h a) (hP a) (hN a)
  · exact abs_average_sq_sub_le ha (h a) (hP a) (hN a)

/-- **No gain at resonance.** -/
theorem deriv_lineShape_zero : deriv lineShape 0 = 0 := by
  rw [(hasDerivAt_lineShape_integral 0).deriv, gainIntegral]
  simp

/-- Below resonance the gain has the opposite sign. -/
theorem deriv_lineShape_odd (ν : ℝ) : deriv lineShape (-ν) = -deriv lineShape ν := by
  rw [(hasDerivAt_lineShape_integral _).deriv, (hasDerivAt_lineShape_integral _).deriv,
    gainIntegral, gainIntegral]
  simp only [neg_mul, sin_neg, mul_neg, intervalIntegral.integral_neg, neg_neg]

private theorem mul_cos_lt_sin {x : ℝ} (h0 : 0 < x) (h1 : x < π) : x * cos x < sin x := by
  have hm : StrictMonoOn (fun x => sin x - x * cos x) (Icc 0 π) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 π)
      (by fun_prop : Continuous fun x => sin x - x * cos x).continuousOn
      (f' := fun x => x * sin x) (fun y _ => ?_) fun y hy => ?_
    · refine ((hasDerivAt_sin y).sub ((hasDerivAt_id' y).mul
        (hasDerivAt_cos y))).hasDerivWithinAt.congr_deriv ?_
      ring
    · rw [interior_Icc] at hy
      exact mul_pos hy.1 (sin_pos_of_pos_of_lt_pi hy.1 hy.2)
  have := hm (left_mem_Icc.2 pi_pos.le) ⟨h0.le, h1.le⟩ h0
  simpa using this

/-- **Gain above resonance**: for `0 < ν₀ < 2π` the line shape falls, so the electrons lose
energy to the wave; for `-2π < ν₀ < 0` they take it (`deriv_lineShape_odd`). -/
theorem deriv_lineShape_neg {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 2 * π) : deriv lineShape ν < 0 := by
  obtain ⟨x, rfl⟩ : ∃ x, ν = 2 * x := ⟨ν / 2, by ring⟩
  have hx : 0 < x := by linarith
  have hx1 : x < π := by linarith
  have hd : HasDerivAt lineShape (sin x / x * (cos x * x - sin x) / x ^ 2) (2 * x) := by
    have e : lineShape =ᶠ[𝓝 (2 * x)] fun ν => (sin (ν / 2) / (ν / 2)) ^ 2 := by
      filter_upwards [eventually_ne_nhds h0.ne'] with y hy
      rw [lineShape, sinc_of_ne_zero (div_ne_zero hy two_ne_zero)]
    have h2 : HasDerivAt (fun ν : ℝ => ν / 2) (1 / 2) (2 * x) :=
      (hasDerivAt_id' (2 * x)).div_const 2
    have e2 : 2 * x / 2 = x := by ring
    refine HasDerivAt.congr_of_eventuallyEq ?_ e
    refine ((h2.sin.div h2 (e2.symm ▸ hx.ne')).pow 2).congr_deriv ?_
    simp only [Pi.div_apply, e2]
    push_cast
    ring
  rw [hd.deriv]
  refine div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ?_ ?_) (pow_pos hx 2)
  · exact div_pos (sin_pos_of_pos_of_lt_pi hx hx1) hx
  · rw [mul_comm]
    exact sub_neg.2 (mul_cos_lt_sin hx hx1)

end PhysicsMath.Electromagnetism.ParticleBeams
