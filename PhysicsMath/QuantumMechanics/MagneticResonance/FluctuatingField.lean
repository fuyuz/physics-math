module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Relaxation by a fluctuating field (Bloembergen, Purcell, Pound)

A transverse field `b(t)` with the correlation `E[b s b s'] = B² e^{-|s - s'|/τ}` acts on a spin
`½` of frequency `ω₀` (units with `γ = 1`). To **second order in `b`** (time-dependent
perturbation theory) the mean probability that the spin has flipped after the time `t` is

`¼ E |∫₀ᵗ b(s) e^{iω₀s} ds|²`.

Divided by `t` it tends to `J(ω₀)/4`, with `J ω = 2B²τ/(1 + ω²τ²)`. As a function of the
correlation time `τ` this rate is largest exactly at `ω₀τ = 1`: the minimum of `T₁` as a function
of the temperature. For two spins with a dipole coupling the combination is `J ω₀ + 4 J (2ω₀)`,
with one maximum at `0.61 < ω₀τ < 0.62`.

## Inputs
The correlation function of the field is an input (a process with this correlation is, e.g., the
Ornstein-Uhlenbeck process or the random telegraph signal). The flip probability is taken in second
order of perturbation theory; the expression above is its definition here, it is not derived from
the Schrödinger equation. The combination `J ω₀ + 4 J (2ω₀)` for dipole coupled spins is an input.

## Main definitions
- `flipProbability μ b ω t`, `spectralDensity B τ ω`, `dipoleRate B ω τ`

## Main results
- `flipProbability_eq`: the probability as an integral over the correlation function
- `tendsto_flipProbability_div`: **the relaxation rate `J ω₀ / 4`**
- `spectralDensity_le`, `spectralDensity_eq_max_iff`: **the minimum of `T₁` at `ω₀τ = 1`**
- `exists_max_dipoleRate`: the maximum for dipole coupled spins

## Not covered
The general relaxation theory of Wangsness, Bloch and Redfield.

## References
- N. Bloembergen, E. M. Purcell, R. V. Pound, *Relaxation Effects in Nuclear Magnetic Resonance
  Absorption*, Phys. Rev. **73**, 679 (1948)
- R. K. Wangsness, F. Bloch, *The Dynamical Theory of Nuclear Induction*, Phys. Rev. **89**, 728
  (1953) (not covered)
-/

@[expose] public section

open MeasureTheory Set Filter Complex
open scoped Topology

namespace PhysicsMath.QuantumMechanics.MagneticResonance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {b : ℝ → Ω → ℝ} {B τ ω t : ℝ}

/-- **The mean flip probability in second order** of a spin of frequency `ω` in the fluctuating
transverse field `b`, after the time `t`. -/
noncomputable def flipProbability (μ : Measure Ω) (b : ℝ → Ω → ℝ) (ω t : ℝ) : ℝ :=
  4⁻¹ * ∫ x, ‖∫ s in 0..t, (b s x : ℂ) * cexp (ω * s * I)‖ ^ 2 ∂μ

/-- **The spectral density** `J ω = 2B²τ/(1 + ω²τ²)` of the correlation `B² e^{-|u|/τ}`. -/
noncomputable def spectralDensity (B τ ω : ℝ) : ℝ := 2 * B ^ 2 * τ / (1 + ω ^ 2 * τ ^ 2)

/-! ### The probability and the correlation function -/

/-- The mean square of one quadrature of the field. -/
private theorem integral_sq_quadrature [IsProbabilityMeasure μ]
    (hb : Measurable (Function.uncurry b)) (h2 : ∀ s, MemLp (b s) 2 μ) (hsq : ∀ s,
      ∫ x, b s x ^ 2 ∂μ = B ^ 2) {g : ℝ → ℝ} (hg : Continuous g) (hg1 : ∀ s, |g s| ≤ 1)
    (ht : 0 ≤ t) :
    (∀ᵐ x ∂μ, IntervalIntegrable (fun s => b s x * g s) volume 0 t)
      ∧ Integrable (fun x => (∫ s in 0..t, b s x * g s) ^ 2) μ
      ∧ ∫ x, (∫ s in 0..t, b s x * g s) ^ 2 ∂μ
        = ∫ s in 0..t, ∫ s' in 0..t, (∫ x, b s x * b s' x ∂μ) * (g s * g s') := by
  set ν : Measure ℝ := volume.restrict (Ioc 0 t) with hν
  have hgm := hg.measurable
  -- the squared field is integrable over time and chance
  have hsqi : Integrable (fun p : ℝ × Ω => b p.1 p.2 ^ 2) (ν.prod μ) := by
    refine (integrable_prod_iff (hb.pow_const 2).aestronglyMeasurable).2
      ⟨ae_of_all _ fun s => (h2 s).integrable_sq, ?_⟩
    have e : (fun s => ∫ x, ‖b s x ^ 2‖ ∂μ) = fun _ => B ^ 2 := funext fun s => by
      simp only [Real.norm_of_nonneg (sq_nonneg _), hsq]
    exact (integrable_const (B ^ 2)).congr (ae_of_all _ fun s => (congrFun e s).symm)
  have hbi : Integrable (fun p : ℝ × Ω => b p.1 p.2 * g p.1) (ν.prod μ) := by
    refine ((hsqi.add (integrable_const (1 : ℝ))).div_const 2).mono'
      (hb.mul (hgm.comp measurable_fst)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (hg1 _)).trans ?_
    have := two_mul_le_add_sq |b p.1 p.2| 1
    rw [sq_abs] at this
    simp only [Pi.add_apply]
    linarith
  have hae : ∀ᵐ x ∂μ, Integrable (fun s => b s x * g s) ν := hbi.prod_left_ae
  -- the product of the field at two times
  set F : ℝ × ℝ → Ω → ℝ := fun p x => (b p.1 x * g p.1) * (b p.2 x * g p.2) with hF
  have hFm : Measurable (Function.uncurry F) := by
    have h1 : Measurable fun q : (ℝ × ℝ) × Ω => b q.1.1 q.2 :=
      hb.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have h3 : Measurable fun q : (ℝ × ℝ) × Ω => b q.1.2 q.2 :=
      hb.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact (h1.mul (hgm.comp (measurable_fst.comp measurable_fst))).mul
      (h3.mul (hgm.comp (measurable_snd.comp measurable_fst)))
  have hFi : Integrable (Function.uncurry F) ((ν.prod ν).prod μ) := by
    have h1 : Integrable (fun q : (ℝ × ℝ) × Ω => b q.1.1 q.2 ^ 2) ((ν.prod ν).prod μ) := by
      refine (integrable_prod_iff (Measurable.aestronglyMeasurable (by
        exact (hb.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).pow_const
          2))).2 ⟨ae_of_all _ fun p => (h2 p.1).integrable_sq, ?_⟩
      simp only [Real.norm_of_nonneg (sq_nonneg _), hsq]
      exact integrable_const _
    have h3 : Integrable (fun q : (ℝ × ℝ) × Ω => b q.1.2 q.2 ^ 2) ((ν.prod ν).prod μ) := by
      refine (integrable_prod_iff (Measurable.aestronglyMeasurable (by
        exact (hb.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).pow_const
          2))).2 ⟨ae_of_all _ fun p => (h2 p.2).integrable_sq, ?_⟩
      simp only [Real.norm_of_nonneg (sq_nonneg _), hsq]
      exact integrable_const _
    refine ((h1.add h3).div_const 2).mono' hFm.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    rw [Function.uncurry, Real.norm_eq_abs, hF, abs_mul, abs_mul, abs_mul]
    have h4 := mul_le_mul (mul_le_of_le_one_right (abs_nonneg (b q.1.1 q.2)) (hg1 q.1.1))
      (mul_le_of_le_one_right (abs_nonneg (b q.1.2 q.2)) (hg1 q.1.2))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
    have h5 := two_mul_le_add_sq |b q.1.1 q.2| |b q.1.2 q.2|
    rw [sq_abs, sq_abs] at h5
    simp only [Pi.add_apply]
    linarith
  have hsqF : ∀ x, (∫ s in 0..t, b s x * g s) ^ 2 = ∫ p, F p x ∂(ν.prod ν) := fun x => by
    rw [intervalIntegral.integral_of_le ht, sq, ← hν]
    exact (integral_prod_mul (μ := ν) (ν := ν) (fun s => b s x * g s)
      (fun s => b s x * g s)).symm
  have hint : Integrable (fun x => ∫ p, F p x ∂(ν.prod ν)) μ := hFi.integral_prod_right
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hae] with x hx
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2 hx
  · simpa only [hsqF] using hint
  · simp only [hsqF]
    have hswap : ∫ x, ∫ p, F p x ∂(ν.prod ν) ∂μ = ∫ p, ∫ x, F p x ∂μ ∂(ν.prod ν) :=
      (integral_integral_swap hFi).symm
    have hprod : Integrable (fun p => ∫ x, F p x ∂μ) (ν.prod ν) := hFi.integral_prod_left
    rw [hswap, integral_prod _ hprod]
    simp only [intervalIntegral.integral_of_le ht, ← hν]
    refine integral_congr_ae (ae_of_all _ fun s => integral_congr_ae (ae_of_all _ fun s' => ?_))
    change ∫ x, F (s, s') x ∂μ = (∫ x, b s x * b s' x ∂μ) * (g s * g s')
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hF]
    ring

/-- The inner integral of an even function of the difference of the times. -/
private theorem integral_even_sub {f : ℝ → ℝ} (hf : Continuous f) (heven : ∀ u, f (-u) = f u)
    (a t : ℝ) :
    ∫ b in 0..t, f (a - b) = (∫ u in 0..a, f u) + ∫ u in 0..t - a, f u := by
  have h1 : ∫ u in a - t..0, f u = ∫ u in 0..t - a, f u := by
    have h := intervalIntegral.integral_comp_neg (a := a - t) (b := 0) f
    simp only [heven, neg_zero, neg_sub] at h
    exact h
  rw [intervalIntegral.integral_comp_sub_left f a, sub_zero,
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ 0)
      (hf.intervalIntegrable 0 a), h1, add_comm]

/-- `∫₀ᵗ∫₀ᵗ e^{-|s-s'|/τ} cos ω(s-s')` in closed form. -/
private theorem integral_integral_correlation (hτ : 0 < τ) (ω : ℝ) (ht : 0 ≤ t) :
    ∫ s in 0..t, ∫ s' in 0..t, Real.exp (-|s - s'| / τ) * Real.cos (ω * (s - s'))
      = 2 * ((cexp ((-τ⁻¹ + ω * I) * t) - 1) / (-τ⁻¹ + ω * I) ^ 2 - t / (-τ⁻¹ + ω * I)).re := by
  set z : ℂ := -τ⁻¹ + ω * I with hz
  have hz0 : z ≠ 0 := fun h => by
    have := congrArg re h
    simp [hz, hτ.ne'] at this
  set f : ℝ → ℝ := fun u => Real.exp (-|u| / τ) * Real.cos (ω * u) with hf
  have hfc : Continuous f := by
    rw [hf]
    fun_prop
  have heven : ∀ u, f (-u) = f u := fun u => by simp only [hf, abs_neg, mul_neg, Real.cos_neg]
  have hexp : ∀ u : ℝ, HasDerivAt (fun u : ℝ => cexp (z * u)) (cexp (z * u) * z) u := fun u => by
    have h := (((hasDerivAt_id (u : ℂ)).const_mul z).cexp).comp_ofReal
    simpa using h
  have hcont : Continuous fun u : ℝ => cexp (z * u) := by fun_prop
  -- the integral of `f` from `0`
  have hFf : ∀ a, 0 ≤ a → ∫ u in 0..a, f u = ((cexp (z * a) - 1) / z).re := by
    intro a ha
    have h1 : ∫ u in 0..a, f u = ∫ u in 0..a, (cexp (z * u)).re := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le ha] at hu
      have e1 : (z * u).re = -u / τ := by
        simp [hz]
        ring
      have e2 : (z * u).im = ω * u := by simp [hz]
      simp only [hf, abs_of_nonneg hu.1, exp_re, e1, e2]
    have h2 : ∫ u in 0..a, cexp (z * u) = (cexp (z * a) - 1) / z := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ => cexp (z * u) / z) (fun u _ => ?_) (hcont.intervalIntegrable _ _),
        ofReal_zero, mul_zero, Complex.exp_zero, ← sub_div]
      refine ((hexp u).div_const z).congr_deriv ?_
      rw [mul_div_cancel_right₀ _ hz0]
    rw [h1, ← h2]
    exact reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable _ _)
  set G : ℝ → ℂ := fun a => (cexp (z * a) - 1) / z with hG
  have hGc : Continuous G := by fun_prop
  have h1 : ∫ s in 0..t, ∫ s' in 0..t, f (s - s')
      = ∫ s in 0..t, ((G s).re + (G (t - s)).re) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    rw [integral_even_sub hfc heven, hFf s hs.1, hFf (t - s) (sub_nonneg.2 hs.2)]
  have h2 : ∫ a in 0..t, G a = (cexp (z * t) - 1) / z ^ 2 - t / z := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun a : ℝ => cexp (z * a) / z ^ 2 - a / z) (fun a _ => ?_)
      (hGc.intervalIntegrable _ _)]
    · simp only [ofReal_zero, mul_zero, Complex.exp_zero, zero_div, sub_zero]
      ring
    · have hid : HasDerivAt (fun a : ℝ => (a : ℂ)) 1 a := (hasDerivAt_id (a : ℂ)).comp_ofReal
      refine (((hexp a).div_const (z ^ 2)).sub (hid.div_const z)).congr_deriv ?_
      simp only [hG]
      field_simp
  have hre : Continuous fun a => (G a).re := continuous_re.comp hGc
  change ∫ s in 0..t, ∫ s' in 0..t, f (s - s') = _
  have h3 : ∫ s in 0..t, (G (t - s)).re = ∫ s in 0..t, (G s).re := by
    rw [intervalIntegral.integral_comp_sub_left (fun a => (G a).re) t, sub_self, sub_zero]
  have hG' : Continuous fun s => (G (t - s)).re := hre.comp (continuous_const.sub continuous_id)
  have h4 : ∫ s in 0..t, (G s).re = (∫ a in 0..t, G a).re :=
    reCLM.intervalIntegral_comp_comm (hGc.intervalIntegrable _ _)
  rw [h1, intervalIntegral.integral_add (hre.intervalIntegrable _ _)
    (hG'.intervalIntegrable _ _), h3, h4, h2, two_mul]

/-- **The flip probability and the correlation function** of the field. -/
theorem flipProbability_eq [IsProbabilityMeasure μ] (hb : Measurable (Function.uncurry b))
    (h2 : ∀ s, MemLp (b s) 2 μ) (hτ : 0 < τ)
    (hcorr : ∀ s s', ∫ x, b s x * b s' x ∂μ = B ^ 2 * Real.exp (-|s - s'| / τ)) (ω : ℝ)
    (ht : 0 ≤ t) :
    flipProbability μ b ω t = B ^ 2 / 2 *
      ((cexp ((-τ⁻¹ + ω * I) * t) - 1) / (-τ⁻¹ + ω * I) ^ 2 - t / (-τ⁻¹ + ω * I)).re := by
  have hsq : ∀ s, ∫ x, b s x ^ 2 ∂μ = B ^ 2 := fun s => by
    simp only [sq (b _ _), hcorr, sub_self, abs_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
  have hc : Continuous fun s => Real.cos (ω * s) := by fun_prop
  have hs : Continuous fun s => Real.sin (ω * s) := by fun_prop
  obtain ⟨c1, c2, c3⟩ := integral_sq_quadrature hb h2 hsq hc (fun s => Real.abs_cos_le_one _) ht
  obtain ⟨s1, s2, s3⟩ := integral_sq_quadrature hb h2 hsq hs (fun s => Real.abs_sin_le_one _) ht
  have hsplit : ∀ᵐ x ∂μ, ‖∫ s in 0..t, (b s x : ℂ) * cexp (ω * s * I)‖ ^ 2
      = (∫ s in 0..t, b s x * Real.cos (ω * s)) ^ 2
        + (∫ s in 0..t, b s x * Real.sin (ω * s)) ^ 2 := by
    filter_upwards [c1, s1] with x hx hy
    have e : ∫ s in 0..t, (b s x : ℂ) * cexp (ω * s * I)
        = (∫ s in 0..t, b s x * Real.cos (ω * s) : ℝ)
          + (∫ s in 0..t, b s x * Real.sin (ω * s) : ℝ) * I := by
      rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal,
        ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_add]
      · refine intervalIntegral.integral_congr fun s _ => ?_
        simp only [← ofReal_mul, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
        push_cast
        ring
      · exact ⟨hx.1.ofReal, hx.2.ofReal⟩
      · exact ⟨(hy.1.ofReal (𝕜 := ℂ)).mul_const I, (hy.2.ofReal (𝕜 := ℂ)).mul_const I⟩
    rw [e, Complex.sq_norm, normSq_add_mul_I]
  have hker : Continuous fun p : ℝ × ℝ => Real.exp (-|p.1 - p.2| / τ) := by fun_prop
  have hadd : ∫ x, (∫ s in 0..t, b s x * Real.cos (ω * s)) ^ 2 ∂μ
        + ∫ x, (∫ s in 0..t, b s x * Real.sin (ω * s)) ^ 2 ∂μ
      = B ^ 2 * ∫ s in 0..t, ∫ s' in 0..t,
          Real.exp (-|s - s'| / τ) * Real.cos (ω * (s - s')) := by
    have hi : ∀ g : ℝ → ℝ, Continuous g → Continuous (Function.uncurry fun s s' =>
        B ^ 2 * Real.exp (-|s - s'| / τ) * (g s * g s')) := fun g hg =>
      (hker.const_mul _).mul ((hg.comp continuous_fst).mul (hg.comp continuous_snd))
    have ho : ∀ g : ℝ → ℝ, Continuous g → IntervalIntegrable (fun s => ∫ s' in 0..t,
        B ^ 2 * Real.exp (-|s - s'| / τ) * (g s * g s')) volume 0 t := fun g hg =>
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hi g hg) 0
        t).intervalIntegrable _ _
    have hin : ∀ g : ℝ → ℝ, Continuous g → ∀ s, IntervalIntegrable
        (fun s' => B ^ 2 * Real.exp (-|s - s'| / τ) * (g s * g s')) volume 0 t := fun g hg s =>
      ((hi g hg).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    rw [c3, s3]
    simp only [hcorr]
    rw [← intervalIntegral.integral_add (ho _ hc) (ho _ hs),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [← intervalIntegral.integral_add (hin _ hc s) (hin _ hs s),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s' _ => ?_
    rw [mul_sub, Real.cos_sub]
    ring
  rw [flipProbability, integral_congr_ae hsplit, integral_add c2 s2, hadd,
    integral_integral_correlation hτ ω ht]
  ring

/-- **The relaxation rate**: the flip probability per time tends to `J ω / 4`. -/
theorem tendsto_flipProbability_div [IsProbabilityMeasure μ]
    (hb : Measurable (Function.uncurry b)) (h2 : ∀ s, MemLp (b s) 2 μ) (hτ : 0 < τ)
    (hcorr : ∀ s s', ∫ x, b s x * b s' x ∂μ = B ^ 2 * Real.exp (-|s - s'| / τ)) (ω : ℝ) :
    Tendsto (fun t => flipProbability μ b ω t / t) atTop (𝓝 (spectralDensity B τ ω / 4)) := by
  set z : ℂ := -τ⁻¹ + ω * I with hz
  have hz0 : z ≠ 0 := fun h => by
    have := congrArg re h
    simp [hz, hτ.ne'] at this
  have hsmall : Tendsto (fun t : ℝ => (cexp (z * t) - 1) / z ^ 2 / t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t => 2 / ‖z ^ 2‖ / t) ?_
      (tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [norm_div, norm_div, norm_real, Real.norm_of_nonneg ht.le]
    gcongr
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖cexp (z * t)‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have e : (z * t).re = -(τ⁻¹ * t) := by simp [hz]
      rw [e, neg_nonpos]
      exact mul_nonneg (inv_nonneg.2 hτ.le) ht.le
    rw [norm_one]
    linarith
  have hlim : Tendsto (fun t : ℝ => B ^ 2 / 2 * ((cexp (z * t) - 1) / z ^ 2 / t - 1 / z).re)
      atTop (𝓝 (B ^ 2 / 2 * (0 - 1 / z).re)) :=
    ((continuous_re.tendsto _).comp (hsmall.sub_const _)).const_mul _
  have e : B ^ 2 / 2 * (0 - 1 / z).re = spectralDensity B τ ω / 4 := by
    have h1 : (0 - 1 / z).re = τ / (1 + ω ^ 2 * τ ^ 2) := by
      have h2 : normSq z = τ⁻¹ ^ 2 + ω ^ 2 := by
        rw [hz, ← ofReal_neg, normSq_add_mul_I, neg_sq]
      have h3 : z.re = -τ⁻¹ := by simp [hz]
      rw [zero_sub, neg_re, one_div, inv_re, h2, h3]
      have := hτ.ne'
      have : 1 + ω ^ 2 * τ ^ 2 ≠ 0 := by positivity
      field_simp
    rw [h1, spectralDensity]
    ring
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [flipProbability_eq hb h2 hτ hcorr ω ht.le, ← hz, mul_div_assoc, ← div_ofReal_re]
  refine congrArg (fun w : ℂ => B ^ 2 / 2 * w.re) ?_
  have := ofReal_ne_zero.2 ht.ne'
  field_simp

/-! ### The dependence on the correlation time -/

/-- The spectral density is at most `B²/ω`. -/
theorem spectralDensity_le (hω : 0 < ω) (τ : ℝ) : spectralDensity B τ ω ≤ B ^ 2 / ω := by
  rw [spectralDensity, div_le_div_iff₀ (by positivity) hω]
  have h := mul_nonneg (sq_nonneg B) (sq_nonneg (ω * τ - 1))
  linear_combination h

/-- **The largest rate, the minimum of `T₁`,** is reached exactly at `ωτ = 1`. -/
theorem spectralDensity_eq_max_iff (hω : 0 < ω) (hB : B ≠ 0) :
    spectralDensity B τ ω = B ^ 2 / ω ↔ ω * τ = 1 := by
  rw [spectralDensity, div_eq_div_iff (by positivity) hω.ne']
  constructor
  · intro h
    have h1 : B ^ 2 * (ω * τ - 1) ^ 2 = 0 := by linear_combination -h
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 ((mul_eq_zero.1 h1).resolve_left (pow_ne_zero 2 hB)))
  · intro h
    linear_combination -(B ^ 2 * (ω * τ - 1)) * h

/-- **The rate of dipole coupled spins**, `J ω + 4 J (2ω)`, as a function of the correlation
time. -/
noncomputable def dipoleRate (B ω τ : ℝ) : ℝ :=
  spectralDensity B τ ω + 4 * spectralDensity B τ (2 * ω)

/-- The shape `x/(1+x²) + 4x/(1+4x²)` of the dipole rate has one maximum. -/
private theorem exists_max_dipoleShape : ∃ x₀ ∈ Ioo (0.61 : ℝ) 0.62,
    StrictMonoOn (fun x : ℝ => x / (1 + x ^ 2) + 4 * x / (1 + 4 * x ^ 2)) (Icc 0 x₀)
      ∧ StrictAntiOn (fun x : ℝ => x / (1 + x ^ 2) + 4 * x / (1 + 4 * x ^ 2)) (Ici x₀) := by
  set N : ℝ → ℝ := fun x => 5 - x ^ 2 - 20 * (x ^ 2) ^ 2 - 32 * (x ^ 2) ^ 3 with hN
  have hNc : Continuous N := by
    rw [hN]
    fun_prop
  obtain ⟨x₀, hx, h0⟩ := intermediate_value_Ioo' (by norm_num : (0.61 : ℝ) ≤ 0.62) hNc.continuousOn
    (show (0 : ℝ) ∈ Ioo (N 0.62) (N 0.61) by constructor <;> norm_num [hN])
  have hx0 : 0 < x₀ := lt_trans (by norm_num) hx.1
  have hanti : StrictAntiOn N (Ici 0) := by
    intro a ha c _ hac
    have h1 : a ^ 2 < c ^ 2 := pow_lt_pow_left₀ hac ha two_ne_zero
    have h2 := pow_lt_pow_left₀ h1 (sq_nonneg a) two_ne_zero
    have h3 := pow_lt_pow_left₀ h1 (sq_nonneg a) three_ne_zero
    simp only [hN]
    linarith
  set f : ℝ → ℝ := fun x => x / (1 + x ^ 2) + 4 * x / (1 + 4 * x ^ 2) with hf
  have hd : ∀ x, HasDerivAt f (N x / ((1 + x ^ 2) ^ 2 * (1 + 4 * x ^ 2) ^ 2)) x := by
    intro x
    have h1 : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
    have h2 : (1 : ℝ) + 4 * x ^ 2 ≠ 0 := by positivity
    have hs := hasDerivAt_pow 2 x
    refine (((hasDerivAt_id' x).div (hs.const_add 1) h1).add
      (((hasDerivAt_id' x).const_mul 4).div ((hs.const_mul 4).const_add 1) h2)).congr_deriv ?_
    simp only [hN]
    push_cast
    field_simp
    ring
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hden : ∀ x : ℝ, 0 < (1 + x ^ 2) ^ 2 * (1 + 4 * x ^ 2) ^ 2 := fun x => by positivity
  refine ⟨x₀, hx, ?_, ?_⟩
  · refine strictMonoOn_of_deriv_pos (convex_Icc 0 x₀) hfc.continuousOn fun x hx' => ?_
    rw [interior_Icc] at hx'
    rw [(hd x).deriv]
    exact div_pos (h0 ▸ hanti hx'.1.le hx0.le hx'.2) (hden x)
  · refine strictAntiOn_of_deriv_neg (convex_Ici x₀) hfc.continuousOn fun x hx' => ?_
    rw [interior_Ici] at hx'
    rw [(hd x).deriv]
    exact div_neg_of_neg_of_pos (h0 ▸ hanti hx0.le (hx0.trans hx').le hx') (hden x)

/-- **The dipole rate has exactly one maximum** as a function of the correlation time, at
`ωτ = x₀` with `0.61 < x₀ < 0.62`: it increases strictly before and decreases strictly after. -/
theorem exists_max_dipoleRate (hω : 0 < ω) (hB : B ≠ 0) :
    ∃ x₀ ∈ Ioo (0.61 : ℝ) 0.62, StrictMonoOn (dipoleRate B ω) (Icc 0 (x₀ / ω))
      ∧ StrictAntiOn (dipoleRate B ω) (Ici (x₀ / ω)) := by
  obtain ⟨x₀, hx, hm, ha⟩ := exists_max_dipoleShape
  set f : ℝ → ℝ := fun x => x / (1 + x ^ 2) + 4 * x / (1 + 4 * x ^ 2) with hf
  have e : ∀ τ, dipoleRate B ω τ = 2 * B ^ 2 / ω * f (ω * τ) := fun τ => by
    have h1 : (1 : ℝ) + ω ^ 2 * τ ^ 2 ≠ 0 := by positivity
    have h2 : (1 : ℝ) + 4 * (ω ^ 2 * τ ^ 2) ≠ 0 := by positivity
    have := hω.ne'
    simp only [dipoleRate, spectralDensity, hf, mul_pow]
    rw [show (2 : ℝ) ^ 2 * ω ^ 2 * τ ^ 2 = 4 * (ω ^ 2 * τ ^ 2) by ring]
    field_simp
  have hc : 0 < 2 * B ^ 2 / ω := by
    have := pow_two_pos_of_ne_zero hB
    positivity
  have hmul : ∀ y, ω * (y / ω) = y := fun y => mul_div_cancel₀ _ hω.ne'
  refine ⟨x₀, hx, fun a ha' c hc' hac => ?_, fun a ha' c hc' hac => ?_⟩
  · rw [e, e]
    refine mul_lt_mul_of_pos_left (hm ⟨mul_nonneg hω.le ha'.1, ?_⟩
      ⟨mul_nonneg hω.le hc'.1, ?_⟩ (mul_lt_mul_of_pos_left hac hω)) hc
    exacts [(mul_le_mul_of_nonneg_left ha'.2 hω.le).trans_eq (hmul _),
      (mul_le_mul_of_nonneg_left hc'.2 hω.le).trans_eq (hmul _)]
  · rw [e, e]
    refine mul_lt_mul_of_pos_left (ha ?_ ?_ (mul_lt_mul_of_pos_left hac hω)) hc
    exacts [(hmul _).symm.trans_le (mul_le_mul_of_nonneg_left ha' hω.le),
      (hmul _).symm.trans_le (mul_le_mul_of_nonneg_left hc' hω.le)]

end PhysicsMath.QuantumMechanics.MagneticResonance
