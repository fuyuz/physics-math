module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import PhysicsMath.PlasmaPhysics.LandauDamping.Lorentzian

/-!
# Stability of velocity distributions with one maximum

If the velocity distribution increases up to some velocity and decreases beyond it, the linearized
Vlasov equation has no growing mode. This is one half of Penrose's criterion.

## Physical assumptions
- `SolvesLinearVlasov` (`Basic.lean`); the velocity distribution `f₀` describes the plasma.

## Main results
- `SolvesLinearVlasov.mode_dispersion`: a growing mode obeys
  `1 = (ω_p²/k²) ∫ f₀'(v)/(v - ω/k) dv`
- `SolvesLinearVlasov.mode_eq_zero`: **no growing mode if `f₀' (v)` and `v - v_m` never have the
  same sign**
- `SolvesLinearVlasov.mode_eq_zero_of_monotoneOn`: the same for `f₀` that increases up to `v_m` and
  decreases beyond it
- `maxwell_mode_eq_zero`, `lorentzian_mode_eq_zero`: **Maxwell's** and the Lorentzian distribution
  are stable

## Not covered
- The converse: that a distribution with two maxima is unstable for some `k`, under Penrose's
  condition at the minimum (see `ColdPlasma/TwoStream.lean` for two cold beams).
- Growth of disturbances that is not due to a mode, and nonlinear stability.

## References
- O. Penrose, *Electrostatic instabilities of a uniform non-Maxwellian plasma*, Phys. Fluids **3**,
  258 (1960)
-/

@[expose] public section

open MeasureTheory Complex PhysicsMath.Mathematics
open scoped Real

namespace PhysicsMath.PlasmaPhysics

variable {k ωp v_m : ℝ} {ω : ℂ} {f₀ f₀' g : ℝ → ℝ} {h : ℝ → ℂ}

/-- The equation of a mode `h(v) e^{-iωt}`: `(kv - ω) h = (ω_p²/k) N f₀'` with `N = ∫ h`. -/
theorem SolvesLinearVlasov.mode_eq
    (hs : SolvesLinearVlasov ωp k f₀' fun t v => h v * cexp (-(I * ω * t))) (v : ℝ) :
    (k * v - ω) * h v = ωp ^ 2 / k * (∫ w, h w) * f₀' v := by
  have h1 : HasDerivAt (fun s : ℝ => h v * cexp (-(I * ω * s))) (h v * -(I * ω)) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => -(I * ω * s)) (-(I * ω)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (I * ω)).fun_neg
    simpa using h2.cexp.const_mul (h v)
  have h3 := h1.unique (hs.eq 0 v)
  simp only [densityMode, ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at h3
  refine mul_left_cancel₀ I_ne_zero ?_
  linear_combination h3

private theorem sub_div_ne_zero (hk : k ≠ 0) (hi : 0 < ω.im) (v : ℝ) : (v : ℂ) - ω / k ≠ 0 := by
  intro h0
  have := congrArg Complex.im h0
  simp [div_ofReal_im, hk, hi.ne'] at this

/-- **The dispersion relation of a growing mode**:
`1 = (ω_p²/k²) ∫ f₀'(v)/(v - ω/k) dv`. -/
theorem SolvesLinearVlasov.mode_dispersion
    (hs : SolvesLinearVlasov ωp k f₀' fun t v => h v * cexp (-(I * ω * t))) (hk : k ≠ 0)
    (hi : 0 < ω.im) (hne : h ≠ 0) :
    1 = (ωp ^ 2 / k ^ 2 : ℝ) * ∫ v : ℝ, (f₀' v : ℂ) / (v - ω / k) := by
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk
  have hv : ∀ v : ℝ, h v = (ωp ^ 2 / k ^ 2 : ℝ) * (∫ w, h w) * ((f₀' v : ℂ) / (v - ω / k)) := by
    intro v
    have h0 := sub_div_ne_zero hk hi v
    have h1 : (k : ℂ) * v - ω = k * (v - ω / k) := by
      field_simp
    have h2 := hs.mode_eq v
    rw [h1] at h2
    refine mul_left_cancel₀ (mul_ne_zero hk' h0) (h2.trans ?_)
    push_cast
    have h3 : (k : ℂ) * v - ω ≠ 0 := by
      rw [h1]
      exact mul_ne_zero hk' h0
    field_simp
  have hN : (∫ w, h w) ≠ 0 := fun h0 => hne (funext fun v => by
    rw [hv v, h0, mul_zero, zero_mul, Pi.zero_apply])
  refine mul_left_cancel₀ hN ?_
  rw [mul_one]
  conv_lhs => rw [integral_congr_ae (ae_of_all _ hv), integral_const_mul]
  ring

/-- **No growing mode for a distribution with one maximum**: if `f₀'(v) (v - v_m) ≤ 0` for every
velocity, a mode `h(v) e^{-iωt}` with `Im ω > 0` vanishes. -/
theorem SolvesLinearVlasov.mode_eq_zero
    (hs : SolvesLinearVlasov ωp k f₀' fun t v => h v * cexp (-(I * ω * t))) (hk : k ≠ 0)
    (hf' : Integrable f₀') (hm : ∀ v, f₀' v * (v - v_m) ≤ 0) (hi : 0 < ω.im) : h = 0 := by
  by_contra hne
  have h1 := hs.mode_dispersion hk hi hne
  set a : ℝ := ω.re / k with ha
  set b : ℝ := ω.im / k with hb
  have hb0 : b ≠ 0 := div_ne_zero hi.ne' hk
  have hD : ∀ v : ℝ, 0 < (v - a) ^ 2 + b ^ 2 := fun v => by positivity
  -- the two real integrals
  have hcont : Continuous fun v : ℝ => ((v - a) ^ 2 + b ^ 2)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun v => (hD v).ne'
  have hI : Integrable fun v => f₀' v * ((v - a) ^ 2 + b ^ 2)⁻¹ := by
    refine hf'.mul_bdd (c := (b ^ 2)⁻¹) hcont.aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (inv_nonneg.2 (hD v).le)]
    exact inv_anti₀ (by positivity) (le_add_of_nonneg_left (sq_nonneg _))
  have hJ : Integrable fun v => f₀' v * ((v - a) * ((v - a) ^ 2 + b ^ 2)⁻¹) := by
    refine hf'.mul_bdd (c := |b|⁻¹) ((continuous_id.sub continuous_const).mul
      hcont).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [norm_mul, norm_inv, Real.norm_of_nonneg (hD v).le, Real.norm_eq_abs, ← div_eq_mul_inv,
      inv_eq_one_div, div_le_div_iff₀ (hD v) (abs_pos.2 hb0), one_mul]
    have h2 := two_mul_le_add_sq |v - a| |b|
    rw [sq_abs, sq_abs] at h2
    nlinarith [mul_nonneg (abs_nonneg (v - a)) (abs_nonneg b)]
  have hsplit : ∀ v : ℝ, (f₀' v : ℂ) / (v - ω / k)
      = (f₀' v * ((v - a) * ((v - a) ^ 2 + b ^ 2)⁻¹) : ℝ)
        + I * (b * (f₀' v * ((v - a) ^ 2 + b ^ 2)⁻¹) : ℝ) := by
    intro v
    have hz : (v : ℂ) - ω / k = ((v - a : ℝ) : ℂ) - I * b := by
      conv_lhs => rw [← re_add_im ω]
      rw [ha, hb]
      push_cast
      ring
    have hD' : ((v : ℂ) - a) ^ 2 + (b : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (hD v).ne'
    rw [div_eq_iff (sub_div_ne_zero hk hi v), hz]
    push_cast
    field_simp
    linear_combination (f₀' v : ℂ) * b ^ 2 * I_sq
  have hint : ∫ v : ℝ, (f₀' v : ℂ) / (v - ω / k)
      = (∫ v, f₀' v * ((v - a) * ((v - a) ^ 2 + b ^ 2)⁻¹) : ℝ)
        + I * (b * ∫ v, f₀' v * ((v - a) ^ 2 + b ^ 2)⁻¹ : ℝ) := by
    have hJc : Integrable fun v => ((f₀' v * ((v - a) * ((v - a) ^ 2 + b ^ 2)⁻¹) : ℝ) : ℂ) :=
      hJ.ofReal
    have hIc : Integrable fun v => ((b * (f₀' v * ((v - a) ^ 2 + b ^ 2)⁻¹) : ℝ) : ℂ) :=
      (hI.const_mul b).ofReal
    rw [integral_congr_ae (ae_of_all _ hsplit), integral_add hJc (hIc.const_mul I),
      integral_const_mul, integral_complex_ofReal, integral_complex_ofReal, integral_const_mul]
  rw [hint] at h1
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp only [one_re, one_im, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im,
    zero_mul, mul_zero, sub_zero, add_zero, zero_add, one_mul] at hre him
  have hc : ωp ^ 2 / k ^ 2 ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hre
    exact one_ne_zero hre
  -- the imaginary part
  have hI0 : ∫ v, f₀' v * ((v - a) ^ 2 + b ^ 2)⁻¹ = 0 :=
    (mul_eq_zero.1 ((mul_eq_zero.1 him.symm).resolve_left hc)).resolve_left hb0
  -- then the real part is not positive
  have hsum : ∫ v, f₀' v * ((v - a) * ((v - a) ^ 2 + b ^ 2)⁻¹)
      = (∫ v, f₀' v * (v - v_m) * ((v - a) ^ 2 + b ^ 2)⁻¹)
        + (v_m - a) * ∫ v, f₀' v * ((v - a) ^ 2 + b ^ 2)⁻¹ := by
    have h2 : Integrable fun v => f₀' v * (v - v_m) * ((v - a) ^ 2 + b ^ 2)⁻¹ :=
      (hJ.add (hI.const_mul (a - v_m))).congr (ae_of_all _ fun v => by
        simp only [Pi.add_apply]
        ring)
    rw [← integral_const_mul, ← integral_add h2 (hI.const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun v => by ring)
  have hle : ∫ v, f₀' v * ((v - a) * ((v - a) ^ 2 + b ^ 2)⁻¹) ≤ 0 := by
    rw [hsum, hI0, mul_zero, add_zero]
    exact integral_nonpos fun v =>
      mul_nonpos_of_nonpos_of_nonneg (hm v) (inv_nonneg.2 (hD v).le)
  have : (ωp ^ 2 / k ^ 2) * ∫ v, f₀' v * ((v - a) * ((v - a) ^ 2 + b ^ 2)⁻¹) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sq_nonneg _) (sq_nonneg _)) hle
  linarith

/-- **Penrose's criterion, one half**: a velocity distribution that increases up to `v_m` and
decreases beyond it has no growing mode. -/
theorem SolvesLinearVlasov.mode_eq_zero_of_monotoneOn
    (hs : SolvesLinearVlasov ωp k f₀' fun t v => h v * cexp (-(I * ω * t))) (hk : k ≠ 0)
    (hf' : Integrable f₀') (hd : ∀ v, HasDerivAt f₀ (f₀' v) v)
    (hmono : MonotoneOn f₀ (Set.Iic v_m)) (hanti : AntitoneOn f₀ (Set.Ici v_m))
    (hi : 0 < ω.im) : h = 0 := by
  refine hs.mode_eq_zero hk hf' (v_m := v_m) (fun v => ?_) hi
  rcases lt_trichotomy v v_m with hv | rfl | hv
  · have h1 : 0 ≤ f₀' v := by
      have := hmono.derivWithin_nonneg (x := v)
      rwa [derivWithin_of_mem_nhds (Iic_mem_nhds hv), (hd v).deriv] at this
    exact mul_nonpos_of_nonneg_of_nonpos h1 (sub_nonpos.2 hv.le)
  · rw [sub_self, mul_zero]
  · have h1 : f₀' v ≤ 0 := by
      have := hanti.derivWithin_nonpos (x := v)
      rwa [derivWithin_of_mem_nhds (Ici_mem_nhds hv), (hd v).deriv] at this
    exact mul_nonpos_of_nonpos_of_nonneg h1 (sub_nonneg.2 hv.le)

/-- Maxwell's velocity distribution `e^{-v²/(2T)}/√(2πT)` at the temperature `T` (units with
`k_B = 1` and electron mass `1`). -/
noncomputable def maxwellDistribution (T v : ℝ) : ℝ :=
  Real.exp (-v ^ 2 / (2 * T)) / √(2 * π * T)

/-- The derivative `-(v/T) f₀(v)` of Maxwell's distribution. -/
noncomputable def maxwellDeriv (T v : ℝ) : ℝ :=
  -(v / T) * maxwellDistribution T v

theorem hasDerivAt_maxwellDistribution (T v : ℝ) :
    HasDerivAt (maxwellDistribution T) (maxwellDeriv T v) v := by
  have h := (((hasDerivAt_pow 2 v).fun_neg.div_const (2 * T)).exp).div_const (√(2 * π * T))
  refine h.congr_deriv ?_
  rw [maxwellDeriv, maxwellDistribution]
  ring

theorem integrable_maxwellDeriv {T : ℝ} (hT : 0 < T) : Integrable (maxwellDeriv T) := by
  refine ((integrable_mul_exp_neg_mul_sq (b := (2 * T)⁻¹) (by positivity)).const_mul
    (-(T⁻¹ / √(2 * π * T)))).congr (ae_of_all _ fun v => ?_)
  have h : -(2 * T)⁻¹ * v ^ 2 = -v ^ 2 / (2 * T) := by ring
  simp only [maxwellDeriv, maxwellDistribution, h]
  ring

/-- **A plasma with Maxwell's velocity distribution has no growing mode.** -/
theorem maxwell_mode_eq_zero {T : ℝ} (hT : 0 < T) (hk : k ≠ 0)
    (hs : SolvesLinearVlasov ωp k (maxwellDeriv T) fun t v => h v * cexp (-(I * ω * t)))
    (hi : 0 < ω.im) : h = 0 := by
  refine hs.mode_eq_zero hk (integrable_maxwellDeriv hT) (v_m := 0) (fun v => ?_) hi
  have h0 : 0 ≤ maxwellDistribution T v :=
    div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have h1 : maxwellDeriv T v * (v - 0) = -(v ^ 2 / T * maxwellDistribution T v) := by
    rw [maxwellDeriv]
    ring
  rw [h1]
  exact neg_nonpos.2 (mul_nonneg (div_nonneg (sq_nonneg v) hT.le) h0)

/-- A plasma with the Lorentzian velocity distribution has no growing mode. -/
theorem lorentzian_mode_eq_zero {v₀ : ℝ} (hv : 0 < v₀) (hk : k ≠ 0)
    (hs : SolvesLinearVlasov ωp k (lorentzianDeriv v₀) fun t v => h v * cexp (-(I * ω * t)))
    (hi : 0 < ω.im) : h = 0 := by
  refine hs.mode_eq_zero hk (integrable_lorentzianDeriv hv) (v_m := 0) (fun v => ?_) hi
  have h1 : lorentzianDeriv v₀ v * (v - 0)
      = -(v₀ / π * (2 * v ^ 2) / (v ^ 2 + v₀ ^ 2) ^ 2) := by
    rw [lorentzianDeriv]
    ring
  rw [h1]
  exact neg_nonpos.2 (div_nonneg (mul_nonneg (div_nonneg hv.le Real.pi_pos.le)
    (by positivity)) (sq_nonneg _))

end PhysicsMath.PlasmaPhysics
