module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The Fourier transform of the Lorentzian

`∫ e^{-iuv} (w/π)/(v² + w²) dv = e^{-w|u|}` for `w > 0`. It follows from the integral of
`e^{-w|u|}` and Fourier inversion. Pure analysis; no physical assumption is used.

## Main definitions
- `lorentzian w v = (w/π)/(v² + w²)`

## Main results
- `integrable_lorentzian`, `integral_exp_mul_lorentzian`
- `integral_exp_neg_mul_abs_mul_cos`: the transform of `e^{-w|u|}`
- `isProbabilityMeasure_withDensity_lorentzian`, `integral_cos_mul_withDensity_lorentzian`
-/

@[expose] public section

open MeasureTheory Set Complex FourierTransform
open scoped Real

namespace PhysicsMath.Mathematics

/-- The Lorentzian `(w/π)/(v² + w²)` of half width `w`, the density of Cauchy's distribution. -/
noncomputable def lorentzian (w v : ℝ) : ℝ :=
  w / π / (v ^ 2 + w ^ 2)

variable {w : ℝ}

theorem continuous_lorentzian (hw : w ≠ 0) : Continuous (lorentzian w) :=
  continuous_const.div ((continuous_pow 2).add continuous_const) fun v => by positivity

theorem integrable_lorentzian (hw : 0 < w) : Integrable (lorentzian w) := by
  have h : lorentzian w = fun v => (w * π)⁻¹ * (1 + (w⁻¹ * v) ^ 2)⁻¹ := by
    funext v
    have := Real.pi_pos.ne'
    have := hw.ne'
    have : v ^ 2 + w ^ 2 ≠ 0 := by positivity
    have : 1 + (w⁻¹ * v) ^ 2 ≠ 0 := by positivity
    rw [lorentzian]
    field_simp
    ring
  rw [h]
  exact (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hw.ne')).const_mul _

/-- `∫ e^{-w|u|} e^{-iηu} du = 2w/(w² + η²)`. -/
private theorem integrable_and_integral_exp_abs (hw : 0 < w) (η : ℝ) :
    Integrable (fun u : ℝ => cexp (-(I * η * u)) * Real.exp (-w * |u|)) ∧
      ∫ u : ℝ, cexp (-(I * η * u)) * Real.exp (-w * |u|) = (2 * w / (w ^ 2 + η ^ 2) : ℝ) := by
  set f : ℝ → ℂ := fun u => cexp (-(I * η * u)) * Real.exp (-w * |u|) with hf
  set a : ℂ := -w - I * η with ha
  set b : ℂ := -w + I * η with hb
  have hare : a.re < 0 := by simpa [ha] using hw
  have hbre : b.re < 0 := by simpa [hb] using hw
  have hp : EqOn (fun u : ℝ => cexp (a * u)) f (Ioi 0) := fun u (hu : 0 < u) => by
    simp only [hf, abs_of_pos hu, ofReal_exp, ← Complex.exp_add]
    push_cast
    rw [ha]
    ring_nf
  have hn : EqOn (fun u : ℝ => cexp (b * u)) (fun u => f (-u)) (Ioi 0) := fun u (hu : 0 < u) => by
    simp only [hf, abs_neg, abs_of_pos hu, ofReal_exp, ← Complex.exp_add]
    push_cast
    rw [hb]
    ring_nf
  have hIoi : IntegrableOn f (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi hare 0).congr_fun hp measurableSet_Ioi
  have hneg : IntegrableOn (fun u => f (-u)) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi hbre 0).congr_fun hn measurableSet_Ioi
  have hIic : IntegrableOn f (Iic 0) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := f) (s := Iio 0)
    refine h.1 ?_
    simpa [Function.comp_def] using hneg
  have hint : Integrable f := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hIic.union hIoi
  refine ⟨hint, ?_⟩
  have h1 : ∫ u in Ioi (0 : ℝ), f u = -1 / a := by
    rw [← setIntegral_congr_fun measurableSet_Ioi hp, integral_exp_mul_complex_Ioi hare]
    simp
  have h2 : ∫ u in Iic (0 : ℝ), f u = -1 / b := by
    have h := integral_comp_neg_Iic (0 : ℝ) (fun u => f (-u))
    simp only [neg_neg, neg_zero] at h
    rw [h, ← setIntegral_congr_fun measurableSet_Ioi hn, integral_exp_mul_complex_Ioi hbre]
    simp
  have ha0 : a ≠ 0 := fun h => hare.ne (by rw [h, zero_re])
  have hb0 : b ≠ 0 := fun h => hbre.ne (by rw [h, zero_re])
  have hd : ((w ^ 2 + η ^ 2 : ℝ) : ℂ) = a * b := by
    push_cast
    rw [ha, hb]
    linear_combination (η : ℂ) ^ 2 * I_sq
  rw [← intervalIntegral.integral_Iic_add_Ioi hIic hIoi, h1, h2, ofReal_div, hd]
  field_simp
  push_cast
  rw [ha, hb]
  ring

/-- **The Fourier transform of `e^{-w|u|}`** is the Lorentzian `2w/(w² + η²)`. -/
theorem integral_exp_neg_mul_abs_mul_cos (hw : 0 < w) (η : ℝ) :
    ∫ u : ℝ, Real.exp (-(w * |u|)) * Real.cos (η * u) = 2 * w / (w ^ 2 + η ^ 2) := by
  obtain ⟨hint, h⟩ := integrable_and_integral_exp_abs hw η
  have hre := integral_re hint
  simp only [RCLike.re_to_complex] at hre
  rw [h, ofReal_re] at hre
  rw [← hre]
  congr 1 with u
  rw [re_mul_ofReal, show -(I * η * u) = ((-(η * u) : ℝ) : ℂ) * I by push_cast; ring,
    exp_ofReal_mul_I_re, Real.cos_neg, neg_mul, mul_comm]

/-- **The Fourier transform of the Lorentzian**: `∫ e^{-iuv} (w/π)/(v² + w²) dv = e^{-w|u|}`. -/
theorem integral_exp_mul_lorentzian (hw : 0 < w) (u : ℝ) :
    ∫ v : ℝ, cexp (-(I * u * v)) * lorentzian w v = Real.exp (-w * |u|) := by
  set φ : ℝ → ℂ := fun x => Real.exp (-w * |x|) with hφ
  have hφc : Continuous φ :=
    continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_abs))
  have hφi : Integrable φ := by
    have h := (integrable_and_integral_exp_abs hw 0).1
    simpa [hφ] using h
  have hF : 𝓕 φ = fun ξ => ((2 * w / (w ^ 2 + (2 * π * ξ) ^ 2) : ℝ) : ℂ) := by
    funext ξ
    rw [Real.fourier_real_eq_integral_exp_smul, ← (integrable_and_integral_exp_abs hw _).2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hφ, smul_eq_mul]
    push_cast
    ring_nf
  have hF' : (fun ξ => ((2 * w / (w ^ 2 + (2 * π * ξ) ^ 2) : ℝ) : ℂ))
      = fun ξ => ((2 * π * lorentzian w (2 * π * ξ) : ℝ) : ℂ) := by
    funext ξ
    have := Real.pi_pos.ne'
    have : w ^ 2 + (2 * π * ξ) ^ 2 ≠ 0 := by positivity
    have : (2 * π * ξ) ^ 2 + w ^ 2 ≠ 0 := by positivity
    congr 1
    rw [lorentzian]
    field_simp
    ring
  have hFi : Integrable (𝓕 φ) := by
    rw [hF, hF']
    exact (((integrable_lorentzian hw).comp_mul_left' (by positivity : (2 * π) ≠ 0)).const_mul
      _).ofReal
  have h := congrFun (hφc.fourierInv_fourier_eq hφi hFi) (-u)
  rw [Real.fourierInv_eq', hF, hF'] at h
  have h2 : ∫ v : ℝ, cexp (-(I * u * v)) * lorentzian w v
      = ∫ ξ : ℝ, cexp (↑(2 * π * inner ℝ ξ (-u)) * I)
          • ((2 * π * lorentzian w (2 * π * ξ) : ℝ) : ℂ) := by
    have hs := Measure.integral_comp_mul_left
      (fun v : ℝ => cexp (-(I * u * v)) * lorentzian w v) (2 * π)
    rw [abs_of_pos (inv_pos.2 Real.two_pi_pos)] at hs
    have he : (fun ξ : ℝ => cexp (↑(2 * π * inner ℝ ξ (-u)) * I)
          • ((2 * π * lorentzian w (2 * π * ξ) : ℝ) : ℂ))
        = fun ξ : ℝ => (2 * π : ℂ)
          * (cexp (-(I * u * (2 * π * ξ : ℝ))) * lorentzian w (2 * π * ξ)) := by
      funext ξ
      rw [RCLike.inner_apply, conj_trivial, smul_eq_mul,
        show (↑(2 * π * (-u * ξ)) : ℂ) * I = -(I * u * (2 * π * ξ : ℝ)) by push_cast; ring]
      push_cast
      ring
    have h2π : (2 * π : ℂ) ≠ 0 := by
      exact_mod_cast Real.two_pi_pos.ne'
    rw [he, integral_const_mul, hs, real_smul, ofReal_inv, ofReal_mul, ofReal_ofNat,
      mul_inv_cancel_left₀ h2π]
  rw [h2, h, hφ]
  simp only [abs_neg]

theorem lorentzian_nonneg (hw : 0 ≤ w) (v : ℝ) : 0 ≤ lorentzian w v := by
  unfold lorentzian
  positivity

/-- Cauchy's distribution is a probability measure. -/
theorem isProbabilityMeasure_withDensity_lorentzian (hw : 0 < w) :
    IsProbabilityMeasure (volume.withDensity fun v => ENNReal.ofReal (lorentzian w v)) := by
  have h0 : ∫ v, lorentzian w v = 1 := by
    have h := integral_exp_mul_lorentzian hw 0
    simp only [ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul, abs_zero,
      Real.exp_zero, ofReal_one] at h
    rw [integral_complex_ofReal] at h
    exact_mod_cast h
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_lorentzian hw)
      (ae_of_all _ (lorentzian_nonneg hw.le)), h0, ENNReal.ofReal_one]

/-- **The characteristic function of Cauchy's distribution**: `∫ cos(uv) dν(v) = e^{-w|u|}`. -/
theorem integral_cos_mul_withDensity_lorentzian (hw : 0 < w) (u : ℝ) :
    ∫ v, Real.cos (v * u) ∂(volume.withDensity fun v => ENNReal.ofReal (lorentzian w v))
      = Real.exp (-w * |u|) := by
  have hi : Integrable fun v : ℝ => cexp (-(I * u * v)) * lorentzian w v := by
    refine (integrable_lorentzian hw).ofReal.bdd_mul (c := 1)
      (by fun_prop : Continuous fun v : ℝ => cexp (-(I * u * v))).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    rw [Complex.norm_exp]
    simp
  have hre := congrArg Complex.re (integral_exp_mul_lorentzian hw u)
  rw [← RCLike.re_eq_complex_re, ← integral_re hi, RCLike.re_eq_complex_re, ofReal_re] at hre
  have hm : Measurable fun v => ENNReal.ofReal (lorentzian w v) :=
    (continuous_lorentzian hw.ne').measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← hre]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [ENNReal.toReal_ofReal (lorentzian_nonneg hw.le v), smul_eq_mul,
    Complex.re_mul_ofReal, Complex.exp_re]
  simp [mul_comm]

end PhysicsMath.Mathematics
