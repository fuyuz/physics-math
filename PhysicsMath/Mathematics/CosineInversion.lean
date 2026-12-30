module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Inversion of the cosine transform at the origin

For a continuous `f`, integrable on the half line, whose cosine transform
`C ω = ∫₀^∞ f t cos ωt dt` is integrable, `∫ C ω dω = π f 0`. Pure mathematics; no physical
assumption is used.

## Main results
- `integral_cosineTransform`
-/

@[expose] public section

open MeasureTheory Set Real Complex
open scoped FourierTransform

namespace PhysicsMath.Mathematics

/-- **The integral of the cosine transform** is `π f 0`. -/
theorem integral_cosineTransform {f : ℝ → ℝ} (hf : Continuous f) (hi : IntegrableOn f (Ioi 0))
    (hC : Integrable fun ω => ∫ t in Ioi 0, f t * Real.cos (ω * t)) :
    ∫ ω, (∫ t in Ioi 0, f t * Real.cos (ω * t)) = π * f 0 := by
  set C : ℝ → ℝ := fun ω => ∫ t in Ioi 0, f t * Real.cos (ω * t) with hCd
  set φ : ℝ → ℂ := fun t => (f |t| : ℂ) with hφ
  have hφc : Continuous φ := continuous_ofReal.comp (hf.comp continuous_abs)
  have hφi : Integrable φ := by
    have h1 : IntegrableOn φ (Ioi 0) := by
      refine IntegrableOn.congr_fun (f := fun t => (f t : ℂ)) hi.ofReal (fun t ht => ?_)
        measurableSet_Ioi
      simp only [hφ, abs_of_pos (mem_Ioi.1 ht)]
    have h2 : IntegrableOn φ (Iic 0) := by
      have h0 : IntegrableOn φ (Ici 0) := by
        rw [integrableOn_Ici_iff_integrableOn_Ioi]
        exact h1
      have h := h0.comp_neg
      rw [neg_Ici, neg_zero] at h
      simpa only [hφ, abs_neg] using h
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact h2.union h1
  have hF : 𝓕 φ = fun ξ => ((2 * C (2 * π * ξ) : ℝ) : ℂ) := by
    funext ξ
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp only [smul_eq_mul]
    have hint : Integrable fun v : ℝ => cexp (↑(-2 * π * v * ξ) * I) * φ v := by
      refine hφi.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
        (Filter.Eventually.of_forall fun v => ?_)
      rw [Complex.norm_exp_ofReal_mul_I]
    have h1 := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hint.integrableOn
      hint.integrableOn
    have h2 : ∫ v in Iic (0 : ℝ), cexp (↑(-2 * π * v * ξ) * I) * φ v
        = ∫ v in Ioi (0 : ℝ), cexp (↑(2 * π * v * ξ) * I) * φ v := by
      have h := integral_comp_neg_Iic (0 : ℝ) fun v => cexp (↑(2 * π * v * ξ) * I) * φ v
      rw [neg_zero] at h
      rw [← h]
      refine setIntegral_congr_fun measurableSet_Iic fun v _ => ?_
      simp only [hφ, abs_neg]
      ring_nf
    have hint' : Integrable fun v : ℝ => cexp (↑(2 * π * v * ξ) * I) * φ v := by
      refine hφi.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
        (Filter.Eventually.of_forall fun v => ?_)
      rw [Complex.norm_exp_ofReal_mul_I]
    rw [← h1, h2, ← integral_add hint'.integrableOn hint.integrableOn, hCd]
    simp only
    rw [← integral_const_mul, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have e1 : cexp (↑(2 * π * t * ξ) * I) + cexp (↑(-2 * π * t * ξ) * I)
        = 2 * (Real.cos (2 * π * ξ * t) : ℂ) := by
      rw [ofReal_cos, two_cos]
      push_cast
      ring_nf
    simp only [hφ, abs_of_pos (mem_Ioi.1 ht)]
    rw [← add_mul, e1]
    push_cast
    ring
  have hFi : Integrable (𝓕 φ) := by
    rw [hF]
    exact ((hC.comp_mul_left' (by positivity : (2 * π) ≠ 0)).const_mul 2).ofReal
  have h := congrFun (hφc.fourierInv_fourier_eq hφi hFi) 0
  rw [Real.fourierInv_eq', hF] at h
  simp only [inner_zero_right, mul_zero, ofReal_zero, zero_mul, Complex.exp_zero, one_smul] at h
  rw [integral_complex_ofReal, integral_const_mul, Measure.integral_comp_mul_left C (2 * π),
    abs_of_pos (inv_pos.2 two_pi_pos), smul_eq_mul] at h
  simp only [hφ, abs_zero, ofReal_inj] at h
  rw [← h]
  field_simp

end PhysicsMath.Mathematics
