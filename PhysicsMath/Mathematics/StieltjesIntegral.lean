module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The integral `∫₀^∞ x^{μ-1}/(1+x) dx = π / sin(πμ)`

Proved by writing `1/(1+x) = ∫₀^∞ e^{-(1+x) r} dr` and exchanging the integrals, which gives
`Γ(μ) Γ(1-μ)`.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal

namespace PhysicsMath.Mathematics

theorem sin_pi_mul_pos {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) : 0 < sin (π * μ) :=
  sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hμ) (by nlinarith [pi_pos])

/-- `∫⁻₀^∞ x^{a-1} e^{-r x} dx = r^{-a} Γ(a)`. -/
private theorem lintegral_rpow_mul_exp_neg_mul {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫⁻ x in Ioi 0, ENNReal.ofReal (x ^ (a - 1) * exp (-(r * x)))
      = ENNReal.ofReal ((1 / r) ^ a * Gamma a) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi ha hr
  have hpos : (0 : ℝ) < (1 / r) ^ a * Gamma a :=
    mul_pos (rpow_pos_of_pos (by positivity) _) (Gamma_pos_of_pos ha)
  rw [← h, ofReal_integral_eq_lintegral_ofReal]
  · exact Integrable.of_integral_ne_zero (h ▸ hpos.ne')
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    exact mul_nonneg (rpow_nonneg hx.le _) (exp_pos _).le

/-- **`∫₀^∞ x^{μ-1}/(1+x) dx = π / sin(πμ)`** for `0 < μ < 1`, with integrability. -/
theorem integrableOn_and_integral_rpow_div_one_add {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) :
    IntegrableOn (fun x : ℝ => x ^ (μ - 1) / (1 + x)) (Ioi 0) ∧
      ∫ x in Ioi 0, x ^ (μ - 1) / (1 + x) = π / sin (π * μ) := by
  have hμ' : 0 < 1 - μ := sub_pos.mpr hμ1
  have hval : Gamma μ * Gamma (1 - μ) = π / sin (π * μ) := Real.Gamma_mul_Gamma_one_sub μ
  have hpos : 0 < π / sin (π * μ) := hval ▸ mul_pos (Gamma_pos_of_pos hμ) (Gamma_pos_of_pos hμ')
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun x : ℝ => x ^ (μ - 1) / (1 + x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    exact div_nonneg (rpow_nonneg hx.le _) (by linarith)
  have hm : Measurable fun x : ℝ => x ^ (μ - 1) / (1 + x) := by fun_prop
  have h : ∫⁻ x in Ioi 0, ENNReal.ofReal (x ^ (μ - 1) / (1 + x))
      = ENNReal.ofReal (π / sin (π * μ)) := by
    have h1 : ∫⁻ x in Ioi 0, ENNReal.ofReal (x ^ (μ - 1) / (1 + x))
        = ∫⁻ x in Ioi 0, ∫⁻ r in Ioi 0,
          ENNReal.ofReal (x ^ (μ - 1) * exp (-((1 + x) * r))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
      have hx1 : 0 < 1 + x := by linarith
      have h0 := lintegral_rpow_mul_exp_neg_mul one_pos hx1
      simp only [sub_self, rpow_zero, one_mul, rpow_one, Gamma_one, mul_one] at h0
      simp only [ENNReal.ofReal_mul (rpow_nonneg hx.le _)]
      rw [lintegral_const_mul _ (by fun_prop), h0, ← ENNReal.ofReal_mul (rpow_nonneg hx.le _),
        mul_one_div]
    have h2 : ∀ r ∈ Ioi (0 : ℝ),
        ∫⁻ x in Ioi 0, ENNReal.ofReal (x ^ (μ - 1) * exp (-((1 + x) * r)))
          = ENNReal.ofReal (Gamma μ) * ENNReal.ofReal (r ^ (1 - μ - 1) * exp (-(1 * r))) := by
      intro r (hr : 0 < r)
      have h3 : ∀ x : ℝ, ENNReal.ofReal (x ^ (μ - 1) * exp (-((1 + x) * r)))
          = ENNReal.ofReal (exp (-r)) * ENNReal.ofReal (x ^ (μ - 1) * exp (-(r * x))) := by
        intro x
        rw [← ENNReal.ofReal_mul (exp_pos _).le, mul_left_comm, ← exp_add]
        congr 3
        ring
      simp only [h3]
      rw [lintegral_const_mul _ (by fun_prop), lintegral_rpow_mul_exp_neg_mul hμ hr,
        ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (Gamma_pos_of_pos hμ).le,
        one_div, inv_rpow hr.le, ← rpow_neg hr.le, show 1 - μ - 1 = -μ by ring, one_mul]
      congr 1
      ring
    rw [h1, lintegral_lintegral_swap (by fun_prop),
      setLIntegral_congr_fun measurableSet_Ioi h2, lintegral_const_mul _ (by fun_prop),
      lintegral_rpow_mul_exp_neg_mul hμ' one_pos, div_one, one_rpow, one_mul,
      ← ENNReal.ofReal_mul (Gamma_pos_of_pos hμ).le, hval]
  have hint : IntegrableOn (fun x : ℝ => x ^ (μ - 1) / (1 + x)) (Ioi 0) :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr (h ▸ ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm.aestronglyMeasurable, h,
    ENNReal.toReal_ofReal hpos.le]

end PhysicsMath.Mathematics
