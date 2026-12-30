module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import PhysicsMath.Mathematics.MonotoneLimitIntegral
public import PhysicsMath.Mathematics.Tanhc

/-!
# Integrals of `sech` and `sech²` over the line

`sech²((x - c)/Δ)` is the derivative of `Δ tanh`, and `sech x` that of `arctan (sinh x)`. Pure
analysis; no physical assumption is used.

## Main results
- `integrable_inv_cosh_sq`, `integral_inv_cosh_sq`: `∫ sech²((x - c)/Δ) = 2Δ`
- `integrable_inv_cosh`
-/

@[expose] public section

open MeasureTheory Filter Real
open scoped Topology

namespace PhysicsMath.Mathematics

private theorem hasDerivAt_mul_tanh_sub_div {Δ : ℝ} (hΔ : Δ ≠ 0) (c x : ℝ) :
    HasDerivAt (fun x => Δ * tanh ((x - c) / Δ)) ((cosh ((x - c) / Δ) ^ 2)⁻¹) x := by
  have hu : HasDerivAt (fun x => (x - c) / Δ) (1 / Δ) x :=
    ((hasDerivAt_id x).sub_const c).div_const Δ
  refine (((hasDerivAt_tanh _).comp x hu).const_mul Δ).congr_deriv ?_
  field_simp

private theorem integrable_and_integral_inv_cosh_sq {Δ : ℝ} (hΔ : 0 < Δ) (c : ℝ) :
    Integrable (fun x => (cosh ((x - c) / Δ) ^ 2)⁻¹) ∧
      ∫ x, (cosh ((x - c) / Δ) ^ 2)⁻¹ = 2 * Δ := by
  have hd := hasDerivAt_mul_tanh_sub_div hΔ.ne' c
  have hc : Continuous fun x : ℝ => (cosh ((x - c) / Δ) ^ 2)⁻¹ :=
    (by fun_prop : Continuous fun x : ℝ => cosh ((x - c) / Δ) ^ 2).inv₀
      fun x => pow_ne_zero 2 (cosh_pos _).ne'
  have h0 : ∀ x : ℝ, 0 ≤ (cosh ((x - c) / Δ) ^ 2)⁻¹ := fun x => by positivity
  have h1 : Tendsto (fun x : ℝ => (x - c) / Δ) atBot atBot :=
    (tendsto_atBot_add_const_right atBot (-c) tendsto_id).atBot_div_const hΔ
  have h2 : Tendsto (fun x : ℝ => (x - c) / Δ) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-c) tendsto_id).atTop_div_const hΔ
  have hbot := (tendsto_tanh_atBot.comp h1).const_mul Δ
  have htop := (tendsto_tanh_atTop.comp h2).const_mul Δ
  refine ⟨integrable_of_hasDerivAt_of_nonneg_of_tendsto hd hc h0 hbot htop, ?_⟩
  rw [integral_eq_sub_of_hasDerivAt_of_nonneg_of_tendsto hd hc h0 hbot htop]
  ring

theorem integrable_inv_cosh_sq {Δ : ℝ} (hΔ : 0 < Δ) (c : ℝ) :
    Integrable fun x => (cosh ((x - c) / Δ) ^ 2)⁻¹ :=
  (integrable_and_integral_inv_cosh_sq hΔ c).1

/-- `∫ sech²((x - c)/Δ) dx = 2Δ`. -/
theorem integral_inv_cosh_sq {Δ : ℝ} (hΔ : 0 < Δ) (c : ℝ) :
    ∫ x, (cosh ((x - c) / Δ) ^ 2)⁻¹ = 2 * Δ :=
  (integrable_and_integral_inv_cosh_sq hΔ c).2

private theorem integrable_inv_cosh_one : Integrable fun x : ℝ => (cosh x)⁻¹ := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => arctan (sinh x)) ((cosh x)⁻¹) x := fun x => by
    refine (hasDerivAt_sinh x).arctan.congr_deriv ?_
    have h : 1 + sinh x ^ 2 = cosh x ^ 2 := by rw [cosh_sq, add_comm]
    have := (cosh_pos x).ne'
    rw [h]
    field_simp
  refine integrable_of_hasDerivAt_of_nonneg_of_tendsto (l := -(π / 2)) (r := π / 2) hd
    (continuous_cosh.inv₀ fun x => (cosh_pos x).ne') (fun x => inv_nonneg.2 (cosh_pos x).le)
    ?_ ?_
  · exact (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp sinhOrderIso.tendsto_atBot
  · exact (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp sinhOrderIso.tendsto_atTop

/-- `sech(x/Δ)` is integrable. -/
theorem integrable_inv_cosh {Δ : ℝ} (hΔ : Δ ≠ 0) : Integrable fun x : ℝ => (cosh (x / Δ))⁻¹ :=
  integrable_inv_cosh_one.comp_div hΔ

end PhysicsMath.Mathematics
