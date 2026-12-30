module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# A ramp in two boundary layers

The continuous, piecewise linear function on `[0, h]` that has the slope `1` in the two layers of
width `δ` at the ends and is constant between them. The background profiles of the bounds on
turbulent flows are multiples of it. Pure analysis; no physical assumption is used.

## Main definitions
- `twoLayerRamp h δ z`

## Main results
- `integral_twoLayerRamp_mul_deriv`: integration by parts against the ramp
-/

@[expose] public section

open MeasureTheory Set intervalIntegral

namespace PhysicsMath.Mathematics

/-- The continuous function with slope `1` on `[0, δ]` and `[h - δ, h]` and slope `0` between, that
vanishes at `0`. -/
def twoLayerRamp (h δ z : ℝ) : ℝ := min z δ + max (z - (h - δ)) 0

variable {h δ : ℝ}

theorem continuous_twoLayerRamp (h δ : ℝ) : Continuous (twoLayerRamp h δ) := by
  unfold twoLayerRamp
  fun_prop

theorem twoLayerRamp_zero (hδ : 0 ≤ δ) (h2 : 2 * δ ≤ h) : twoLayerRamp h δ 0 = 0 := by
  rw [twoLayerRamp, min_eq_left hδ, max_eq_right (by linarith), add_zero]

theorem twoLayerRamp_top (hδ : 0 ≤ δ) (h2 : 2 * δ ≤ h) : twoLayerRamp h δ h = 2 * δ := by
  rw [twoLayerRamp, min_eq_right (by linarith), max_eq_left (by linarith)]
  ring

/-- **Integration by parts against the ramp**: the derivative of the ramp is `1` in the two layers
and `0` between them. -/
theorem integral_twoLayerRamp_mul_deriv {F F' : ℝ → ℝ} (hF : ∀ z, HasDerivAt F (F' z) z)
    (hF' : Continuous F') (hδ : 0 ≤ δ) (h2 : 2 * δ ≤ h) :
    ∫ z in (0 : ℝ)..h, twoLayerRamp h δ z * F' z
      = 2 * δ * F h - ((∫ z in (0 : ℝ)..δ, F z) + ∫ z in (h - δ)..h, F z) := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun z => (hF z).continuousAt
  have c : Continuous fun z => twoLayerRamp h δ z * F' z := (continuous_twoLayerRamp h δ).mul hF'
  have i : ∀ a b, IntervalIntegrable (fun z => twoLayerRamp h δ z * F' z) volume a b :=
    fun a b => c.intervalIntegrable a b
  have ibp : ∀ (a b : ℝ) (u u' : ℝ → ℝ), (∀ z, HasDerivAt u (u' z) z) → Continuous u' →
      a ≤ b → (∀ z ∈ Icc a b, twoLayerRamp h δ z = u z) →
      ∫ z in a..b, twoLayerRamp h δ z * F' z
        = u b * F b - u a * F a - ∫ z in a..b, u' z * F z := by
    intro a b u u' hu hu' hab he
    rw [integral_congr (g := fun z => u z * F' z) fun z hz => by
      rw [uIcc_of_le hab] at hz
      simp only [he z hz]]
    exact integral_mul_deriv_eq_deriv_mul (fun z _ => hu z) (fun z _ => hF z)
      (hu'.intervalIntegrable _ _) (hF'.intervalIntegrable _ _)
  have h1 := ibp 0 δ (fun z => z) (fun _ => 1) (fun z => hasDerivAt_id' z) continuous_const hδ
    fun z hz => by
      rw [twoLayerRamp, min_eq_left hz.2, max_eq_right (by linarith [hz.2]), add_zero]
  have h3 := ibp δ (h - δ) (fun _ => δ) (fun _ => 0) (fun z => hasDerivAt_const z δ)
    continuous_const (by linarith) fun z hz => by
      rw [twoLayerRamp, min_eq_right hz.1, max_eq_right (by linarith [hz.2]), add_zero]
  have h4 := ibp (h - δ) h (fun z => z - (h - 2 * δ)) (fun _ => 1)
    (fun z => (hasDerivAt_id' z).sub_const _) continuous_const (by linarith) fun z hz => by
      rw [twoLayerRamp, min_eq_right (by linarith [hz.1]), max_eq_left (by linarith [hz.1])]
      ring
  rw [← integral_add_adjacent_intervals (i 0 δ) (i δ h),
    ← integral_add_adjacent_intervals (i δ (h - δ)) (i (h - δ) h), h1, h3, h4]
  simp only [one_mul, zero_mul, intervalIntegral.integral_zero]
  ring

end PhysicsMath.Mathematics
