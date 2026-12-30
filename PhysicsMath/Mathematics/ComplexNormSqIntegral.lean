module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Integrals over the plane of functions of `|z|²`

`∫_ℂ f(|z|²) d²z = π ∫₀^∞ f`. Pure analysis; no physical assumption is used.

## Main results
- `integrable_comp_normSq_iff`, `integral_comp_normSq`
-/

@[expose] public section

open MeasureTheory Set Real

namespace PhysicsMath.Mathematics

/-- `f(|z|²)` is integrable over the plane exactly if `f` is integrable over the half line. -/
theorem integrable_comp_normSq_iff (f : ℝ → ℝ) :
    Integrable (fun z : ℂ => f (‖z‖ ^ 2)) ↔ IntegrableOn f (Ioi 0) := by
  rw [integrable_fun_norm_addHaar (volume : Measure ℂ) (f := fun r => f (r ^ 2)),
    ← integrableOn_Ioi_comp_rpow_iff f (two_ne_zero' ℝ), Complex.finrank_real_complex]
  have e : EqOn (fun x : ℝ => (|(2 : ℝ)| * x ^ ((2 : ℝ) - 1)) • f (x ^ (2 : ℝ)))
      (fun y => (2 : ℝ) • (y ^ (2 - 1) • f (y ^ 2))) (Ioi 0) := fun x _ => by
    norm_num [mul_assoc]
  rw [integrableOn_congr_fun e measurableSet_Ioi]
  exact (integrable_smul_iff (two_ne_zero' ℝ) _).symm

/-- **`∫_ℂ f(|z|²) = π ∫₀^∞ f`**. -/
theorem integral_comp_normSq (f : ℝ → ℝ) :
    ∫ z : ℂ, f (‖z‖ ^ 2) = π * ∫ s in Ioi (0 : ℝ), f s := by
  have hv : (volume : Measure ℂ).real (Metric.ball 0 1) = π := by
    simp [measureReal_def, Complex.volume_ball]
  rw [integral_fun_norm_addHaar (volume : Measure ℂ) fun r => f (r ^ 2),
    Complex.finrank_real_complex, hv, ← integral_comp_rpow_Ioi f (two_ne_zero' ℝ)]
  have e : EqOn (fun x : ℝ => (|(2 : ℝ)| * x ^ ((2 : ℝ) - 1)) • f (x ^ (2 : ℝ)))
      (fun y => (2 : ℝ) * (y ^ (2 - 1) • f (y ^ 2))) (Ioi 0) := fun x _ => by
    norm_num [mul_assoc]
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  ring

end PhysicsMath.Mathematics
