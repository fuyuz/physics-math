module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A remainder of the exponential on the imaginary axis

Pure analysis; no physical assumption is used.

## Main results
- `norm_one_sub_mul_exp_sub_one_le`: `|(1 - iθ) e^{iθ} - 1| ≤ θ²/2`
-/

@[expose] public section

open Complex MeasureTheory

namespace PhysicsMath.Mathematics

/-- `|(1 - iθ) e^{iθ} - 1| ≤ θ²/2`. -/
theorem norm_one_sub_mul_exp_sub_one_le (θ : ℝ) :
    ‖(1 - I * θ) * exp (I * θ) - 1‖ ≤ θ ^ 2 / 2 := by
  -- the value at `-θ` is the conjugate
  wlog hθ : 0 ≤ θ with H
  · have h := H (-θ) (by linarith)
    have e : (1 - I * ((-θ : ℝ) : ℂ)) * exp (I * ((-θ : ℝ) : ℂ)) - 1
        = (starRingEnd ℂ) ((1 - I * θ) * exp (I * θ) - 1) := by
      rw [map_sub, map_mul, map_sub, map_one, ← exp_conj, map_mul, conj_I, conj_ofReal,
        ofReal_neg]
      ring_nf
    rwa [e, RCLike.norm_conj, neg_sq] at h
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (1 - I * t) * exp (I * t) - 1)
      (t * exp (I * t)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => I * (t : ℂ)) I t := by
      simpa using (hasDerivAt_id t).ofReal_comp.const_mul I
    refine (((h1.const_sub 1).mul h1.cexp).sub_const 1).congr_deriv ?_
    linear_combination (-(t : ℂ) * exp (I * t)) * I_sq
  have hc : Continuous fun t : ℝ => (t : ℂ) * exp (I * t) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable 0 θ)
  have h0 : (1 - I * ((0 : ℝ) : ℂ)) * exp (I * ((0 : ℝ) : ℂ)) - 1 = 0 := by simp
  rw [h0, sub_zero] at h
  rw [← h]
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun t => t) hθ
    (ae_of_all _ fun t ht => ?_) (continuous_id.intervalIntegrable _ _)).trans_eq ?_
  · rw [norm_mul, norm_real, norm_exp_I_mul_ofReal, mul_one, Real.norm_of_nonneg ht.1.le]
  · rw [integral_id]
    ring

end PhysicsMath.Mathematics
