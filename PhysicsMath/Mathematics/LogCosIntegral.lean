module

public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The integral of `log (cosh t - cos θ)`

`(2π)⁻¹ ∫ log (cosh t - cos θ) dθ = t - log 2` over a period, for `t ≥ 0`. It follows from the
circle average of `log ‖z - a‖`. Pure mathematics; no physical assumption is used.

## Main results
- `integral_log_cosh_sub_cos`: the value of the integral
- `intervalIntegrable_log_cosh_sub_cos`: the integrand is integrable, also for `t = 0`, where
  it has a singularity
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Real MeasureTheory intervalIntegral

/-- `‖e^(iθ) - e^t‖² = 2 e^t (cosh t - cos θ)`. -/
theorem norm_circleMap_sub_exp_sq (t θ : ℝ) :
    ‖circleMap 0 1 θ - (exp t : ℂ)‖ ^ 2 = 2 * exp t * (cosh t - cos θ) := by
  have h : circleMap 0 1 θ - (exp t : ℂ)
      = ((cos θ - exp t : ℝ) : ℂ) + (sin θ : ℝ) * Complex.I := by
    rw [circleMap_zero, Complex.ofReal_one, one_mul, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Complex.ofReal_sub]
    ring
  have hexp : exp t * exp (-t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [h, Complex.sq_norm, Complex.normSq_add_mul_I, cosh_eq]
  linear_combination sin_sq_add_cos_sq θ - hexp

/-- Away from the points with `cos θ = 1`, the integrand is a logarithm of a distance. -/
private theorem log_cosh_sub_cos_ae (t : ℝ) :
    ∀ᵐ θ : ℝ, log (cosh t - cos θ)
      = 2 * log ‖circleMap 0 1 θ - (exp t : ℂ)‖ - (log 2 + t) := by
  have hc : {θ : ℝ | cos θ = 1}.Countable := by
    refine (Set.countable_range fun n : ℤ => (n : ℝ) * (2 * π)).mono fun θ h => ?_
    exact (cos_eq_one_iff θ).mp h
  filter_upwards [hc.ae_notMem volume] with θ hθ
  have hpos : 0 < cosh t - cos θ :=
    sub_pos.mpr (((cos_le_one θ).lt_of_ne hθ).trans_le (one_le_cosh t))
  have h := congrArg log (norm_circleMap_sub_exp_sq t θ)
  rw [log_pow, log_mul (by positivity) hpos.ne', log_mul two_ne_zero (exp_ne_zero _),
    log_exp, Nat.cast_ofNat] at h
  linear_combination -h

private theorem circleIntegrable_log_norm_sub (a : ℂ) :
    IntervalIntegrable (fun θ => log ‖circleMap 0 1 θ - a‖) volume 0 (2 * π) :=
  MeromorphicOn.circleIntegrable_log_norm (f := fun z => z - a) (c := 0) (R := 1)
    fun _ _ => by fun_prop

theorem intervalIntegrable_log_cosh_sub_cos (t : ℝ) :
    IntervalIntegrable (fun θ => log (cosh t - cos θ)) volume 0 (2 * π) := by
  refine (((circleIntegrable_log_norm_sub (exp t)).const_mul 2).sub
    (intervalIntegrable_const (c := log 2 + t))).congr_ae ?_
  exact ae_restrict_of_ae ((log_cosh_sub_cos_ae t).mono fun _ h => h.symm)

/-- `∫ log (cosh t - cos θ) dθ = 2π (t - log 2)` over a period. -/
theorem integral_log_cosh_sub_cos {t : ℝ} (ht : 0 ≤ t) :
    ∫ θ in (0 : ℝ)..2 * π, log (cosh t - cos θ) = 2 * π * (t - log 2) := by
  have havg : (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, log ‖circleMap 0 1 θ - (exp t : ℂ)‖ = t := by
    have h := circleAverage_log_norm_sub_const_eq_posLog (a := (exp t : ℂ))
    rw [circleAverage, smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg (exp_pos t).le,
      posLog_eq_log ((abs_of_pos (exp_pos t)).symm ▸ one_le_exp ht), log_exp] at h
    exact h
  rw [inv_mul_eq_iff_eq_mul₀ two_pi_pos.ne'] at havg
  rw [integral_congr_ae ((log_cosh_sub_cos_ae t).mono fun _ h _ => h),
    integral_sub ((circleIntegrable_log_norm_sub _).const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, havg, intervalIntegral.integral_const, smul_eq_mul]
  ring

end PhysicsMath.Mathematics
