module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The average of a rotating phase

The means `(1/N) ∑_{n<N} zⁿ` of the powers of a number `z ≠ 1` of modulus at most one tend to
zero; hence so do the means of `cos nθ` and `sin nθ` for `θ` not a multiple of `2π`. Pure
analysis; no physical assumption is used.

## Main results
- `tendsto_average_pow`, `tendsto_average_cos`, `tendsto_average_sin`
-/

@[expose] public section

open Filter Finset Complex
open scoped Topology

namespace PhysicsMath.Mathematics

/-- The means of the powers of `z ≠ 1`, `‖z‖ ≤ 1`, tend to zero. -/
theorem tendsto_average_pow {z : ℂ} (hz : ‖z‖ ≤ 1) (h1 : z ≠ 1) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, z ^ n) / N) atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun N : ℕ => 2 / ‖z - 1‖ / N) (fun N => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [norm_div, norm_natCast, geom_sum_eq h1, norm_div]
  gcongr
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow, norm_one]
  linarith [pow_le_one₀ (n := N) (norm_nonneg z) hz]

private theorem tendsto_average_exp {θ : ℝ} (h : exp (θ * I) ≠ 1) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, exp ((n * θ : ℝ) * I)) / N) atTop (𝓝 0) := by
  refine (tendsto_average_pow (norm_exp_ofReal_mul_I θ).le h).congr fun N => ?_
  refine congrArg (· / (N : ℂ)) (sum_congr rfl fun n _ => ?_)
  rw [← exp_natCast_mul]
  push_cast
  ring_nf

/-- The means of `cos nθ` tend to zero for `e^{iθ} ≠ 1`. -/
theorem tendsto_average_cos {θ : ℝ} (h : Complex.exp (θ * I) ≠ 1) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, Real.cos (n * θ)) / N) atTop (𝓝 0) := by
  have hr := (continuous_re.tendsto 0).comp (tendsto_average_exp h)
  rw [zero_re] at hr
  refine hr.congr fun N => ?_
  simp only [Function.comp_apply, div_natCast_re, re_sum, exp_ofReal_mul_I_re]

/-- The means of `sin nθ` tend to zero for `e^{iθ} ≠ 1`. -/
theorem tendsto_average_sin {θ : ℝ} (h : Complex.exp (θ * I) ≠ 1) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, Real.sin (n * θ)) / N) atTop (𝓝 0) := by
  have hr := (continuous_im.tendsto 0).comp (tendsto_average_exp h)
  rw [zero_im] at hr
  refine hr.congr fun N => ?_
  simp only [Function.comp_apply, div_natCast_im, im_sum, exp_ofReal_mul_I_im]

end PhysicsMath.Mathematics
