module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Power series with coefficients `a n / n!` where `a` grows at most geometrically

If `|a n| ≤ C K^n`, the series `∑ z^n/n! a n` converges for every real `z` and may be
differentiated term by term: the derivative is the series of the shifted sequence.

## Main results
- `summable_pow_div_factorial_mul`
- `hasDerivAt_tsum_pow_div_factorial_mul`
-/

@[expose] public section

open Nat

namespace PhysicsMath.Mathematics

variable {a : ℕ → ℝ} {C K : ℝ}

private theorem norm_term_le (h : ∀ n, |a n| ≤ C * K ^ n) {x r : ℝ} (hx : |x| ≤ r) (n : ℕ) :
    ‖x ^ n / n ! * a n‖ ≤ C * ((r * |K|) ^ n / n !) := by
  have hr : 0 ≤ r := (abs_nonneg x).trans hx
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (h 0)
  have ha : |a n| ≤ C * |K| ^ n :=
    (h n).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_pow K n).le) hC)
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, mul_pow]
  calc |x| ^ n / n ! * |a n| ≤ r ^ n / n ! * (C * |K| ^ n) := by gcongr
    _ = C * (r ^ n * |K| ^ n / n !) := by ring

/-- The series `∑ z^n/n! a n` converges absolutely. -/
theorem summable_pow_div_factorial_mul (h : ∀ n, |a n| ≤ C * K ^ n) (z : ℝ) :
    Summable fun n => z ^ n / n ! * a n :=
  .of_norm_bounded ((Real.summable_pow_div_factorial (|z| * |K|)).mul_left C)
    (norm_term_le h le_rfl)

/-- **Differentiation term by term**: `d/dz ∑ z^n/n! a n = ∑ z^n/n! a (n+1)`. -/
theorem hasDerivAt_tsum_pow_div_factorial_mul (h : ∀ n, |a n| ≤ C * K ^ n) (z : ℝ) :
    HasDerivAt (fun x => ∑' n, x ^ n / n ! * a n) (∑' n, z ^ n / n ! * a (n + 1)) z := by
  set r := |z| + 1 with hr
  have hz : z ∈ Metric.ball (0 : ℝ) r := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, hr]; exact lt_add_one _
  -- the term of index `0` is constant, so the derivative starts at the index `1`
  have hsplit : (fun x => ∑' n, x ^ n / n ! * a n)
      = fun x => a 0 + ∑' n, x ^ (n + 1) / (n + 1)! * a (n + 1) := by
    funext x
    rw [(summable_pow_div_factorial_mul h x).tsum_eq_zero_add]
    simp
  rw [hsplit]
  refine HasDerivAt.const_add _ ?_
  refine hasDerivAt_tsum_of_isPreconnected
    (u := fun n => C * |K| * ((r * |K|) ^ n / n !)) (t := Metric.ball (0 : ℝ) r)
    (g' := fun n x => x ^ n / n ! * a (n + 1))
    ((Real.summable_pow_div_factorial (r * |K|)).mul_left _) Metric.isOpen_ball
    (convex_ball _ _).isPreconnected (fun n x _ => ?_) (fun n x hx => ?_) hz ?_ hz
  · refine (((hasDerivAt_pow (n + 1) x).div_const _).mul_const _).congr_deriv ?_
    rw [Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast
    field_simp
  · have hx' : |x| ≤ r := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hx; exact hx.le
    have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (h 0)
    have hm : ∀ m, |a (m + 1)| ≤ C * |K| * |K| ^ m := fun m => by
      refine (h (m + 1)).trans ?_
      have : K ^ (m + 1) ≤ |K| ^ (m + 1) := by
        rw [← abs_pow]; exact le_abs_self _
      exact (mul_le_mul_of_nonneg_left this hC).trans_eq (by rw [pow_succ]; ring)
    exact (norm_term_le hm hx' n).trans_eq (by rw [abs_abs])
  · exact ((summable_pow_div_factorial_mul h z).comp_injective (add_left_injective 1))

end PhysicsMath.Mathematics
