module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.MeanInequalities

/-!
# The logarithm of a sum of exponentials is convex

`x ↦ log ∑_s e^{x_s}` is a convex function of finitely many real numbers (Hölder's inequality).
Pure mathematics; no physical assumption is used.

## Main results
- `convexOn_log_sum_exp`
-/

@[expose] public section

open Real Finset

namespace PhysicsMath.Mathematics

theorem convexOn_log_sum_exp {ι : Type*} [Fintype ι] [Nonempty ι] :
    ConvexOn ℝ Set.univ fun x : ι → ℝ => log (∑ s, exp (x s)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hpos : ∀ z : ι → ℝ, 0 < ∑ s, exp (z s) := fun z =>
    sum_pos (fun _ _ => exp_pos _) univ_nonempty
  set X := ∑ s, exp (x s) with hX
  set Y := ∑ s, exp (y s) with hY
  have hXpos : 0 < X := hpos x
  have hYpos : 0 < Y := hpos y
  have key : ∑ s, exp ((a • x + b • y) s) ≤ exp (a * log X + b * log Y) := by
    have h : ∀ s, exp ((a • x + b • y) s)
        ≤ exp (a * log X + b * log Y) * (a * (exp (x s) / X) + b * (exp (y s) / Y)) := by
      intro s
      have h1 := geom_mean_le_arith_mean2_weighted ha hb
        (div_nonneg (exp_pos (x s)).le hXpos.le) (div_nonneg (exp_pos (y s)).le hYpos.le) hab
      have e : exp ((a • x + b • y) s) = exp (a * log X + b * log Y)
          * ((exp (x s) / X) ^ a * (exp (y s) / Y) ^ b) := by
        rw [rpow_def_of_pos (div_pos (exp_pos _) hXpos),
          rpow_def_of_pos (div_pos (exp_pos _) hYpos), log_div (exp_ne_zero _) hXpos.ne',
          log_div (exp_ne_zero _) hYpos.ne', log_exp, log_exp, ← exp_add, ← exp_add]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        congr 1
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_left h1 (exp_pos _).le
    refine (sum_le_sum fun s _ => h s).trans_eq ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_div, ← sum_div, ← hX, ← hY,
      div_self hXpos.ne', div_self hYpos.ne', mul_one, mul_one, hab, mul_one]
  rw [smul_eq_mul, smul_eq_mul]
  exact (log_le_iff_le_exp (hpos _)).2 key

end PhysicsMath.Mathematics
