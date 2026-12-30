module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Convergence of means from convergence in mean square

## Main results
- `tendsto_sum_mul_of_sum_mul_sq_le`: if the mean square distance from `a` of a function, under
  finitely many weights with total one, tends to zero, then its mean tends to `a`
-/

@[expose] public section

open Finset Filter Real
open scoped Topology

namespace PhysicsMath.Mathematics

/-- If `∑ q (f - a)²` is at most `C/V_k` along a sequence of probability weights and `V_k → ∞`,
then the means `∑ q f` tend to `a`. -/
theorem tendsto_sum_mul_of_sum_mul_sq_le {ι : ℕ → Type*} [∀ k, Fintype (ι k)]
    {q f : ∀ k, ι k → ℝ} (hq : ∀ k i, 0 ≤ q k i) (hq1 : ∀ k, ∑ i, q k i = 1) {a C : ℝ}
    {V : ℕ → ℝ} (hV : Tendsto V atTop atTop)
    (h : ∀ k, ∑ i, q k i * (f k i - a) ^ 2 ≤ C / V k) :
    Tendsto (fun k => ∑ i, q k i * f k i) atTop (𝓝 a) := by
  have hsq : ∀ k, (∑ i, q k i * f k i - a) ^ 2 ≤ C / V k := fun k => by
    have hmean : ∑ i, q k i * f k i - a = ∑ i, q k i * (f k i - a) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hq1, one_mul]
    have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (r := fun i => q k i * (f k i - a)) (f := q k) (g := fun i => q k i * (f k i - a) ^ 2)
      (fun i _ => hq k i) (fun i _ => mul_nonneg (hq k i) (sq_nonneg _))
      (fun i _ => le_of_eq (by ring))
    rw [hq1, one_mul] at hcs
    exact hmean ▸ hcs.trans (h k)
  have habs := (squeeze_zero (fun _ => sq_nonneg _) hsq
    (tendsto_const_nhds.div_atTop hV)).sqrt
  simp only [sqrt_sq_eq_abs, sqrt_zero] at habs
  exact tendsto_sub_nhds_zero_iff.1 ((tendsto_zero_iff_abs_tendsto_zero _).2 habs)

end PhysicsMath.Mathematics
