module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The differential inequality `n' ≤ 2 k √(n (1 + n))`

A nonnegative function that starts at zero and grows at most at the rate `2 k √(n (1 + n))`
satisfies `√n ≤ sinh ∫ k`. Pure analysis; no physical assumption is used.

## Main results
- `sqrt_le_sinh_integral`
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- If `n ≥ 0`, `n a = 0` and `n' ≤ 2 k √(n (1 + n))`, then `√(n b) ≤ sinh ∫_a^b k`. -/
theorem sqrt_le_sinh_integral {n n' k : ℝ → ℝ} {a b : ℝ} (hn : ∀ t, HasDerivAt n (n' t) t)
    (hk : Continuous k) (hk0 : ∀ t, 0 ≤ k t) (hn0 : ∀ t, 0 ≤ n t)
    (hle : ∀ t, n' t ≤ 2 * k t * √(n t * (1 + n t))) (hab : a ≤ b) (ha : n a = 0) :
    √(n b) ≤ sinh (∫ t in a..b, k t) := by
  set K : ℝ → ℝ := fun x => ∫ t in a..x, k t with hK
  have hKd : ∀ t, HasDerivAt K (k t) t := fun t => (hk.integral_hasStrictDerivAt a t).hasDerivAt
  -- `arsinh √(n + ε) - ∫ k` does not increase
  have key : ∀ ε > 0, arsinh (√(n b + ε)) ≤ arsinh (√ε) + K b := by
    intro ε hε
    have hd : ∀ t, HasDerivAt (fun t => arsinh (√(n t + ε)) - K t)
        ((√(1 + √(n t + ε) ^ 2))⁻¹ * (n' t / (2 * √(n t + ε))) - k t) t := fun t =>
      ((((hn t).add_const ε).sqrt (add_pos_of_nonneg_of_pos (hn0 t) hε).ne').arsinh).sub (hKd t)
    have hanti : Antitone fun t => arsinh (√(n t + ε)) - K t := by
      refine antitone_of_hasDerivAt_nonpos hd fun t => sub_nonpos.2 ?_
      have hm : 0 < n t + ε := add_pos_of_nonneg_of_pos (hn0 t) hε
      rw [sq_sqrt hm.le, inv_mul_eq_div, div_div, div_le_iff₀ (by positivity)]
      refine (hle t).trans ?_
      have h : √(n t * (1 + n t)) ≤ √(n t + ε) * √(1 + (n t + ε)) := by
        rw [← sqrt_mul hm.le]
        exact sqrt_le_sqrt (mul_le_mul (by linarith) (by linarith)
          (add_nonneg zero_le_one (hn0 t)) hm.le)
      refine (mul_le_mul_of_nonneg_left h (mul_nonneg zero_le_two (hk0 t))).trans_eq ?_
      ring
    have h : arsinh (√(n b + ε)) - K b ≤ arsinh (√(n a + ε)) - K a := hanti hab
    have hKa : K a = 0 := intervalIntegral.integral_same
    rw [ha, zero_add, hKa, sub_zero] at h
    linarith
  have hlim : arsinh (√(n b)) ≤ K b := by
    have hc : ∀ m : ℝ, Tendsto (fun ε => arsinh (√(m + ε))) (𝓝[>] 0) (𝓝 (arsinh (√m))) := by
      intro m
      have h : Continuous fun ε => arsinh (√(m + ε)) :=
        continuous_arsinh.comp (continuous_const.add continuous_id).sqrt
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    have h0 := (hc 0).add_const (K b)
    simp only [zero_add, sqrt_zero, arsinh_zero] at h0
    exact le_of_tendsto_of_tendsto (hc (n b)) h0 (eventually_nhdsWithin_of_forall key)
  calc √(n b) = sinh (arsinh (√(n b))) := (sinh_arsinh _).symm
    _ ≤ sinh (K b) := sinh_le_sinh.2 hlim

end PhysicsMath.Mathematics
