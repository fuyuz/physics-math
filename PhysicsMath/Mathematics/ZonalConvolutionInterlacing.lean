module

public import PhysicsMath.Mathematics.ZonalConvolutionThree

/-!
# The zeros of convolutions on the sphere of `ℝ³` do not interlace

For `f`, `g` with real zeros at most `-1` one could hope for more than the real zeros of `f ⋆ g`:
that `f ⋆ g` and `(X f) ⋆ g` have interlacing zeros, which means that `((X + x) f) ⋆ g` has only
real zeros for every real `x`. On the sphere of `ℝ³` this is false. For `f = (X + 1)¹⁶`,
`g = (X + 5)²` and `x = -17/20` the convolution is a positive multiple of
`46 (1 + X)² + 298 (1 + X) + 483`, which is positive on the real axis. So real zeros of `f ⋆ g`
(`ZerosLeNegOne.zonalConv_one`) cannot be proved by interlacing in one of the factors. Pure
mathematics; no physical assumption is used.

## Main results
- `exists_not_splits_zonalConv_one`: **the counterexample**
-/

@[expose] public section

open Polynomial Finset

namespace PhysicsMath.Mathematics

/-- The convolution of the counterexample. -/
theorem eval_zonalConv_one_counterexample (t : ℝ) :
    (zonalConv 1 ((X + C (-17 / 20)) * (X + C 1) ^ 16) ((X + C 5) ^ 2)).eval t
      = 65536 / 14535 * (46 * (1 + t) ^ 2 + 298 * (1 + t) + 483) := by
  have h1 : ((X + C (-17 / 20)) * (X + C 1) ^ 16 : ℝ[X])
      = (1 + X) ^ 17 - (37 / 20 : ℝ) • (1 + X) ^ 16 := by
    have h : (C (37 / 20) : ℝ[X]) = 1 - C (-17 / 20) := by rw [← C_1, ← C_sub]; norm_num
    rw [smul_eq_C_mul, h, C_1]
    ring
  have h2 : ((X + C 5) ^ 2 : ℝ[X])
      = (1 + X) ^ 2 + (8 : ℝ) • (1 + X) ^ 1 + (16 : ℝ) • (1 + X) ^ 0 := by
    have h5 : (C 5 : ℝ[X]) = 1 + C 4 := by rw [← C_1, ← C_add]; norm_num
    have h8 : (C 8 : ℝ[X]) = 2 * C 4 := by rw [← C_ofNat, ← C_mul]; norm_num
    have h16 : (C 16 : ℝ[X]) = C 4 ^ 2 := by rw [← C_pow]; norm_num
    rw [smul_eq_C_mul, smul_eq_C_mul, h5, h8, h16]
    ring
  rw [h1, h2]
  simp only [map_add, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    zonalConv_pow_pow, eval_add, eval_sub, eval_smul, eval_finsetSum, eval_mul, eval_C, eval_pow,
    eval_one, eval_X, smul_eq_mul]
  simp only [zonalCoeff, mul_one, risingFactorial_one, risingFactorial_two]
  norm_num [sum_range_succ, Nat.factorial, Nat.choose]
  ring

/-- **The zeros do not interlace**: there are polynomials `f` and `g` with real zeros at most `-1`
and a real number `x` such that `((X + x) f) ⋆ g` has a zero that is not real. -/
theorem exists_not_splits_zonalConv_one : ∃ f g : ℝ[X], ZerosLeNegOne f ∧ ZerosLeNegOne g ∧
    ∃ x : ℝ, ¬(zonalConv 1 ((X + C x) * f) g).Splits := by
  refine ⟨(X + C 1) ^ 16, (X + C 5) ^ 2, (ZerosLeNegOne.X_add_C le_rfl).pow 16,
    (ZerosLeNegOne.X_add_C (by norm_num)).pow 2, -17 / 20, fun h => ?_⟩
  have hd : (zonalConv 1 ((X + C (-17 / 20)) * (X + C 1) ^ 16) ((X + C 5) ^ 2)).degree ≠ 0 := by
    intro h0
    have h1 := eval_zonalConv_one_counterexample (-1)
    have h2 := eval_zonalConv_one_counterexample 0
    rw [eq_C_of_degree_eq_zero h0, eval_C] at h1 h2
    norm_num at h1 h2
    linarith
  obtain ⟨t, ht⟩ := h.exists_eval_eq_zero hd
  rw [eval_zonalConv_one_counterexample] at ht
  nlinarith [sq_nonneg (46 * (1 + t) + 149)]

end PhysicsMath.Mathematics
