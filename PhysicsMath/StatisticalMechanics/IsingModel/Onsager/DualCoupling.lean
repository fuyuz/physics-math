module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The dual coupling of Kramers and Wannier

The dual `K*` of a coupling `K > 0` is defined by `tanh K* = e^(-2K)`, here in the form
`K* = ½ log (cosh K / sinh K)`. It satisfies `sinh 2K sinh 2K* = 1`.

## Physical assumptions
None: identities between hyperbolic functions.

## Main results
- `tanh_dualCoupling`: `tanh K* = e^(-2K)`
- `sinh_two_dualCoupling`: `sinh 2K* = 1 / sinh 2K`
- `exp_add_exp_neg_eq_dual`, `exp_sub_exp_neg_eq_dual`:
  `e^K ± e^(-K) = √(2 sinh 2K) e^(±K*)`
- `dualCoupling_dualCoupling`: `K** = K`

## References
- H. A. Kramers, G. H. Wannier, *Statistics of the two-dimensional ferromagnet. Part I*, Phys. Rev.
  **60**, 252 (1941)
-/

@[expose] public section

open Real

namespace PhysicsMath.StatisticalMechanics.IsingModel

/-- The **dual coupling** `K* = ½ log (coth K)`. -/
noncomputable def dualCoupling (K : ℝ) : ℝ := log (cosh K / sinh K) / 2

variable {K : ℝ}

theorem exp_two_mul_dualCoupling (hK : 0 < K) : exp (2 * dualCoupling K) = cosh K / sinh K := by
  rw [dualCoupling, mul_div_cancel₀ _ two_ne_zero,
    exp_log (div_pos (cosh_pos K) (sinh_pos_iff.mpr hK))]

theorem dualCoupling_pos (hK : 0 < K) : 0 < dualCoupling K := by
  have hs : 0 < sinh K := sinh_pos_iff.mpr hK
  refine div_pos (log_pos ((one_lt_div hs).mpr ?_)) two_pos
  exact sinh_lt_cosh K

/-- `tanh K* = e^(-2K)`. -/
theorem tanh_dualCoupling (hK : 0 < K) : tanh (dualCoupling K) = exp (-2 * K) := by
  have hs : 0 < sinh K := sinh_pos_iff.mpr hK
  have h := exp_two_mul_dualCoupling hK
  have ht : ∀ x : ℝ, tanh x = (exp (2 * x) - 1) / (exp (2 * x) + 1) := fun x => by
    have h2 : exp (2 * x) = exp x * exp x := by rw [← exp_add, two_mul]
    rw [tanh_eq, h2, exp_neg]
    field_simp
  have he : exp (-2 * K) = (cosh K - sinh K) / (cosh K + sinh K) := by
    rw [cosh_sub_sinh, cosh_add_sinh, neg_mul, two_mul, neg_add, exp_add, exp_neg]
    field_simp
  have hpos : cosh K + sinh K ≠ 0 := (add_pos (cosh_pos K) hs).ne'
  rw [ht, h, he]
  field_simp

theorem sinh_two_dualCoupling (hK : 0 < K) : sinh (2 * dualCoupling K) = (sinh (2 * K))⁻¹ := by
  have hs : sinh K ≠ 0 := (sinh_pos_iff.mpr hK).ne'
  have hc : cosh K ≠ 0 := (cosh_pos K).ne'
  have h := cosh_sq_sub_sinh_sq K
  rw [sinh_eq, exp_neg, exp_two_mul_dualCoupling hK, sinh_two_mul]
  field_simp
  linear_combination h

theorem cosh_two_dualCoupling (hK : 0 < K) :
    cosh (2 * dualCoupling K) = cosh (2 * K) / sinh (2 * K) := by
  have hs : sinh K ≠ 0 := (sinh_pos_iff.mpr hK).ne'
  have hc : cosh K ≠ 0 := (cosh_pos K).ne'
  rw [cosh_eq, exp_neg, exp_two_mul_dualCoupling hK, sinh_two_mul, cosh_two_mul]
  field_simp

private theorem sqrt_two_sinh_mul_exp (hK : 0 < K) :
    √(2 * sinh (2 * K)) * exp (dualCoupling K) = 2 * cosh K := by
  have hs : 0 < sinh K := sinh_pos_iff.mpr hK
  have h2 : 0 ≤ 2 * sinh (2 * K) := by
    have : 0 ≤ sinh (2 * K) := sinh_nonneg_iff.mpr (by positivity)
    positivity
  refine (sq_eq_sq₀ (by positivity) (by positivity [cosh_pos K])).mp ?_
  rw [mul_pow, sq_sqrt h2, ← exp_natCast_mul, Nat.cast_ofNat, exp_two_mul_dualCoupling hK,
    sinh_two_mul]
  field_simp

/-- `e^K + e^(-K) = √(2 sinh 2K) e^(K*)`. -/
theorem exp_add_exp_neg_eq_dual (hK : 0 < K) :
    exp K + exp (-K) = √(2 * sinh (2 * K)) * exp (dualCoupling K) := by
  rw [sqrt_two_sinh_mul_exp hK, cosh_eq]
  ring

/-- `e^K - e^(-K) = √(2 sinh 2K) e^(-K*)`. -/
theorem exp_sub_exp_neg_eq_dual (hK : 0 < K) :
    exp K - exp (-K) = √(2 * sinh (2 * K)) * exp (-dualCoupling K) := by
  have hs : 0 < sinh K := sinh_pos_iff.mpr hK
  have h := sqrt_two_sinh_mul_exp hK
  have he : exp (2 * dualCoupling K) = exp (dualCoupling K) * exp (dualCoupling K) := by
    rw [← exp_add, two_mul]
  have hsinh : exp K - exp (-K) = 2 * sinh K := by
    rw [sinh_eq]
    ring
  have h2 : 2 * cosh K = 2 * sinh K * exp (2 * dualCoupling K) := by
    rw [exp_two_mul_dualCoupling hK]
    field_simp
  rw [hsinh, exp_neg, eq_mul_inv_iff_mul_eq₀ (exp_ne_zero _)]
  refine mul_right_cancel₀ (exp_ne_zero (dualCoupling K)) ?_
  rw [h, h2, he, mul_assoc]

/-- The duality is an involution. -/
theorem dualCoupling_dualCoupling (hK : 0 < K) : dualCoupling (dualCoupling K) = K := by
  have h : sinh (2 * dualCoupling (dualCoupling K)) = sinh (2 * K) := by
    rw [sinh_two_dualCoupling (dualCoupling_pos hK), sinh_two_dualCoupling hK, inv_inv]
  exact mul_left_cancel₀ two_ne_zero (sinh_injective h)

end PhysicsMath.StatisticalMechanics.IsingModel
