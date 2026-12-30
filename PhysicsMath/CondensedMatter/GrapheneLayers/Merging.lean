module

public import Mathlib.Analysis.Complex.Exponential
public import PhysicsMath.CondensedMatter.GrapheneLayers.Strain

/-!
# The energy at the merging of the two Dirac points

At `t₁ = t₂ + t₃` the two Dirac points of strained graphene have merged at `(θ₁, θ₂) = (π, π)`.
Near this point

`f(π + q₁, π + q₂) = -i (t₂q₁ + t₃q₂) + (t₂q₁² + t₃q₂²)/2 + O(|q|³)`,

so the energy `‖f‖` grows **linearly** in the direction of `t₂q₁ + t₃q₂` and **quadratically** in
the direction `q = s (t₃, -t₂)`, where `‖f‖ = t₂t₃(t₂+t₃) s²/2 + O(s³)`.

## Physical assumptions
Those of `Strain.lean`.

## Main results
- `norm_strainedFactor_merged_sub_le`: the expansion with an explicit error bound
- `abs_norm_strainedFactor_merged_sub_le`: the energy
- `abs_norm_strainedFactor_quadratic_sub_le`: the direction in which it is quadratic

## References
- Y. Hasegawa, R. Konno, H. Nakano, M. Kohmoto, *Zero modes of tight-binding electrons on the
  honeycomb lattice*, Phys. Rev. B **74**, 033413 (2006)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.GrapheneLayers

open Complex
open scoped Real

/-- `e^{iq} = 1 + iq - q²/2` up to `2|q|³/9`. -/
private theorem norm_exp_mul_I_sub_le {q : ℝ} (hq : |q| ≤ 1) :
    ‖exp (q * I) - (1 + q * I - (q : ℂ) ^ 2 / 2)‖ ≤ 2 / 9 * |q| ^ 3 := by
  have n : ‖(q : ℂ) * I‖ = |q| := by rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  have h := Complex.exp_bound (x := q * I) (n := 3) (by rwa [n]) (by norm_num)
  have e : ∑ m ∈ Finset.range 3, ((q : ℂ) * I) ^ m / (m.factorial : ℂ)
      = 1 + q * I - (q : ℂ) ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      mul_pow, I_sq]
    push_cast
    ring
  rw [e, n] at h
  refine h.trans_eq ?_
  norm_num [Nat.factorial]
  ring

/-- **The expansion at the merging point.** -/
theorem norm_strainedFactor_merged_sub_le (t₂ t₃ : ℝ) {q₁ q₂ : ℝ} (h₁ : |q₁| ≤ 1)
    (h₂ : |q₂| ≤ 1) :
    ‖strainedFactor (t₂ + t₃) t₂ t₃ (π + q₁) (π + q₂)
        - (((t₂ * q₁ ^ 2 + t₃ * q₂ ^ 2) / 2 : ℝ) - ((t₂ * q₁ + t₃ * q₂ : ℝ) : ℂ) * I)‖
      ≤ 2 / 9 * (|t₂| * |q₁| ^ 3 + |t₃| * |q₂| ^ 3) := by
  have shift : ∀ q : ℝ, exp (((π + q : ℝ) : ℂ) * I) = -exp (q * I) := fun q => by
    rw [ofReal_add, add_mul, Complex.exp_add, exp_pi_mul_I, neg_one_mul]
  have e : strainedFactor (t₂ + t₃) t₂ t₃ (π + q₁) (π + q₂)
        - (((t₂ * q₁ ^ 2 + t₃ * q₂ ^ 2) / 2 : ℝ) - ((t₂ * q₁ + t₃ * q₂ : ℝ) : ℂ) * I)
      = -((t₂ : ℂ) * (exp (q₁ * I) - (1 + q₁ * I - (q₁ : ℂ) ^ 2 / 2))
        + (t₃ : ℂ) * (exp (q₂ * I) - (1 + q₂ * I - (q₂ : ℂ) ^ 2 / 2))) := by
    rw [strainedFactor, shift, shift]
    push_cast
    ring
  rw [e, norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (norm_exp_mul_I_sub_le h₁) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (norm_exp_mul_I_sub_le h₂) (abs_nonneg _))).trans_eq ?_
  ring

/-- **The energy at the merging point**: linear in `t₂q₁ + t₃q₂` and quadratic in the direction in
which this vanishes. -/
theorem abs_norm_strainedFactor_merged_sub_le (t₂ t₃ : ℝ) {q₁ q₂ : ℝ} (h₁ : |q₁| ≤ 1)
    (h₂ : |q₂| ≤ 1) :
    |‖strainedFactor (t₂ + t₃) t₂ t₃ (π + q₁) (π + q₂)‖
        - √((t₂ * q₁ + t₃ * q₂) ^ 2 + ((t₂ * q₁ ^ 2 + t₃ * q₂ ^ 2) / 2) ^ 2)|
      ≤ 2 / 9 * (|t₂| * |q₁| ^ 3 + |t₃| * |q₂| ^ 3) := by
  have n : ‖(((t₂ * q₁ ^ 2 + t₃ * q₂ ^ 2) / 2 : ℝ) : ℂ)
        - ((t₂ * q₁ + t₃ * q₂ : ℝ) : ℂ) * I‖
      = √((t₂ * q₁ + t₃ * q₂) ^ 2 + ((t₂ * q₁ ^ 2 + t₃ * q₂ ^ 2) / 2) ^ 2) := by
    rw [sub_eq_add_neg, ← neg_mul, ← ofReal_neg, norm_add_mul_I, neg_sq, add_comm]
  rw [← n]
  exact (abs_norm_sub_norm_le _ _).trans (norm_strainedFactor_merged_sub_le t₂ t₃ h₁ h₂)

/-- **The quadratic direction** `q = s (t₃, -t₂)`: the energy is `t₂t₃(t₂+t₃) s²/2`. -/
theorem abs_norm_strainedFactor_quadratic_sub_le {t₂ t₃ s : ℝ} (ht₂ : 0 ≤ t₂) (ht₃ : 0 ≤ t₃)
    (h₁ : |s * t₃| ≤ 1) (h₂ : |s * t₂| ≤ 1) :
    |‖strainedFactor (t₂ + t₃) t₂ t₃ (π + s * t₃) (π - s * t₂)‖
        - t₂ * t₃ * (t₂ + t₃) * s ^ 2 / 2|
      ≤ 2 / 9 * (t₂ * |s * t₃| ^ 3 + t₃ * |s * t₂| ^ 3) := by
  have h := abs_norm_strainedFactor_merged_sub_le t₂ t₃ h₁ (q₂ := -(s * t₂)) (by rwa [abs_neg])
  have e : √((t₂ * (s * t₃) + t₃ * -(s * t₂)) ^ 2
        + ((t₂ * (s * t₃) ^ 2 + t₃ * (-(s * t₂)) ^ 2) / 2) ^ 2)
      = t₂ * t₃ * (t₂ + t₃) * s ^ 2 / 2 := by
    have zero : t₂ * (s * t₃) + t₃ * -(s * t₂) = 0 := by ring
    have quad : (t₂ * (s * t₃) ^ 2 + t₃ * (-(s * t₂)) ^ 2) / 2
        = t₂ * t₃ * (t₂ + t₃) * s ^ 2 / 2 := by ring
    rw [zero, quad, zero_pow two_ne_zero, zero_add]
    exact Real.sqrt_sq (by positivity)
  rwa [e, ← sub_eq_add_neg, abs_neg, abs_of_nonneg ht₂, abs_of_nonneg ht₃] at h

end PhysicsMath.CondensedMatter.GrapheneLayers
