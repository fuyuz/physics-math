module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Two bounds for sums with a geometric weight

`∑ (s+1)² q^s ≤ (1+q)/(1-q)³` and `|sin (i θ)| ≤ i |sin θ|`. Pure mathematics; no physical
assumption is used.

## Main results
- `sum_succ_sq_mul_pow_le`, `abs_sin_nat_mul_le`
- `sum_Ico_pow_mul_sin_sq_le`: the tail of `∑ qⁱ sin² (iθ)`
-/

@[expose] public section

open Finset Real

namespace PhysicsMath.Mathematics

/-- The partial sums of `∑ (s+1)² q^s` stay below the sum of the series. -/
theorem sum_succ_sq_mul_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ s ∈ range N, ((s : ℝ) + 1) ^ 2 * q ^ s ≤ (1 + q) / (1 - q) ^ 3 := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have h := ((hasSum_choose_mul_geometric_of_norm_lt_one 2 hq).mul_left 2).sub
    (hasSum_choose_mul_geometric_of_norm_lt_one 1 hq)
  have e : ∀ s : ℕ, 2 * (((s + 2).choose 2 : ℝ) * q ^ s) - ((s + 1).choose 1 : ℝ) * q ^ s
      = ((s : ℝ) + 1) ^ 2 * q ^ s := fun s => by
    rw [Nat.cast_choose_two, Nat.choose_one_right]
    push_cast
    ring
  simp only [e] at h
  have hval : 2 * (1 / (1 - q) ^ (2 + 1)) - 1 / (1 - q) ^ (1 + 1) = (1 + q) / (1 - q) ^ 3 := by
    have : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
    field_simp
    ring
  rw [hval] at h
  exact sum_le_hasSum _ (fun s _ => by positivity) h

theorem abs_sin_nat_mul_le (i : ℕ) (θ : ℝ) : |sin (i * θ)| ≤ i * |sin θ| := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_add_one, add_one_mul (i : ℝ), add_one_mul (i : ℝ), sin_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ih
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)

/-- **The tail of `∑ qⁱ sin² (iθ)`** beyond `i = m` is at most a multiple of `(m+1)² qᵐ` times its
first term, for every length. -/
theorem sum_Ico_pow_mul_sin_sq_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (θ : ℝ) (m n : ℕ) :
    ∑ i ∈ Ico (m + 1) n, q ^ i * sin (i * θ) ^ 2
      ≤ (1 + q) / (1 - q) ^ 3 * ((m + 1) ^ 2 * q ^ m) * (q * sin θ ^ 2) := by
  have hterm : ∀ s : ℕ, q ^ (m + 1 + s) * sin ((m + 1 + s : ℕ) * θ) ^ 2
      ≤ q * sin θ ^ 2 * ((m + 1) ^ 2 * q ^ m) * (((s : ℝ) + 1) ^ 2 * q ^ s) := by
    intro s
    have h1 : sin ((m + 1 + s : ℕ) * θ) ^ 2
        ≤ (((m : ℝ) + 1) * ((s : ℝ) + 1)) ^ 2 * sin θ ^ 2 := by
      rw [← sq_abs, ← sq_abs (sin θ), ← mul_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sin_nat_mul_le _ _).trans ?_) 2
      gcongr
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) s)]
    refine (mul_le_mul_of_nonneg_left h1 (pow_nonneg hq0 _)).trans_eq ?_
    rw [pow_add, pow_add, pow_one]
    ring
  rw [sum_Ico_eq_sum_range]
  refine (sum_le_sum fun s _ => hterm s).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_succ_sq_mul_pow_le hq0 hq1 _) (by positivity)).trans_eq ?_
  ring

end PhysicsMath.Mathematics
