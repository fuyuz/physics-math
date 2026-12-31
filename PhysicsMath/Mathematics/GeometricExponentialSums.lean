module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Geometric sums of phases

## Main results
- `norm_sum_range_exp`: `|∑_{j<N} e^(2πiδj)| = |sin (πNδ)| / |sin (πδ)|`
- `two_div_pi_mul_le_norm_sum_range_exp`: for `|δ| ≤ 1/(2N)` the modulus is at least `2N/π`
-/

@[expose] public section

open Real

namespace PhysicsMath.Mathematics

/-- `|e^(2πit) - 1| = 2 |sin (πt)|`. -/
theorem norm_exp_two_pi_mul_sub_one (t : ℝ) :
    ‖Complex.exp (2 * π * Complex.I * t) - 1‖ = 2 * |sin (π * t)| := by
  have h : 2 * (π : ℂ) * Complex.I * t = Complex.I * ((2 * π * t : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  congr 3
  ring

/-- **The modulus of a geometric sum of phases.** -/
theorem norm_sum_range_exp {δ : ℝ} (hδ : sin (π * δ) ≠ 0) (N : ℕ) :
    ‖∑ j ∈ Finset.range N, Complex.exp (2 * π * Complex.I * ((j : ℝ) * δ : ℝ))‖
      = |sin (π * (N * δ))| / |sin (π * δ)| := by
  set z := Complex.exp (2 * π * Complex.I * δ) with hz
  have hpow : ∀ j : ℕ, Complex.exp (2 * π * Complex.I * ((j : ℝ) * δ : ℝ)) = z ^ j := fun j => by
    rw [hz, ← Complex.exp_natCast_mul]
    push_cast
    ring_nf
  have h := congrArg norm (geom_sum_mul z N)
  rw [norm_mul, ← hpow N, hz, norm_exp_two_pi_mul_sub_one, norm_exp_two_pi_mul_sub_one] at h
  rw [Finset.sum_congr rfl fun j _ => hpow j, eq_div_iff (abs_ne_zero.mpr hδ)]
  linarith

/-- For `|δ| ≤ 1/(2N)` the phases add up almost coherently: the modulus of their sum is at least
`2N/π`. -/
theorem two_div_pi_mul_le_norm_sum_range_exp {δ : ℝ} {N : ℕ} (hN : 0 < N)
    (hδ : |δ| ≤ 1 / (2 * N)) :
    2 / π * N ≤ ‖∑ j ∈ Finset.range N, Complex.exp (2 * π * Complex.I * ((j : ℝ) * δ : ℝ))‖ := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases eq_or_ne δ 0 with h0 | h0
  · simp only [h0, mul_zero, Complex.ofReal_zero, Complex.exp_zero, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, Complex.norm_natCast]
    refine mul_le_of_le_one_left (Nat.cast_nonneg _) ?_
    rw [div_le_one pi_pos]
    exact two_le_pi
  have hpos : 0 < |δ| := abs_pos.mpr h0
  have hNδ : (N : ℝ) * |δ| ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hδ
    linarith
  have hδ2 : |δ| ≤ 1 / 2 := (le_mul_of_one_le_left (abs_nonneg _) hN').trans hNδ
  have habs : ∀ x : ℝ, |x| ≤ 1 / 2 → |sin (π * x)| = sin (π * |x|) := fun x hx => by
    have h1 : π * |x| = |π * x| := by rw [abs_mul, abs_of_pos pi_pos]
    have h2 : |π * x| ≤ π := by
      rw [← h1]
      nlinarith [pi_pos, abs_nonneg x]
    rw [h1, abs_sin_eq_sin_abs_of_abs_le_pi h2]
  have hs : 0 < sin (π * |δ|) := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hpos)
    (by nlinarith [pi_pos])
  have hδs : |sin (π * δ)| = sin (π * |δ|) := habs δ hδ2
  rw [norm_sum_range_exp (abs_pos.mp (hδs ▸ hs)), hδs,
    habs _ (by rwa [abs_mul, Nat.abs_cast]), abs_mul, Nat.abs_cast, le_div_iff₀ hs]
  have hlo : 2 / π * (π * (N * |δ|)) ≤ sin (π * (N * |δ|)) :=
    mul_le_sin (by positivity) (by nlinarith [pi_pos])
  have hhi : sin (π * |δ|) ≤ π * |δ| := sin_le (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left hhi (by positivity)) (le_trans (le_of_eq ?_) hlo)
  field_simp

end PhysicsMath.Mathematics
