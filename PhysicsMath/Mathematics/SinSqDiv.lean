module

public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The function `sin² x / x` on the first quadrant

On `(0, π/2)` the function `sin² x / x` increases and then decreases to `2/π`, the value that it
also has at `x = π/4`. Pure mathematics; no physical assumption is used.

## Main results
- `two_div_pi_le_sin_sq_div`: `sin² x / x ≥ 2/π` for `π/4 ≤ x ≤ π/2`
- `sin_sq_div_le`: `sin² x / x ≤ 2/π` for `0 < x ≤ π/4`
- `min_le_sin_sq_div`: **`sin² x / x ≥ min (2/π, sin² θ / θ)` for `0 < θ ≤ x ≤ π/2`**
-/

@[expose] public section

open Real

namespace PhysicsMath.Mathematics

theorem two_div_pi_le_sin_sq_div {x : ℝ} (h1 : π / 4 ≤ x) (h2 : x ≤ π / 2) :
    2 / π ≤ sin x ^ 2 / x := by
  have h3 := mul_le_sin (by linarith : 0 ≤ 2 * x - π / 2) (by linarith)
  rw [sin_sub_pi_div_two, cos_two_mul'] at h3
  have h4 := sin_sq_add_cos_sq x
  have h5 : 2 / π * (2 * x - π / 2) = 2 * (2 / π * x) - 1 := by
    field_simp
  rw [le_div_iff₀ (by linarith [pi_pos])]
  linarith

/-- `sin² x / x` increases up to `π/4`. -/
theorem sin_sq_div_le_sin_sq_div {θ x : ℝ} (h0 : 0 < θ) (h1 : θ ≤ x) (h2 : x ≤ π / 4) :
    sin θ ^ 2 / θ ≤ sin x ^ 2 / x := by
  have hx := h0.trans_le h1
  have h3 := strictConcaveOn_cos_Icc.concaveOn.2
    (⟨by linarith [pi_pos], by linarith⟩ : 2 * x ∈ Set.Icc (-(π / 2)) (π / 2))
    (⟨by linarith [pi_pos], by linarith [pi_pos]⟩ : (0 : ℝ) ∈ Set.Icc (-(π / 2)) (π / 2))
    (div_pos h0 hx).le (sub_nonneg.2 ((div_le_one hx).2 h1)) (add_sub_cancel _ _)
  have h4 : θ / x * (2 * x) + (1 - θ / x) * 0 = 2 * θ := by
    field_simp
    ring
  simp only [smul_eq_mul] at h3
  rw [h4, cos_zero, cos_two_mul', cos_two_mul'] at h3
  have h5 := sin_sq_add_cos_sq x
  have h6 := sin_sq_add_cos_sq θ
  have h7 : sin θ ^ 2 ≤ θ / x * sin x ^ 2 := by
    have h8 : θ / x * (cos x ^ 2 - sin x ^ 2) = θ / x - 2 * (θ / x * sin x ^ 2) := by
      linear_combination θ / x * h5
    linarith
  rw [div_le_iff₀ h0]
  calc sin θ ^ 2 ≤ θ / x * sin x ^ 2 := h7
    _ = _ := by ring

theorem sin_sq_pi_div_four_div : sin (π / 4) ^ 2 / (π / 4) = 2 / π := by
  rw [sin_pi_div_four, div_pow, sq_sqrt two_pos.le]
  field_simp
  norm_num

theorem sin_sq_div_le {x : ℝ} (h0 : 0 < x) (h1 : x ≤ π / 4) : sin x ^ 2 / x ≤ 2 / π :=
  (sin_sq_div_le_sin_sq_div h0 h1 le_rfl).trans_eq sin_sq_pi_div_four_div

/-- **The least value on an interval that ends at `π/2`.** -/
theorem min_le_sin_sq_div {θ x : ℝ} (h0 : 0 < θ) (h1 : θ ≤ x) (h2 : x ≤ π / 2) :
    min (2 / π) (sin θ ^ 2 / θ) ≤ sin x ^ 2 / x := by
  rcases le_total x (π / 4) with h | h
  · exact (min_le_right _ _).trans (sin_sq_div_le_sin_sq_div h0 h1 h)
  · exact (min_le_left _ _).trans (two_div_pi_le_sin_sq_div h h2)

end PhysicsMath.Mathematics
