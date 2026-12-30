module

public import Mathlib.Analysis.Complex.Basic

/-!
# Bounds for `(z - x)⁻¹` with `z` off the real axis

For `Im z ≠ 0` and real `x` the difference `z - x` does not vanish, and `|(z - x)⁻¹| ≤ 1/|Im z|`.
Pure mathematics; no physical assumption is used.

## Main results
- `sub_ofReal_ne_zero_of_im_ne_zero`
- `norm_inv_sub_ofReal_le`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

variable {z : ℂ}

theorem sub_ofReal_ne_zero_of_im_ne_zero (hz : z.im ≠ 0) (x : ℝ) : z - (x : ℂ) ≠ 0 :=
  fun h => by
    apply hz
    have := congrArg Complex.im h
    simpa using this

theorem norm_inv_sub_ofReal_le (hz : z.im ≠ 0) (x : ℝ) : ‖(z - (x : ℂ))⁻¹‖ ≤ |z.im|⁻¹ := by
  rw [norm_inv]
  have h : |z.im| ≤ ‖z - (x : ℂ)‖ := by
    simpa using Complex.abs_im_le_norm (z - (x : ℂ))
  exact inv_anti₀ (abs_pos.2 hz) h

end PhysicsMath.Mathematics
