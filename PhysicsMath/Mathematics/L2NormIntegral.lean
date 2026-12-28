module

public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The square of the `L²` norm as an integral

## Main results
- `norm_sq_eq_integral_norm_sq`: `‖F‖² = ∫ ‖u‖²` if `F = u` almost everywhere
-/

@[expose] public section

open MeasureTheory

namespace PhysicsMath.Mathematics

/-- The square of the `L²` norm of a complex function is the integral of the square of the absolute
value of any representative. -/
theorem norm_sq_eq_integral_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F : Lp ℂ 2 μ) {u : α → ℂ} (h : F =ᵐ[μ] u) : ‖F‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  have h1 := L2.inner_def (𝕜 := ℂ) F F
  rw [inner_self_eq_norm_sq_to_K] at h1
  simp_rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at h1
  rw [integral_ofReal] at h1
  refine (RCLike.ofReal_injective h1).trans (integral_congr_ae ?_)
  filter_upwards [h] with x hx
  rw [hx]

end PhysicsMath.Mathematics
