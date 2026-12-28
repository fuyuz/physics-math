module

public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The derivative of a unit vector

For a differentiable family of unit vectors `n s` in a complex inner product space, `⟨n, n'⟩` is
purely imaginary. Pure mathematics; no physical assumption is used.

## Main results
- `re_inner_deriv_eq_zero`: `Re ⟨n, n'⟩ = 0`
- `inner_deriv_eq_mul_I`: `⟨n, n'⟩ = i Im ⟨n, n'⟩`
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `⟨n, n'⟩` is purely imaginary for unit vectors. -/
theorem re_inner_deriv_eq_zero {n : ℝ → H} (hn : ∀ s, ‖n s‖ = 1) {s : ℝ}
    (hd : DifferentiableAt ℝ n s) : (⟪n s, deriv n s⟫_ℂ).re = 0 := by
  have h1 := hd.hasDerivAt.inner ℂ hd.hasDerivAt
  have h2 : (fun u => ⟪n u, n u⟫_ℂ) = fun _ => 1 := funext fun u => by
    rw [inner_self_eq_norm_sq_to_K, hn]
    norm_num
  rw [h2] at h1
  have h3 := congrArg Complex.re (h1.unique (hasDerivAt_const s (1 : ℂ)))
  rw [Complex.add_re, Complex.zero_re] at h3
  have h4 : (⟪deriv n s, n s⟫_ℂ).re = (⟪n s, deriv n s⟫_ℂ).re :=
    inner_re_symm (𝕜 := ℂ) _ _
  linarith

/-- `⟨n, n'⟩ = i Im ⟨n, n'⟩`. -/
theorem inner_deriv_eq_mul_I {n : ℝ → H} (hn : ∀ s, ‖n s‖ = 1) {s : ℝ}
    (hd : DifferentiableAt ℝ n s) :
    ⟪n s, deriv n s⟫_ℂ = (⟪n s, deriv n s⟫_ℂ).im * Complex.I := by
  conv_lhs => rw [← Complex.re_add_im ⟪n s, deriv n s⟫_ℂ]
  rw [re_inner_deriv_eq_zero hn hd, Complex.ofReal_zero, zero_add]

end PhysicsMath.Mathematics
