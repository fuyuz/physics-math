module

public import Mathlib.Analysis.Calculus.MeanValue

/-!
# A bounded second derivative controls the slope

Pure analysis; no physical assumption is used.

## Main results
- `norm_deriv_sub_slope_le`: `‖f'(0) - (f(L) - f(0))/L‖ ≤ K L` if `‖f''‖ ≤ K` on `[0, L]`
-/

@[expose] public section

open Set

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' f'' : ℝ → E} {K L : ℝ}

/-- If `‖f''‖ ≤ K` on `[0, L]`, the derivative at `0` differs from the difference quotient by at
most `K L`. -/
theorem norm_deriv_sub_slope_le (hL : 0 < L) (h1 : ∀ t ∈ Icc 0 L, HasDerivAt f (f' t) t)
    (h2 : ∀ t ∈ Icc 0 L, HasDerivAt f' (f'' t) t) (hK : ∀ t ∈ Icc 0 L, ‖f'' t‖ ≤ K) :
    ‖f' 0 - L⁻¹ • (f L - f 0)‖ ≤ K * L := by
  have h0 : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.2 hL.le
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 h0)
  have hf' : ∀ t ∈ Icc 0 L, ‖f' t - f' 0‖ ≤ K * L := by
    intro t ht
    have h := (convex_Icc 0 L).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (h2 s hs).hasDerivWithinAt) hK h0 ht
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hK0)
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2
  have hg : ∀ t ∈ Icc 0 L, HasDerivWithinAt (fun s => f s - s • f' 0) (f' t - f' 0) (Icc 0 L) t :=
    fun t ht => by
      have h := (h1 t ht).sub ((hasDerivAt_id t).smul_const (f' 0))
      rw [one_smul] at h
      exact h.hasDerivWithinAt
  have h := (convex_Icc 0 L).norm_image_sub_le_of_norm_hasDerivWithin_le hg hf' h0
    (right_mem_Icc.2 hL.le)
  rw [zero_smul, sub_zero, sub_zero, Real.norm_eq_abs, abs_of_pos hL] at h
  have he : f' 0 - L⁻¹ • (f L - f 0) = -(L⁻¹ • (f L - L • f' 0 - f 0)) := by
    rw [smul_sub, smul_sub, smul_sub, inv_smul_smul₀ hL.ne']
    abel
  rw [he, norm_neg, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hL, inv_mul_le_iff₀ hL,
    mul_comm L]
  exact h

end PhysicsMath.Mathematics
