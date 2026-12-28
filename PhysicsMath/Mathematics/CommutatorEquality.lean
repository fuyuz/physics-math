module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The equality case of the commutator bound

If `⟨u, v⟩ - ⟨v, u⟩ = iħ` with `ħ > 0`, then `‖u‖ ‖v‖ ≥ ħ/2` by the inequality of Cauchy and
Schwarz. Equality holds only if `v = i (ħ/(2‖u‖²)) u`. Pure mathematics.
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Equality in `‖u‖ ‖v‖ ≥ |⟨u,v⟩ - ⟨v,u⟩|/2`** forces `v` to be an imaginary multiple of
`u`, and `u ≠ 0`. -/
theorem eq_I_mul_smul_of_norm_sq_mul_eq {u v : E} {ħ : ℝ} (hħ : 0 < ħ)
    (hcomm : ⟪u, v⟫_ℂ - ⟪v, u⟫_ℂ = Complex.I * ħ) (h : ‖u‖ ^ 2 * ‖v‖ ^ 2 = (ħ / 2) ^ 2) :
    0 < ‖u‖ ^ 2 ∧ v = (Complex.I * (ħ / (2 * ‖u‖ ^ 2) : ℝ)) • u := by
  have him : (⟪u, v⟫_ℂ).im = ħ / 2 := by
    have h1 := congrArg Complex.im hcomm
    rw [← inner_conj_symm v u, Complex.sub_im, Complex.conj_im, Complex.I_mul_im,
      Complex.ofReal_re] at h1
    linarith
  have hre : (⟪u, v⟫_ℂ).re = 0 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) u v) 2
    rw [mul_pow, h, Complex.sq_norm, Complex.normSq_apply, him] at h1
    have h2 : (⟪u, v⟫_ℂ).re * (⟪u, v⟫_ℂ).re = 0 :=
      le_antisymm (by linarith) (mul_self_nonneg _)
    exact mul_self_eq_zero.mp h2
  have hinner : ⟪v, u⟫_ℂ = -(Complex.I * (ħ / 2 : ℝ)) := by
    rw [← inner_conj_symm]
    refine Complex.ext ?_ ?_
    · rw [Complex.conj_re, hre, Complex.neg_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero,
        neg_zero]
    · rw [Complex.conj_im, him, Complex.neg_im, Complex.I_mul_im, Complex.ofReal_re]
  have hu0 : 0 < ‖u‖ ^ 2 := by
    refine lt_of_le_of_ne (sq_nonneg _) fun h0 => ?_
    rw [← h0, zero_mul] at h
    exact (pow_pos (half_pos hħ) 2).ne h
  refine ⟨hu0, sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp ?_))⟩
  set lam := ħ / (2 * ‖u‖ ^ 2) with hlam
  have h1 : (⟪v, (Complex.I * lam) • u⟫_ℂ).re = lam * (ħ / 2) := by
    have : Complex.I * lam * -(Complex.I * (ħ / 2 : ℝ)) = ((lam * (ħ / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul]
      linear_combination (-(lam : ℂ) * (ħ / 2 : ℝ)) * Complex.I_sq
    rw [inner_smul_right, hinner, this, Complex.ofReal_re]
  have h2 : ‖v‖ ^ 2 = (ħ / 2) ^ 2 / ‖u‖ ^ 2 := by
    rw [eq_div_iff hu0.ne', mul_comm, h]
  rw [@norm_sub_sq ℂ, RCLike.re_eq_complex_re, h1, h2, norm_smul, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, hlam]
  field_simp
  ring

end PhysicsMath.Mathematics
