module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# An approximate eigenvector evolves almost like an eigenvector for a while

`‖exp(tB) ψ - e^{tz} ψ‖ ≤ t e^{t(‖B‖+‖z‖)} ‖B ψ - z ψ‖`. Pure mathematics; no physical
assumption is used.

## Main results
- `norm_exp_smul_apply_sub_le`
-/

@[expose] public section

open NormedSpace Set

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem norm_exp_smul_le (B : E →L[ℂ] E) {s : ℝ} (hs : 0 ≤ s) :
    ‖exp (s • B)‖ ≤ Real.exp (s * ‖B‖) := by
  have h1 := norm_expSeries_summable' (𝕂 := ℝ) (s • B)
  have h2 : HasSum (fun k : ℕ => (s * ‖B‖) ^ k / k.factorial) (Real.exp (s * ‖B‖)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact expSeries_div_hasSum_exp (s * ‖B‖)
  rw [exp_eq_tsum ℝ]
  refine (norm_tsum_le_tsum_norm h1).trans (hasSum_le (fun k => ?_) h1.hasSum h2)
  rw [norm_smul, norm_inv, RCLike.norm_natCast, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases k.eq_zero_or_pos with rfl | hk
  · rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  · refine (norm_pow_le' _ hk).trans_eq ?_
    rw [norm_smul, Real.norm_of_nonneg hs]

/-- **Duhamel's estimate for an approximate eigenvector.** -/
theorem norm_exp_smul_apply_sub_le (B : E →L[ℂ] E) (z : ℂ) (ψ : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (t • B) ψ - Complex.exp (t * z) • ψ‖
      ≤ t * Real.exp (t * (‖B‖ + ‖z‖)) * ‖B ψ - z • ψ‖ := by
  set f : ℝ → E := fun s => exp ((t - s) • B) (Complex.exp (s * z) • ψ) with hf
  have hd : ∀ s : ℝ, HasDerivAt f
      (-(exp ((t - s) • B) (Complex.exp (s * z) • (B ψ - z • ψ)))) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => exp ((t - s) • B)) (-(exp ((t - s) • B) * B)) s := by
      have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) B (t - s)).scomp s
        ((hasDerivAt_id s).const_sub t)
      rwa [neg_one_smul] at h
    have h2 : HasDerivAt (fun s : ℝ => Complex.exp (s * z) • ψ)
        ((Complex.exp (s * z) * z) • ψ) s := by
      have h : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z s := by
        simpa using (hasDerivAt_id s).ofReal_comp.mul_const z
      exact h.cexp.smul_const ψ
    have h3 := ((ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
      h1).clm_apply h2
    refine h3.congr_deriv ?_
    change -(exp ((t - s) • B) (B (Complex.exp (s * z) • ψ)))
      + exp ((t - s) • B) ((Complex.exp (s * z) * z) • ψ) = _
    rw [← smul_smul, smul_sub, map_sub, map_smul B, neg_sub, add_comm, ← sub_eq_add_neg]
  have hbound : ∀ s ∈ Ico (0 : ℝ) t,
      ‖-(exp ((t - s) • B) (Complex.exp (s * z) • (B ψ - z • ψ)))‖
        ≤ Real.exp (t * (‖B‖ + ‖z‖)) * ‖B ψ - z • ψ‖ := fun s hs => by
    rw [norm_neg]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_smul, Complex.norm_exp, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_right (norm_exp_smul_le B (sub_nonneg.mpr hs.2.le))
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp, mul_add, Complex.re_ofReal_mul]
    refine add_le_add (mul_le_mul_of_nonneg_right (by linarith [hs.1]) (norm_nonneg _)) ?_
    exact (mul_le_mul_of_nonneg_left (Complex.re_le_norm z) hs.1).trans
      (mul_le_mul_of_nonneg_right hs.2.le (norm_nonneg _))
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (fun s _ => (hd s).hasDerivWithinAt)
    hbound t (right_mem_Icc.mpr ht)
  have h0 : exp ((0 : ℝ) • B) = 1 := by
    let : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
    rw [zero_smul, exp_zero]
  simp only [hf, sub_self, h0, sub_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul,
    one_apply_eq_self] at h
  rw [norm_sub_rev]
  exact h.trans_eq (by ring)

end PhysicsMath.Mathematics
