module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The phase of a nonvanishing complex function

A differentiable function without zeros is recovered from its logarithmic derivative,
`g b = g a exp ∫ g'/g`. Hence the winding number of a loop is an integer, and there is a
differentiable phase. Pure analysis; no physical assumption is used.

## Main results
- `eq_mul_exp_integral_logDeriv`: `g b = g a exp ∫_a^b g'/g`
- `exists_int_integral_logDeriv`: `∫_a^b g'/g = 2πin` if `g a = g b`
- `exists_hasDerivAt_phase`: `g = |g| exp(iφ)` with `φ' = Im(g'/g)`
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace PhysicsMath.Mathematics

variable {g g' : ℝ → ℂ} {a b : ℝ}

/-- `g b = g a exp(∫_a^b g'/g)` for a function without zeros on `[a, b]`. -/
theorem eq_mul_exp_integral_logDeriv (hab : a ≤ b) (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Icc a b)) (h0 : ∀ t ∈ Icc a b, g t ≠ 0) :
    g b = g a * Complex.exp (∫ t in a..b, g' t / g t) := by
  have hgc : ContinuousOn g (Icc a b) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  set k : ℝ → ℂ := IccExtend hab ((Icc a b).domRestrict fun t => g' t / g t) with hk
  have hkc : Continuous k := ((hg'.div hgc h0).domRestrict).Icc_extend'
  have hke : ∀ t ∈ Icc a b, k t = g' t / g t := fun t ht => by
    rw [hk, IccExtend_of_mem hab _ ht, domRestrict_apply]
  set h : ℝ → ℂ := fun t => g t * Complex.exp (-∫ s in a..t, k s) with hh
  have hd : ∀ t ∈ Icc a b, HasDerivAt h 0 t := by
    intro t ht
    have h1 := (hkc.integral_hasStrictDerivAt a t).hasDerivAt
    refine ((hg t ht).mul h1.neg.cexp).congr_deriv ?_
    rw [Pi.neg_apply, hke t ht]
    have := h0 t ht
    field_simp
    ring
  have hc : h b = h a :=
    constant_of_has_deriv_right_zero (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) b (right_mem_Icc.2 hab)
  have hint : ∫ s in a..b, k s = ∫ s in a..b, g' s / g s :=
    intervalIntegral.integral_congr fun t ht => hke t (by rwa [uIcc_of_le hab] at ht)
  simp only [hh, intervalIntegral.integral_same, neg_zero, Complex.exp_zero, mul_one, hint] at hc
  rw [← hc, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- **The winding number is an integer**: `∫_a^b g'/g = 2πin` for a closed curve `g a = g b` that
avoids zero. -/
theorem exists_int_integral_logDeriv (hab : a ≤ b) (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Icc a b)) (h0 : ∀ t ∈ Icc a b, g t ≠ 0) (hper : g a = g b) :
    ∃ n : ℤ, ∫ t in a..b, g' t / g t = n * (2 * π * Complex.I) := by
  have h := eq_mul_exp_integral_logDeriv hab hg hg' h0
  rw [← hper, eq_comm, mul_eq_left₀ (h0 a (left_mem_Icc.2 hab))] at h
  exact Complex.exp_eq_one_iff.1 h

/-- A function without zeros with a continuous derivative has a differentiable phase. -/
theorem exists_hasDerivAt_phase (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g')
    (h0 : ∀ t, g t ≠ 0) :
    ∃ φ : ℝ → ℝ, (∀ t, HasDerivAt φ (g' t / g t).im t) ∧
      ∀ t, g t = ‖g t‖ * Complex.exp (φ t * Complex.I) := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have hq : Continuous fun t => g' t / g t := hg'.div hgc h0
  have him : Continuous fun t => (g' t / g t).im := Complex.continuous_im.comp hq
  set φ : ℝ → ℝ := fun t => Complex.arg (g 0) + ∫ s in (0 : ℝ)..t, (g' s / g s).im with hφ
  refine ⟨φ, fun t => ?_, fun t => ?_⟩
  · exact (him.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _
  set z : ℂ := ∫ s in (0 : ℝ)..t, g' s / g s with hz
  have hgz : g t = g 0 * Complex.exp z := by
    rcases le_total 0 t with ht | ht
    · exact eq_mul_exp_integral_logDeriv ht (fun s _ => hg s) hg'.continuousOn fun s _ => h0 s
    · have h := eq_mul_exp_integral_logDeriv ht (fun s _ => hg s) hg'.continuousOn fun s _ => h0 s
      have hs : z = -∫ s in t..0, g' s / g s := by rw [hz, intervalIntegral.integral_symm]
      conv_rhs => rw [h]
      rw [mul_assoc, ← Complex.exp_add, hs, add_neg_cancel, Complex.exp_zero, mul_one]
  have hzim : z.im = ∫ s in (0 : ℝ)..t, (g' s / g s).im := by
    have h := Complex.imCLM.intervalIntegral_comp_comm (μ := volume) (a := 0) (b := t)
      (f := fun s => g' s / g s) (hq.intervalIntegrable 0 t)
    simp only [Complex.imCLM_apply] at h
    rw [hz, h]
  have hpolar : g t = (‖g 0‖ * Real.exp z.re : ℝ) * Complex.exp (φ t * Complex.I) := by
    have hzz : Complex.exp z = Real.exp z.re * Complex.exp (z.im * Complex.I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
    have hφt : φ t = Complex.arg (g 0) + z.im := by rw [hzim]
    rw [hgz, hzz, hφt]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (g 0)]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  have hn : ‖g t‖ = ‖g 0‖ * Real.exp z.re := by
    conv_lhs => rw [hpolar]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
  rw [hn]
  exact hpolar

end PhysicsMath.Mathematics
