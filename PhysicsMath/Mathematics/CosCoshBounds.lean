module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Bounds for cos and cosh

Taylor polynomials of degree ten of `cos` and `cosh` with the error `2|x|¹²/12!`, valid for
`|x| ≤ 6`, and the monotonicity of their product. Pure analysis; no physical assumption is used.

## Main results
- `abs_cos_sub_taylor_le`, `abs_cosh_sub_taylor_le`
- `strictAntiOn_cos_mul_cosh`
-/

@[expose] public section

open Complex Finset

namespace PhysicsMath.Mathematics

/-- `cos x cosh x` decreases strictly on `[0, π]`. -/
theorem strictAntiOn_cos_mul_cosh :
    StrictAntiOn (fun x => Real.cos x * Real.cosh x) (Set.Icc 0 Real.pi) := by
  -- the derivative is `-(sin cosh - cos sinh)`, and this difference increases from `0`
  have hmono : StrictMonoOn (fun x => Real.sin x * Real.cosh x - Real.cos x * Real.sinh x)
      (Set.Icc 0 Real.pi) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) fun x hx => ?_
    rw [interior_Icc] at hx
    have h := ((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cosh x)).sub
      ((Real.hasDerivAt_cos x).mul (Real.hasDerivAt_sinh x))
    have h' : HasDerivAt (fun x => Real.sin x * Real.cosh x - Real.cos x * Real.sinh x)
        (2 * Real.sin x * Real.sinh x) x := h.congr_deriv (by ring)
    rw [h'.deriv]
    exact mul_pos (mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2))
      (Real.sinh_pos_iff.2 hx.1)
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by fun_prop) fun x hx => ?_
  rw [interior_Icc] at hx
  have h' : HasDerivAt (fun x => Real.cos x * Real.cosh x)
      (-Real.sin x * Real.cosh x + Real.cos x * Real.sinh x) x :=
    (Real.hasDerivAt_cos x).mul (Real.hasDerivAt_cosh x)
  rw [h'.deriv]
  have h := hmono (Set.left_mem_Icc.2 Real.pi_pos.le) (Set.Ioo_subset_Icc_self hx) hx.1
  simp only [Real.sin_zero, Real.sinh_zero, zero_mul, mul_zero, sub_zero] at h
  linarith

private theorem norm_exp_sub_sum_le {z : ℂ} (hz : ‖z‖ ≤ 6) :
    ‖exp z - ∑ m ∈ range 12, z ^ m / (m.factorial : ℂ)‖
      ≤ ‖z‖ ^ 12 / (Nat.factorial 12 : ℝ) * 2 :=
  Complex.exp_bound' (by
    rw [div_le_iff₀ (by positivity)]
    norm_num
    linarith)

/-- The Taylor polynomial of `cos` of degree ten. -/
theorem abs_cos_sub_taylor_le {x : ℝ} (hx : |x| ≤ 6) :
    |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800)|
      ≤ |x| ^ 12 / 239500800 := by
  have hn : ‖(x : ℂ) * I‖ = |x| := by
    rw [Complex.norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  have h := (abs_re_le_norm _).trans (norm_exp_sub_sum_le (z := (x : ℂ) * I) (hn.le.trans hx))
  have hsum : (∑ m ∈ range 12, ((x : ℂ) * I) ^ m / (m.factorial : ℂ)).re
      = 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 := by
    simp [sum_range_succ, pow_succ, Nat.factorial]
    ring
  rw [sub_re, exp_ofReal_mul_I_re, hsum, hn] at h
  refine h.trans_eq ?_
  norm_num [Nat.factorial]
  ring

private theorem abs_exp_sub_taylor_le {x : ℝ} (hx : |x| ≤ 6) :
    |Real.exp x - ∑ m ∈ range 12, x ^ m / (m.factorial : ℝ)| ≤ |x| ^ 12 / 239500800 := by
  have hn : ‖(x : ℂ)‖ = |x| := by rw [norm_real, Real.norm_eq_abs]
  have h := (abs_re_le_norm _).trans (norm_exp_sub_sum_le (z := (x : ℂ)) (hn.le.trans hx))
  have hsum : (∑ m ∈ range 12, (x : ℂ) ^ m / (m.factorial : ℂ))
      = ((∑ m ∈ range 12, x ^ m / (m.factorial : ℝ) : ℝ) : ℂ) := by
    refine Eq.trans ?_ (map_sum ofRealHom _ _).symm
    refine sum_congr rfl fun m _ => ?_
    simp
  rw [hsum, sub_re, exp_ofReal_re, ofReal_re, hn] at h
  refine h.trans_eq ?_
  norm_num [Nat.factorial]
  ring

/-- The Taylor polynomial of `cosh` of degree ten. -/
theorem abs_cosh_sub_taylor_le {x : ℝ} (hx : |x| ≤ 6) :
    |Real.cosh x - (1 + x ^ 2 / 2 + x ^ 4 / 24 + x ^ 6 / 720 + x ^ 8 / 40320 + x ^ 10 / 3628800)|
      ≤ |x| ^ 12 / 239500800 := by
  have h1 := abs_le.1 (abs_exp_sub_taylor_le hx)
  have h2 := abs_le.1 (abs_exp_sub_taylor_le (x := -x) (by rwa [abs_neg]))
  rw [abs_neg] at h2
  have hsum : (∑ m ∈ range 12, x ^ m / (m.factorial : ℝ))
      + ∑ m ∈ range 12, (-x) ^ m / (m.factorial : ℝ)
      = 2 * (1 + x ^ 2 / 2 + x ^ 4 / 24 + x ^ 6 / 720 + x ^ 8 / 40320 + x ^ 10 / 3628800) := by
    simp only [sum_range_succ, sum_range_zero]
    norm_num [Nat.factorial]
    ring
  rw [Real.cosh_eq, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end PhysicsMath.Mathematics
