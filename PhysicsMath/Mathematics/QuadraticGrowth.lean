module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Functions that grow at least quadratically

If the derivative of `U` is strongly monotone, `(dU(x) - dU(y))(x - y) ≥ λ|x - y|²`, then
`U(x) ≥ U(0) + dU(0) x + λ|x|²/2`. For `λ > 0` then `‖x‖ⁿ e^{-U(x)/T}` is integrable for all `n`.
Pure analysis; no physical assumption is used.

## Main results
- `add_fderiv_add_le_of_fderiv_monotone`: the quadratic lower bound
- `integrable_norm_pow_mul_exp_neg`: all moments of `e^{-V}` for `V` with a quadratic lower bound
-/

@[expose] public section

open MeasureTheory Set

namespace PhysicsMath.Mathematics

variable {d : ℕ}

/-- **The quadratic lower bound of a strongly convex function**: if
`λ |x - y|² ≤ (dU(x) - dU(y))(x - y)` for the Euclidean length, then
`U(0) + dU(0) x + λ |x|²/2 ≤ U(x)`. -/
theorem add_fderiv_add_le_of_fderiv_monotone {U : (Fin d → ℝ) → ℝ} {lam : ℝ}
    (hU : Differentiable ℝ U)
    (hm : ∀ x y, lam * ∑ i, (x i - y i) ^ 2 ≤ fderiv ℝ U x (x - y) - fderiv ℝ U y (x - y))
    (x : Fin d → ℝ) : U 0 + fderiv ℝ U 0 x + lam / 2 * ∑ i, x i ^ 2 ≤ U x := by
  set R := ∑ i, x i ^ 2 with hR
  set g : ℝ → ℝ := fun s => U (s • x) - s * fderiv ℝ U 0 x - lam / 2 * R * s ^ 2 with hg
  have hd : ∀ s, HasDerivAt g (fderiv ℝ U (s • x) x - fderiv ℝ U 0 x - lam * R * s) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => U (s • x)) (fderiv ℝ U (s • x) x) s := by
      have h := (hU (s • x)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).smul_const x)
      rw [one_smul] at h
      exact h
    have h := (h1.sub ((hasDerivAt_id s).mul_const (fderiv ℝ U 0 x))).sub
      ((hasDerivAt_pow 2 s).const_mul (lam / 2 * R))
    refine h.congr_deriv ?_
    push_cast
    ring
  have hnonneg : ∀ s ∈ interior (Ici (0 : ℝ)), 0 ≤ deriv g s := by
    intro s hs
    rw [interior_Ici, mem_Ioi] at hs
    rw [(hd s).deriv]
    have h := hm (s • x) 0
    have hsum : ∑ i, ((s • x) i - (0 : Fin d → ℝ) i) ^ 2 = s ^ 2 * R := by
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero, mul_pow, hR, Finset.mul_sum]
    rw [sub_zero, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hsum] at h
    have h' : s * (lam * R * s) ≤ s * (fderiv ℝ U (s • x) x - fderiv ℝ U 0 x) := by
      linear_combination h
    linarith [le_of_mul_le_mul_left h' hs]
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt) hnonneg
  have h := hmono (self_mem_Ici) (mem_Ici.2 zero_le_one) zero_le_one
  simp only [hg, zero_smul, one_smul, zero_mul, one_mul, sub_zero, one_pow, mul_one, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h
  linarith

/-- The Gaussian `e^{-a|x|²}` is integrable in any dimension. -/
theorem integrable_exp_neg_mul_sum_sq {a : ℝ} (ha : 0 < a) :
    Integrable fun x : Fin d → ℝ => Real.exp (-a * ∑ i, x i ^ 2) := by
  have h : Integrable fun x : Fin d → ℝ => ∏ i, Real.exp (-a * x i ^ 2) :=
    Integrable.fintype_prod fun _ => integrable_exp_neg_mul_sq ha
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [Finset.mul_sum, Real.exp_sum]

/-- The square of the supremum norm is at most `∑ xᵢ²`. -/
theorem sq_norm_le_sum_sq (x : Fin d → ℝ) : ‖x‖ ^ 2 ≤ ∑ i, x i ^ 2 := by
  have hR : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h : ‖x‖ ≤ √(∑ i, x i ^ 2) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
      rw [Real.norm_eq_abs]
      exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => x i ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (Real.sq_sqrt hR).le

/-- The supremum norm of `x` to the power `n` is at most `1 + (∑ xᵢ²)ⁿ`. -/
theorem norm_pow_le_one_add_sum_sq_pow (x : Fin d → ℝ) (n : ℕ) :
    ‖x‖ ^ n ≤ 1 + (∑ i, x i ^ 2) ^ n := by
  have hR : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases le_total ‖x‖ 1 with h | h
  · exact (pow_le_one₀ (norm_nonneg _) h).trans (le_add_of_nonneg_right (pow_nonneg hR n))
  · calc ‖x‖ ^ n ≤ (‖x‖ ^ 2) ^ n := by
          rw [← pow_mul]
          exact pow_le_pow_right₀ h (by omega)
      _ ≤ (∑ i, x i ^ 2) ^ n := pow_le_pow_left₀ (sq_nonneg _) (sq_norm_le_sum_sq x) n
      _ ≤ 1 + (∑ i, x i ^ 2) ^ n := le_add_of_nonneg_left zero_le_one

/-- **All moments of `e^{-V}` are finite** if `V` is at least quadratic:
`c + b·x + a |x|² ≤ V(x)` with `a > 0`. -/
theorem integrable_norm_pow_mul_exp_neg {V : (Fin d → ℝ) → ℝ} (hV : Continuous V) {a c : ℝ}
    {b : Fin d → ℝ} (ha : 0 < a)
    (h : ∀ x, c + ∑ i, b i * x i + a * ∑ i, x i ^ 2 ≤ V x) (n : ℕ) :
    Integrable fun x => ‖x‖ ^ n * Real.exp (-V x) := by
  set s := a / 4 with hs
  have hs0 : 0 < s := by positivity
  set C := Real.exp (-c + ∑ i, b i ^ 2 / (2 * a)) with hC
  have hexp : ∀ x, Real.exp (-V x) ≤ C * Real.exp (-(a / 2) * ∑ i, x i ^ 2) := by
    intro x
    rw [hC, ← Real.exp_add, Real.exp_le_exp]
    have h1 : -∑ i, b i * x i ≤ ∑ i, b i ^ 2 / (2 * a) + a / 2 * ∑ i, x i ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h2 : b i ^ 2 / (2 * a) + a / 2 * x i ^ 2 - -(b i * x i)
          = (b i + a * x i) ^ 2 / (2 * a) := by
        field_simp
        ring
      have h3 : 0 ≤ (b i + a * x i) ^ 2 / (2 * a) := by positivity
      linarith
    linarith [h x]
  refine Integrable.mono' ((integrable_exp_neg_mul_sum_sq (d := d) hs0).const_mul
    (C * (1 + n.factorial / s ^ n))) (by fun_prop) (ae_of_all _ fun x => ?_)
  set R := ∑ i, x i ^ 2 with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpow : R ^ n ≤ n.factorial / s ^ n * Real.exp (s * R) := by
    have h1 := Real.pow_div_factorial_le_exp (s * R) (mul_nonneg hs0.le hR0) n
    rw [mul_pow, div_le_iff₀ (by positivity)] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linear_combination h1
  have hnorm : ‖x‖ ^ n ≤ (1 + n.factorial / s ^ n) * Real.exp (s * R) := by
    refine (norm_pow_le_one_add_sum_sq_pow x n).trans ?_
    rw [add_mul, one_mul]
    exact add_le_add (Real.one_le_exp (mul_nonneg hs0.le hR0)) hpow
  rw [Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul hnorm (hexp x) (Real.exp_pos _).le (by positivity)).trans ?_
  have h2 : Real.exp (s * R) * Real.exp (-(a / 2) * R) = Real.exp (-s * R) := by
    rw [← Real.exp_add]
    congr 1
    rw [hs]
    ring
  rw [← h2]
  exact (by ring : _ = _).le

end PhysicsMath.Mathematics
