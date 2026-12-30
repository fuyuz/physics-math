module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The double integral of `e^{-c |s - t|}` over a square

The integral `∫₀ᵗ∫₀ᵗ e^{-c|a-b|}`, which gives the mean square of the time integral of a process
with an exponential correlation, and the same with the weights `e^{-k a} e^{-k b}`. Pure
mathematics; no physical assumption is used.

## Main definitions
- `memoryIntegral k c a = ∫₀ᵃ e^{-k b - c (a - b)} db`

## Main results
- `integral_integral_exp_abs_weighted`
- `integral_integral_exp_neg_abs_sub`: `(2/c) (t - (1 - e^{-ct})/c)`
-/

@[expose] public section

open Real MeasureTheory Set intervalIntegral

namespace PhysicsMath.Mathematics

/-- The integral `∫₀ᵃ e^{-k b - c (a - b)} db`. -/
noncomputable def memoryIntegral (k c a : ℝ) : ℝ :=
  ∫ b in 0..a, exp (-k * b - c * (a - b))

theorem hasDerivAt_memoryIntegral (k c a : ℝ) :
    HasDerivAt (memoryIntegral k c) (exp (-k * a) - c * memoryIntegral k c a) a := by
  have e : memoryIntegral k c
      = fun a => exp (-c * a) * ∫ b in 0..a, exp ((c - k) * b) := funext fun a => by
    rw [memoryIntegral, ← intervalIntegral.integral_const_mul]
    refine integral_congr fun b _ => ?_
    rw [← exp_add]
    ring_nf
  have hc : Continuous fun b => exp ((c - k) * b) := by fun_prop
  have h1 : HasDerivAt (fun a => exp (-c * a)) (exp (-c * a) * -c) a := by
    simpa using ((hasDerivAt_id a).const_mul (-c)).exp
  have h2 : exp (-c * a) * exp ((c - k) * a) = exp (-k * a) := by
    rw [← exp_add]
    ring_nf
  rw [e]
  refine (h1.mul (hc.integral_hasStrictDerivAt 0 a).hasDerivAt).congr_deriv ?_
  linear_combination h2

theorem continuous_memoryIntegral (k c : ℝ) : Continuous (memoryIntegral k c) :=
  continuous_iff_continuousAt.2 fun a => (hasDerivAt_memoryIntegral k c a).continuousAt

/-- The inner integral: the square is cut at the diagonal. -/
private theorem integral_exp_abs_weighted_inner {k c t a : ℝ} (hkc : c + k ≠ 0)
    (ha : a ∈ Icc 0 t) :
    ∫ b in 0..t, exp (-k * a) * exp (-k * b) * exp (-c * |a - b|)
      = exp (-k * a) * memoryIntegral k c a
        + (exp (-(2 * k) * a) - exp (-k * t) * exp (-k * a - c * (t - a))) / (c + k) := by
  have hc : Continuous fun b => exp (-k * b) * exp (-c * |a - b|) := by fun_prop
  have h1 : ∫ b in 0..a, exp (-k * b) * exp (-c * |a - b|) = memoryIntegral k c a := by
    refine integral_congr fun b hb => ?_
    rw [uIcc_of_le ha.1] at hb
    rw [abs_of_nonneg (sub_nonneg.2 hb.2), ← exp_add]
    ring_nf
  have h2 : ∫ b in a..t, exp (-k * b) * exp (-c * |a - b|)
      = (exp (-k * a) - exp (c * a - (c + k) * t)) / (c + k) := by
    have hd : ∀ b, HasDerivAt (fun b => -exp (c * a - (c + k) * b) / (c + k))
        (exp (c * a - (c + k) * b)) b := fun b => by
      refine ((((hasDerivAt_id' b).const_mul (c + k)).const_sub (c * a)).exp.neg.div_const
        (c + k)).congr_deriv ?_
      field_simp
    have e : ∫ b in a..t, exp (-k * b) * exp (-c * |a - b|)
        = ∫ b in a..t, exp (c * a - (c + k) * b) := by
      refine integral_congr fun b hb => ?_
      rw [uIcc_of_le ha.2] at hb
      rw [abs_of_nonpos (sub_nonpos.2 hb.1), ← exp_add]
      ring_nf
    rw [e, integral_eq_sub_of_hasDerivAt (fun b _ => hd b)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      show c * a - (c + k) * a = -k * a by ring]
    ring
  simp only [mul_assoc]
  rw [intervalIntegral.integral_const_mul, ← integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a t), h1, h2, mul_add,
    ← mul_div_assoc, mul_sub, ← exp_add, ← exp_add, ← exp_add]
  ring_nf

/-- **The weighted double integral**:
`∫₀ᵗ∫₀ᵗ e^{-ka} e^{-kb} e^{-c|a-b|} = 2/(c+k) (∫₀ᵗ e^{-2ka} - e^{-kt} ∫₀ᵗ e^{-kb - c(t-b)})`. -/
theorem integral_integral_exp_abs_weighted {k c t : ℝ} (hkc : c + k ≠ 0) (ht : 0 ≤ t) :
    ∫ a in 0..t, ∫ b in 0..t, exp (-k * a) * exp (-k * b) * exp (-c * |a - b|)
      = 2 / (c + k) * ((∫ a in 0..t, exp (-(2 * k) * a))
        - exp (-k * t) * memoryIntegral k c t) := by
  set h := memoryIntegral k c with hh
  have hhc : Continuous h := continuous_memoryIntegral k c
  have hi₁ : IntervalIntegrable (fun a => exp (-k * a) * h a) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi₂ : IntervalIntegrable (fun a => exp (-(2 * k) * a)) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi₃ : IntervalIntegrable (fun a => exp (-k * a - c * (t - a))) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hfirst : ∫ a in 0..t, exp (-k * a) * h a
      = ((∫ a in 0..t, exp (-(2 * k) * a)) - exp (-k * t) * h t) / (c + k) := by
    have hd : ∀ a, HasDerivAt (fun a => exp (-k * a) * h a)
        (exp (-(2 * k) * a) - (c + k) * (exp (-k * a) * h a)) a := fun a => by
      have h1 : HasDerivAt (fun a => exp (-k * a)) (exp (-k * a) * -k) a := by
        simpa using ((hasDerivAt_id a).const_mul (-k)).exp
      refine (h1.mul (hasDerivAt_memoryIntegral k c a)).congr_deriv ?_
      have h2 : exp (-k * a) * exp (-k * a) = exp (-(2 * k) * a) := by
        rw [← exp_add]
        ring_nf
      rw [← hh]
      linear_combination h2
    have := integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun a _ => hd a)
      (hi₂.sub (hi₁.const_mul _))
    have h0 : h 0 = 0 := integral_same
    rw [intervalIntegral.integral_sub hi₂ (hi₁.const_mul _), intervalIntegral.integral_const_mul,
      h0, mul_zero, sub_zero] at this
    rw [eq_div_iff hkc]
    linear_combination -this
  have htail : ∫ a in 0..t, exp (-k * a - c * (t - a)) = h t := by
    rw [hh, memoryIntegral]
  rw [integral_congr fun a ha => integral_exp_abs_weighted_inner (t := t) hkc
      (by rwa [uIcc_of_le ht] at ha),
    intervalIntegral.integral_add hi₁ ((hi₂.sub (hi₃.const_mul _)).div_const _),
    intervalIntegral.integral_div, intervalIntegral.integral_sub hi₂ (hi₃.const_mul _),
    intervalIntegral.integral_const_mul, hfirst, htail]
  ring

/-- **The double integral of `e^{-c|a-b|}`**: `(2/c) (t - (1 - e^{-ct})/c)`. -/
theorem integral_integral_exp_neg_abs_sub {c t : ℝ} (hc : c ≠ 0) (ht : 0 ≤ t) :
    ∫ a in 0..t, ∫ b in 0..t, exp (-c * |a - b|) = 2 / c * (t - (1 - exp (-c * t)) / c) := by
  have h := integral_integral_exp_abs_weighted (k := 0) (c := c) (by rwa [add_zero]) ht
  have hm : memoryIntegral 0 c t = (1 - exp (-c * t)) / c := by
    have hd : ∀ b, HasDerivAt (fun b => exp (-c * (t - b)) / c) (exp (-c * (t - b))) b :=
      fun b => by
        refine ((((hasDerivAt_id' b).const_sub t).const_mul (-c)).exp.div_const c).congr_deriv ?_
        field_simp
    have e : memoryIntegral 0 c t = ∫ b in 0..t, exp (-c * (t - b)) := by
      rw [memoryIntegral]
      refine integral_congr fun b _ => ?_
      ring_nf
    rw [e, integral_eq_sub_of_hasDerivAt (fun b _ => hd b)
      (Continuous.intervalIntegrable (by fun_prop) _ _), sub_self, mul_zero, exp_zero, sub_zero,
      sub_div]
  simp only [neg_zero, zero_mul, exp_zero, one_mul, mul_zero, add_zero,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, hm] at h
  exact h

end PhysicsMath.Mathematics
