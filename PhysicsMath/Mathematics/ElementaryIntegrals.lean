module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Elementary facts about integrals over intervals

Pure analysis; no physical assumption is used.

## Main results
- `eq_zero_of_integral_eq_zero`: a continuous function with vanishing integrals from `c` vanishes
  at `c`
- `integral_cos_two_pi_int`, `integral_sin_two_pi_int`: the integrals of the Fourier modes over a
  period
- `intervalIntegrable_of_bounded`, `integral_ite_lt`: bounded functions and step functions
- `ae_Ioo_of_uIoc`: almost every point of an interval is an interior point
-/

@[expose] public section

open Real MeasureTheory Set intervalIntegral

namespace PhysicsMath.Mathematics

/-- A continuous function whose integrals from `c` to all `s > c` vanish is zero at `c`. -/
theorem eq_zero_of_integral_eq_zero {f : ℝ → ℝ} (hf : Continuous f) {c : ℝ}
    (h : ∀ s, c < s → ∫ x in c..s, f x = 0) : f c = 0 := by
  have h1 := ((hf.integral_hasStrictDerivAt c c).hasDerivAt).hasDerivWithinAt (s := Ici c)
  have h2 : HasDerivWithinAt (fun s => ∫ x in c..s, f x) 0 (Ici c) c := by
    refine (hasDerivWithinAt_const c (Ici c) (0 : ℝ)).congr (fun s (hs : c ≤ s) => ?_)
      intervalIntegral.integral_same
    rcases hs.eq_or_lt with rfl | hs
    exacts [intervalIntegral.integral_same, h s hs]
  exact (uniqueDiffWithinAt_Ici c).eq_deriv _ h1 h2

/-- `∫₀^L cos (2πjx/L) dx` is `L` for `j = 0` and vanishes for other integers `j`. -/
theorem integral_cos_two_pi_int {L : ℝ} (hL : L ≠ 0) (j : ℤ) :
    ∫ x in (0 : ℝ)..L, cos (2 * π * j / L * x) = if j = 0 then L else 0 := by
  split_ifs with hj
  · simp [hj]
  have hc : 2 * π * j / L ≠ 0 :=
    div_ne_zero (mul_ne_zero (by positivity) (Int.cast_ne_zero.2 hj)) hL
  have h : 2 * π * j / L * L = (2 * j : ℤ) * π := by
    rw [div_mul_cancel₀ _ hL]
    push_cast
    ring
  rw [integral_comp_mul_left (fun y => cos y) hc, integral_cos, mul_zero, h, sin_int_mul_pi,
    sin_zero, sub_self, smul_zero]

/-- `∫₀^L sin (2πjx/L) dx = 0` for every integer `j`. -/
theorem integral_sin_two_pi_int {L : ℝ} (hL : L ≠ 0) (j : ℤ) :
    ∫ x in (0 : ℝ)..L, sin (2 * π * j / L * x) = 0 := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  have hc : 2 * π * j / L ≠ 0 :=
    div_ne_zero (mul_ne_zero (by positivity) (Int.cast_ne_zero.2 hj)) hL
  have h : 2 * π * j / L * L = j * (2 * π) := by
    rw [div_mul_cancel₀ _ hL]
    ring
  rw [integral_comp_mul_left (fun y => sin y) hc, integral_sin, mul_zero, h, cos_int_mul_two_pi,
    cos_zero, sub_self, smul_zero]

/-- A bounded measurable function is integrable on every interval. -/
theorem intervalIntegrable_of_bounded {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (h : ∀ x, ‖f x‖ ≤ C) (a b : ℝ) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_const (c := C)).mono_fun' hf.aestronglyMeasurable (ae_of_all _ h)

/-- A step between two values, as a function of the position of the step, is integrable. -/
theorem intervalIntegrable_ite {p : ℝ → Prop} [DecidablePred p]
    (hp : MeasurableSet {x | p x}) (c d a b : ℝ) :
    IntervalIntegrable (fun x => if p x then c else d) volume a b :=
  intervalIntegrable_of_bounded (Measurable.ite hp measurable_const measurable_const)
    (C := max ‖c‖ ‖d‖) (fun x => by
      split_ifs
      exacts [le_max_left _ _, le_max_right _ _]) a b

/-- The content of `[a, b]` for a step at `p` is given by the position `p` cut off to `[a, b]`. -/
theorem integral_ite_lt {a b : ℝ} (hab : a ≤ b) (ul ur p : ℝ) :
    ∫ x in a..b, (if x < p then ul else ur)
      = ul * (max a (min b p) - a) + ur * (b - max a (min b p)) := by
  set m := max a (min b p) with hm
  have ham : a ≤ m := le_max_left _ _
  have hmb : m ≤ b := max_le hab (min_le_left _ _)
  have hi : ∀ c d : ℝ, IntervalIntegrable (fun x => if x < p then ul else ur) volume c d :=
    intervalIntegrable_ite measurableSet_Iio ul ur
  have h1 : ∫ x in a..m, (if x < p then ul else ur) = ∫ _ in a..m, ul := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume m] with x hx hxm
    rw [uIoc_of_le ham] at hxm
    have hxm' : x < m := lt_of_le_of_ne hxm.2 hx
    have : x < p := by
      rcases lt_max_iff.1 hxm' with h | h
      · exact absurd h (not_lt.2 hxm.1.le)
      · exact h.trans_le (min_le_right _ _)
    exact ite_eq_left this
  have h2 : ∫ x in m..b, (if x < p then ul else ur) = ∫ _ in m..b, ur := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [uIoc_of_le hmb] at hx
    refine ite_eq_right (not_lt.2 ?_)
    have h3 : min b p < x := lt_of_le_of_lt (le_max_right _ _) hx.1
    rcases min_lt_iff.1 h3 with h | h
    · exact absurd h (not_lt.2 hx.2)
    · exact h.le
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi a m) (hi m b), h1, h2,
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  ring

/-- Almost every point of `(a, b]` lies in `(a, b)`. -/
theorem ae_Ioo_of_uIoc {a b : ℝ} (h : a ≤ b) : ∀ᵐ x : ℝ, x ∈ uIoc a b → x ∈ Ioo a b := by
  filter_upwards [Measure.ae_ne volume b] with x hx hab
  rw [uIoc_of_le h] at hab
  exact ⟨hab.1, lt_of_le_of_ne hab.2 hx⟩

end PhysicsMath.Mathematics
