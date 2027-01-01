module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.InverseOnOpen

/-!
# Primitives of functions that are continuous on an open interval

## Main results
- `hasDerivAt_integral_of_continuousOn`: `t ↦ ∫ₐᵗ f` has the derivative `f t`
- `mul_sub_le_integral`, `surjective_integral_of_le`: the primitive of a function that is bounded
  below by a positive number takes every value
- `exists_inverse_integral`: the inverse of a primitive of a positive function that takes every
  value
-/

@[expose] public section

open Set Function MeasureTheory intervalIntegral
open scoped Interval

namespace PhysicsMath.Mathematics

/-- The derivative of `t ↦ ∫ₐᵗ f` for a function that is continuous on an open interval around
`a`. -/
theorem hasDerivAt_integral_of_continuousOn {I : Set ℝ} (hI : IsOpen I) (hI' : IsPreconnected I)
    {a : ℝ} (ha : a ∈ I) {f : ℝ → ℝ} (hf : ContinuousOn f I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun t => ∫ u in a..t, f u) (f t) t := by
  have hsub : uIcc a t ⊆ I := hI'.ordConnected.uIcc_subset ha ht
  exact integral_hasDerivAt_right (hf.mono hsub).intervalIntegrable
    (hf.stronglyMeasurableAtFilter hI t ht) (hf.continuousAt (hI.mem_nhds ht))

/-- A function that is at least `c` has the integral `≥ c (b - a)` over `[a, b]`. -/
theorem mul_sub_le_integral {g : ℝ → ℝ} (hg : Continuous g) {c : ℝ} (h : ∀ x, c ≤ g x) {a b : ℝ}
    (hab : a ≤ b) : c * (b - a) ≤ ∫ x in a..b, g x := by
  have := integral_mono_on hab intervalIntegrable_const (hg.intervalIntegrable (μ := volume) a b)
    fun x _ => h x
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this

/-- **The primitive of a function that is bounded below by a positive number takes every
value.** -/
theorem surjective_integral_of_le {g : ℝ → ℝ} (hg : Continuous g) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c ≤ g x) (a : ℝ) : Function.Surjective fun t => ∫ x in a..t, g x := fun l => by
  have hgi : ∀ a b, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable a b
  have hcc : c * (|l| / c) = |l| := mul_div_cancel₀ _ hc.ne'
  have h0 : 0 ≤ |l| / c := div_nonneg (abs_nonneg l) hc.le
  have h1 := mul_sub_le_integral hg h (le_add_of_nonneg_right h0 : a ≤ a + |l| / c)
  have h2 := mul_sub_le_integral hg h (sub_le_self a h0)
  rw [add_sub_cancel_left, hcc] at h1
  rw [sub_sub_cancel, hcc, integral_symm] at h2
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc
    (show a - |l| / c ≤ a + |l| / c by linarith) (continuous_primitive hgi a).continuousOn
    (show l ∈ Icc (∫ x in a..(a - |l| / c), g x) (∫ x in a..(a + |l| / c), g x) from
      ⟨by linarith [neg_abs_le l], (le_abs_self l).trans h1⟩)
  exact ⟨t, ht⟩

/-- **Inverse of a primitive**: if `g > 0` is continuous on an open interval `I` around `a` and
`∫ₐᵗ g`, `t ∈ I`, takes every value, then there is an inverse `τ` for all values, with
`τ' = 1/g(τ)`. -/
theorem exists_inverse_integral {I : Set ℝ} (hI : IsOpen I) (hI' : IsPreconnected I) {a : ℝ}
    (ha : a ∈ I) {g : ℝ → ℝ} (hg : ContinuousOn g I) (hpos : ∀ t ∈ I, 0 < g t)
    (hsurj : ∀ l : ℝ, ∃ t ∈ I, ∫ x in a..t, g x = l) :
    ∃ τ : ℝ → ℝ, (∀ l, τ l ∈ I) ∧ (∀ l, ∫ x in a..τ l, g x = l)
      ∧ (∀ t ∈ I, τ (∫ x in a..t, g x) = t) ∧ (∀ l, HasDerivAt τ (g (τ l))⁻¹ l)
      ∧ StrictMono τ := by
  set lam : ℝ → ℝ := fun t => ∫ x in a..t, g x with hlam
  have hd : ∀ t ∈ I, HasDerivAt lam (g t) t := fun t ht =>
    hasDerivAt_integral_of_continuousOn hI hI' ha hg ht
  have hmono : StrictMonoOn lam I := by
    refine strictMonoOn_of_deriv_pos hI'.ordConnected.convex
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [hI.interior_eq] at ht
    rw [(hd t ht).deriv]
    exact hpos t ht
  have hmem : ∀ l, invFunOn lam I l ∈ I := fun l => invFunOn_mem (hsurj l)
  have heq : ∀ l, lam (invFunOn lam I l) = l := fun l => invFunOn_eq (hsurj l)
  refine ⟨invFunOn lam I, hmem, heq, fun t ht => hmono.injOn.leftInvOn_invFunOn ht,
    fun l => hasDerivAt_invFunOn hI hmono.injOn hd (fun t ht => (hpos t ht).ne') (hsurj l),
    fun x y hxy => (hmono.lt_iff_lt (hmem x) (hmem y)).1 ?_⟩
  rwa [heq, heq]

end PhysicsMath.Mathematics
