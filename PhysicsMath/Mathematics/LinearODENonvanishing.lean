module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Solutions of a linear equation have no zeros

A solution of `u' = c u` with a continuous `c` on an open interval that is not zero at one point
is zero nowhere. Pure analysis; no physical assumption is used.

## Main results
- `ne_zero_of_hasDerivAt_mul`
-/

@[expose] public section

open Set
open scoped Topology

namespace PhysicsMath.Mathematics

/-- A solution of `u' = c u` on an open interval that is nonzero somewhere is nonzero
everywhere. -/
theorem ne_zero_of_hasDerivAt_mul {s : Set ℝ} (hs : IsOpen s) (hconv : Convex ℝ s) {c u : ℝ → ℝ}
    (hc : ContinuousOn c s) (hu : ∀ x ∈ s, HasDerivAt u (c x * u x) x) {x₀ x : ℝ} (h₀ : x₀ ∈ s)
    (hx : x ∈ s) (h : u x₀ ≠ 0) : u x ≠ 0 := by
  set F : ℝ → ℝ := fun y => ∫ t in x₀..y, c t with hF
  have hFd : ∀ y ∈ s, HasDerivAt F (c y) y := fun y hy =>
    intervalIntegral.integral_hasDerivAt_right
      (hc.mono (hconv.ordConnected.uIcc_subset h₀ hy)).intervalIntegrable
      (hc.stronglyMeasurableAtFilter hs y hy) (hc.continuousAt (hs.mem_nhds hy))
  have hd : ∀ y ∈ s, HasDerivAt (fun y => u y * Real.exp (-F y)) 0 y := fun y hy =>
    ((hu y hy).mul (hFd y hy).neg.exp).congr_deriv (by ring)
  have e := hs.is_const_of_deriv_eq_zero hconv.isPreconnected
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hd y hy).deriv) hx h₀
  have e0 : F x₀ = 0 := intervalIntegral.integral_same
  rw [e0, neg_zero, Real.exp_zero, mul_one] at e
  exact left_ne_zero_of_mul (e.trans_ne h)

end PhysicsMath.Mathematics
