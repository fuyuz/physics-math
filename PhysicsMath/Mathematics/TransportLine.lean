module

public import Mathlib.Analysis.Calculus.MeanValue
public import PhysicsMath.Mathematics.PlaneDerivatives
public import PhysicsMath.Mathematics.PlaneDerivativesAt

/-!
# The transport equation on a line, and products that vanish to first order

A `C¹` function with `∂_t g + c ∂_x g = 0` depends on `x - ct` only. The second lemma is a product
rule for a factor that is only continuous, next to a factor that vanishes at the point. Pure
analysis; no physical assumption is used.

## Main results
- `eq_of_transport`: `g (t, x) = g (0, x - ct)`
- `hasDerivAt_mul_of_eq_zero`: `(g h)' a = g a h' a` if `h a = 0`
-/

@[expose] public section

open Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- **Transport**: a differentiable solution of `∂_t g + c ∂_x g = 0` is carried along the lines
`x - ct = const`. The point is `(t, x)`. -/
theorem eq_of_transport {g : ℝ × ℝ → ℝ} {c : ℝ} (hg : Differentiable ℝ g)
    (h : ∀ p, fstDeriv g p + c * sndDeriv g p = 0) (t x : ℝ) : g (t, x) = g (0, x - c * t) := by
  have hd : ∀ s, HasDerivAt (fun s => g (s, x - c * t + c * s)) 0 s := fun s => by
    have hγ : HasDerivAt (fun s => (s, x - c * t + c * s)) (1, c) s := by
      have h1 := ((hasDerivAt_id' s).const_mul c).const_add (x - c * t)
      rw [mul_one] at h1
      exact (hasDerivAt_id' s).prodMk h1
    refine ((hg _).hasFDerivAt.comp_hasDerivAt s hγ).congr_deriv ?_
    rw [fderiv_apply_eq_partial, one_mul]
    exact h _
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
    t 0
  simpa using hc

/-- The product rule at a point where the second factor vanishes: the first factor only has to be
continuous there. -/
theorem hasDerivAt_mul_of_eq_zero {g h : ℝ → ℝ} {a h' : ℝ} (hg : ContinuousAt g a)
    (hh : HasDerivAt h h' a) (h0 : h a = 0) : HasDerivAt (fun x => g x * h x) (g a * h') a := by
  rw [hasDerivAt_iff_tendsto_slope] at hh ⊢
  refine ((hg.tendsto.mono_left nhdsWithin_le_nhds).mul hh).congr fun x => ?_
  simp only [slope_def_field, h0, mul_zero, sub_zero, mul_div_assoc]

end PhysicsMath.Mathematics
