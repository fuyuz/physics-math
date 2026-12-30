module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Functions with zero derivative inside a closed interval

A function that is continuous on `[a, b]` and has zero derivative inside takes the same value at
all points of `[a, b]`, the ends included. Pure mathematics.

## Main results
- `eq_left_of_hasDerivAt_zero`
- `half_sq_sub_eq_of_deriv_deriv`: the first integral `u'²/2 - G(u)` of `u'' = g(u)`, `G' = g`
-/

@[expose] public section

open Set

namespace PhysicsMath.Mathematics

/-- A function that is continuous on `[a, b]` with zero derivative inside is constant there. -/
theorem eq_left_of_hasDerivAt_zero {f : ℝ → ℝ} {a b x : ℝ} (hf : ContinuousOn f (Icc a b))
    (hd : ∀ y ∈ Ioo a b, HasDerivAt f 0 y) (hx : x ∈ Icc a b) : f x = f a := by
  rcases hx.1.eq_or_lt with rfl | hax
  · rfl
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hax
    (hf.mono (Icc_subset_Icc_right hx.2)) fun y hy => hd y ⟨hy.1, hy.2.trans_le hx.2⟩
  rw [eq_comm, div_eq_zero_iff] at hc
  rcases hc with hc | hc
  · exact sub_eq_zero.1 hc
  · exact absurd (sub_eq_zero.1 hc) hax.ne'

/-- **The first integral** of `u'' = g(u)`: with `G' = g` and `v = u'`, `v²/2 - G(u)` is constant
on `[a, b]`. -/
theorem half_sq_sub_eq_of_deriv_deriv {u v g G : ℝ → ℝ} {a b x : ℝ}
    (huc : ContinuousOn u (Icc a b)) (hvc : ContinuousOn v (Icc a b))
    (hu : ∀ y ∈ Ioo a b, HasDerivAt u (v y) y) (hv : ∀ y ∈ Ioo a b, HasDerivAt v (g (u y)) y)
    (hG : ∀ y, HasDerivAt G (g y) y) (hx : x ∈ Icc a b) :
    v x ^ 2 / 2 - G (u x) = v a ^ 2 / 2 - G (u a) := by
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun y => (hG y).continuousAt
  refine eq_left_of_hasDerivAt_zero (f := fun y => v y ^ 2 / 2 - G (u y))
    (((hvc.pow 2).div_const 2).sub (hGc.comp_continuousOn huc)) (fun y hy => ?_) hx
  refine ((((hv y hy).fun_pow 2).div_const 2).fun_sub
    ((hG (u y)).comp y (hu y hy))).congr_deriv ?_
  push_cast
  ring

end PhysicsMath.Mathematics
