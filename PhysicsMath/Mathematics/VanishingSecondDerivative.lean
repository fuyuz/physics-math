module

public import PhysicsMath.Mathematics.ConstantOfDerivZero
public import PhysicsMath.Mathematics.ConstantOnClosedInterval

/-!
# A function with vanishing second derivative and vanishing end values

On an interval `[0, h]` a continuous function with `w'' = 0` inside and `w(0) = w(h) = 0`
vanishes. Pure analysis; no physical assumption is used.

## Main results
- `eq_zero_of_deriv_deriv_zero`
-/

@[expose] public section

open Set

namespace PhysicsMath.Mathematics

/-- **The only function with `w'' = 0` that vanishes at both ends is zero.** -/
theorem eq_zero_of_deriv_deriv_zero {w w' : ℝ → ℝ} {h x : ℝ} (hw : ContinuousOn w (Icc 0 h))
    (h1 : ∀ y ∈ Ioo 0 h, HasDerivAt w (w' y) y) (h2 : ∀ y ∈ Ioo 0 h, HasDerivAt w' 0 y)
    (h0 : w 0 = 0) (hh : w h = 0) (hx : x ∈ Icc 0 h) : w x = 0 := by
  rcases (hx.1.trans hx.2).eq_or_lt with rfl | hpos
  · rw [le_antisymm hx.2 hx.1, h0]
  set a := w' (h / 2)
  have hmid : h / 2 ∈ Ioo 0 h := ⟨half_pos hpos, half_lt_self hpos⟩
  have hd : ∀ y ∈ Ioo 0 h, HasDerivAt (fun y => w y - a * y) 0 y := fun y hy => by
    refine ((h1 y hy).sub ((hasDerivAt_id y).const_mul a)).congr_deriv ?_
    rw [eq_of_hasDerivAt_zero isOpen_Ioo isPreconnected_Ioo h2 hy hmid, mul_one, sub_self]
  have hc : ContinuousOn (fun y => w y - a * y) (Icc 0 h) :=
    hw.sub (continuousOn_const.mul continuousOn_id)
  have key : ∀ y ∈ Icc 0 h, w y = a * y := fun y hy => by
    have e := eq_left_of_hasDerivAt_zero hc hd hy
    rw [h0, mul_zero, sub_zero] at e
    exact sub_eq_zero.1 e
  have ha : a = 0 := by
    have e := key h (right_mem_Icc.2 hpos.le)
    rw [hh, eq_comm, mul_eq_zero] at e
    exact e.resolve_right hpos.ne'
  rw [key x hx, ha, zero_mul]

end PhysicsMath.Mathematics
