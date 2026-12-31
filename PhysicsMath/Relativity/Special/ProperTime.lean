module

public import PhysicsMath.Relativity.Special.PoincareTransformation
public import PhysicsMath.SpaceTime.Minkowski.Inequalities

/-!
# Proper time along uniformly moving worldlines

A clock in uniform motion from the event `x` to the event `y` shows the elapsed time
`τ = √((y - x) · (y - x))/c`. That this is what a clock measures is the definition of `properTime`:
it agrees with the time difference in the frame in which the clock is at rest.

## Main definitions
- `properTime`: the time shown by a uniformly moving clock between two events

## Main results
- `properTime_at_rest`: for a clock at rest it is the coordinate time
- `properTime_uniform`: for a clock with velocity `w`, `τ = √(1 - |w|²/c²) Δt`
- `IsInertialFrameChange.properTime_eq`: proper time is the same in all inertial frames

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §3
-/

@[expose] public section

namespace PhysicsMath.Relativity.Special

open PhysicsMath.SpaceTime.Minkowski

/-- The proper time of a clock moving uniformly from the event `x` to the event `y`. It is meant for
a timelike, future-directed separation `y - x`. -/
noncomputable def properTime (c : ℝ) (x y : FourVector) : ℝ :=
  √(minkowski (y - x) (y - x)) / c

/-- For a clock at rest (the two events happen at the same place) the proper time is the
difference of the times, `Δx⁰/c`. -/
theorem properTime_at_rest (c : ℝ) {x y : FourVector} (h1 : x 1 = y 1) (h2 : x 2 = y 2)
    (h3 : x 3 = y 3) (later : x 0 ≤ y 0) : properTime c x y = (y 0 - x 0) / c := by
  have h : minkowski (y - x) (y - x) = (y 0 - x 0) ^ 2 := by
    rw [minkowski_apply]
    simp only [Pi.sub_apply, h1, h2, h3]
    ring
  rw [properTime, h, Real.sqrt_sq (sub_nonneg.2 later)]

/-- A clock moving with the constant velocity `(w₁, w₂, w₃)` for the coordinate time `T` shows the
time `T √(1 - |w|²/c²)`. For `|w| > c` both sides are zero and mean nothing. -/
theorem properTime_uniform {c T : ℝ} (hc : 0 < c) (hT : 0 ≤ T) (x : FourVector) (w₁ w₂ w₃ : ℝ) :
    properTime c x (x + T • ![c, w₁, w₂, w₃])
      = T * √(1 - (w₁ ^ 2 + w₂ ^ 2 + w₃ ^ 2) / c ^ 2) := by
  have h : minkowski (T • ![c, w₁, w₂, w₃]) (T • ![c, w₁, w₂, w₃])
      = (T * c) ^ 2 * (1 - (w₁ ^ 2 + w₂ ^ 2 + w₃ ^ 2) / c ^ 2) := by
    rw [minkowski_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
    field_simp
    ring
  rw [properTime, add_sub_cancel_left, h, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (mul_nonneg hT hc.le)]
  field_simp

/-- Proper time does not depend on the inertial frame. -/
theorem IsInertialFrameChange.properTime_eq {f : FourVector → FourVector}
    (hf : IsInertialFrameChange f) (c : ℝ) (x y : FourVector) :
    properTime c (f x) (f y) = properTime c x y := by
  rw [properTime, properTime, hf y x]

end PhysicsMath.Relativity.Special
