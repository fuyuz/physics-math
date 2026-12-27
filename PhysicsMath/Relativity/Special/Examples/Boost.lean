module

public import PhysicsMath.Relativity.Special.TimeDilation

/-!
# Example: the boost with `v = 3c/5`

A nontrivial change of inertial frame, showing that the postulate is satisfiable by more than the
identity. Here `γ = 5/4`.

## Main results
- `boostFrame_three_fifths`: `ct' = (5 ct - 3 x)/4`, `x' = (5 x - 3 ct)/4`
- `isInertialFrameChange_three_fifths`: the postulate holds
- `three_fifths_ne_id`: the map is not the identity

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §4
-/

@[expose] public section

namespace PhysicsMath.Relativity.Special.Examples

open PhysicsMath.SpaceTime.Minkowski

/-- The Lorentz factor of `3/5` of the speed of light is `5/4`. -/
theorem lorentzFactor_three_fifths : lorentzFactor (3 / 5) = 5 / 4 := by
  have h : √(1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [show 1 - (3 / 5 : ℝ) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [lorentzFactor, h]
  norm_num

/-- The speed `3c/5` is below `c`. -/
theorem abs_three_fifths_lt {c : ℝ} (hc : 0 < c) : |3 * c / 5| < c := by
  rw [abs_of_pos (by positivity)]
  linarith

/-- The boost with velocity `3c/5` in components. -/
theorem boostFrame_three_fifths {c : ℝ} (hc : 0 < c) (x : FourVector) :
    boostFrame c (3 * c / 5) x
      = ![(5 * x 0 - 3 * x 1) / 4, (5 * x 1 - 3 * x 0) / 4, x 2, x 3] := by
  have h : 3 * c / 5 / c = 3 / 5 := by field_simp
  rw [boostFrame_apply hc (abs_three_fifths_lt hc), h, lorentzFactor_three_fifths]
  funext μ
  fin_cases μ <;> simp <;> ring

/-- The boost with velocity `3c/5` satisfies the postulate. -/
theorem isInertialFrameChange_three_fifths (c : ℝ) :
    IsInertialFrameChange (boostFrame c (3 * c / 5)) :=
  isInertialFrameChange_boostFrame c _

/-- The boost with velocity `3c/5` is not the identity: it moves the event `(ct, x) = (4, 0)` to
`(5, -3)`. -/
theorem three_fifths_ne_id {c : ℝ} (hc : 0 < c) : boostFrame c (3 * c / 5) ≠ id := by
  intro h
  have h0 := congrFun (congrFun h ![4, 0, 0, 0]) 0
  rw [boostFrame_three_fifths hc] at h0
  norm_num at h0

/-- A clock at rest in the moving frame that shows `4` units of `ct'` is seen to take `5` units of
`ct` in the original frame. -/
example {c : ℝ} (hc : 0 < c) :
    (![5, 3, 0, 0] : FourVector) 0 - (0 : FourVector) 0 = 5 / 4 * 4 := by
  have h := time_dilation hc (abs_three_fifths_lt hc) (x := 0) (y := ![5, 3, 0, 0])
    (by rw [boostFrame_three_fifths hc, boostFrame_three_fifths hc]; norm_num)
  have hβ : 3 * c / 5 / c = 3 / 5 := by field_simp
  rw [h, hβ, lorentzFactor_three_fifths, boostFrame_three_fifths hc,
    boostFrame_three_fifths hc]
  norm_num

end PhysicsMath.Relativity.Special.Examples
