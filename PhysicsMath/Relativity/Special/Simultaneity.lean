module

public import PhysicsMath.Relativity.Special.Boost

/-!
# Relativity of simultaneity

## Main results
- `time_difference_of_simultaneous`: `c Δt' = -γ (v/c) Δx` for events simultaneous in `S`
- `not_simultaneous`: such events at different places are not simultaneous in a moving frame

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §4
-/

@[expose] public section

namespace PhysicsMath.Relativity.Special

open PhysicsMath.SpaceTime.Minkowski

/-- For events that are simultaneous in `S`, the time difference in the frame moving with velocity
`v` is proportional to their distance along the direction of motion: `c Δt' = -γ (v/c) Δx`. -/
theorem time_difference_of_simultaneous {c v : ℝ} (hv : |v| < c) {x y : FourVector}
    (simultaneous : x 0 = y 0) :
    boostFrame c v y 0 - boostFrame c v x 0
      = -(lorentzFactor (v / c) * (v / c) * (y 1 - x 1)) := by
  simp only [boostFrame_apply hv, Matrix.cons_val, simultaneous]
  ring

/-- **Relativity of simultaneity**: two events that are simultaneous in `S` but separated along the
first axis are not simultaneous in a frame moving with a nonzero velocity. -/
theorem not_simultaneous {c v : ℝ} (hv : |v| < c) (hv0 : v ≠ 0) {x y : FourVector}
    (simultaneous : x 0 = y 0) (separated : x 1 ≠ y 1) :
    boostFrame c v x 0 ≠ boostFrame c v y 0 := by
  have hc : 0 < c := (abs_nonneg _).trans_lt hv
  intro h
  have hdiff := time_difference_of_simultaneous hv simultaneous
  rw [h, sub_self, zero_eq_neg] at hdiff
  exact mul_ne_zero
    (mul_ne_zero (lorentzFactor_pos (abs_div_lt_one hv)).ne' (div_ne_zero hv0 hc.ne'))
    (sub_ne_zero.2 separated.symm) hdiff

end PhysicsMath.Relativity.Special
