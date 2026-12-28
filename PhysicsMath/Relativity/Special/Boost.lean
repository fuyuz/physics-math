module

public import PhysicsMath.Relativity.Special.PoincareTransformation
public import PhysicsMath.SpaceTime.Minkowski.Boost

/-!
# Boosts in terms of the velocity `v` and the speed of light `c`

`boostFrame c v x` are the coordinates of the event `x` in the inertial frame `S'` that moves with
velocity `v` along the first axis of the frame `S`, the origins of the two frames coinciding at
`t = 0`. Here `x 0 = c t`.

## Main results
- `boostFrame_apply`: the Lorentz transformation formulas
- `isInertialFrameChange_boostFrame`: a boost satisfies the postulate
- `boostFrame_sub`: differences of coordinates transform in the same way

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §4
-/

@[expose] public section

namespace PhysicsMath.Relativity.Special

open PhysicsMath.SpaceTime.Minkowski

/-- A speed below that of light gives `|v/c| < 1`. -/
theorem abs_div_lt_one {c v : ℝ} (hv : |v| < c) : |v / c| < 1 := by
  have hc : 0 < c := (abs_nonneg _).trans_lt hv
  rw [abs_div, abs_of_pos hc, div_lt_one hc]
  exact hv

/-- The coordinates in the frame moving with velocity `v` along the first axis. It is meaningful
only for `|v| < c`; the theorems about it assume this. -/
noncomputable def boostFrame (c v : ℝ) (x : FourVector) : FourVector :=
  (boostVelocity (v / c)).1 x

/-- A boost is a change of inertial frame. -/
theorem isInertialFrameChange_boostFrame (c v : ℝ) : IsInertialFrameChange (boostFrame c v) :=
  isInertialFrameChange_lorentz (boostVelocity (v / c))

/-- **Lorentz transformation**: `ct' = γ(ct - (v/c) x)`, `x' = γ(x - (v/c) ct)`, `y' = y`,
`z' = z`, where `γ = 1/√(1 - v²/c²)`. -/
theorem boostFrame_apply {c v : ℝ} (hv : |v| < c) (x : FourVector) :
    boostFrame c v x = ![lorentzFactor (v / c) * (x 0 - v / c * x 1),
      lorentzFactor (v / c) * (x 1 - v / c * x 0), x 2, x 3] :=
  boostVelocity_apply (abs_div_lt_one hv) x

/-- The separation of two events transforms like the coordinates of an event. -/
theorem boostFrame_sub (c v : ℝ) (x y : FourVector) :
    boostFrame c v y - boostFrame c v x = boostFrame c v (y - x) :=
  (map_sub _ _ _).symm

end PhysicsMath.Relativity.Special
