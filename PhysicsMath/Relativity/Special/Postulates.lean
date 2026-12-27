module

public import PhysicsMath.SpaceTime.Minkowski.Basic

/-!
# Postulate: the invariance of the interval

This is the only physical postulate of special relativity used here: a change from one inertial
frame to another, which sends the coordinates of an event in one frame to its coordinates in the
other, preserves the interval `(c Δt)² - |Δx|²` between any two events.

## What the postulate says physically
- **Constancy of the speed of light.** Two events are joined by a light signal exactly when their
  interval vanishes. Since the interval is the same in every inertial frame, a signal moving at the
  speed `c` in one frame moves at the speed `c` in all of them.
- **Principle of relativity.** The same quantity `c² Δt² - |Δx|²`, with the same constant `c`, is
  computed in every inertial frame, so no inertial frame is preferred.

The invariance of the whole interval, not only of the zero interval, also fixes the units: it
excludes a change of scale.

## Assumptions that are not made
The map between frames is not assumed to be linear, affine, continuous or bijective. That it is an
affine Lorentz transformation is proved in `PoincareTransformation.lean`.

The postulate does not single out an orientation: space inversions and time reversal preserve the
interval too.

## Reading results about clocks
No theorem takes an assumption about clocks as a hypothesis. To read `properTime` as the time a clock
shows, one uses that a clock at rest in an inertial frame measures the time coordinate of that frame
and, for a worldline with turns (the twin paradox), the clock hypothesis: an ideal clock is not
affected by acceleration, so the times of the uniform legs add.

## Physical assumptions
- Invariance of the interval, stated as `IsInertialFrameChange`.

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §1, §2
-/

@[expose] public section

namespace PhysicsMath.Relativity.Special

open PhysicsMath.SpaceTime.Minkowski

/-- **Invariance of the interval**: `f`, which sends the coordinates `(ct, x, y, z)` of an event in
one inertial frame to its coordinates in another, preserves the interval between any two events. -/
def IsInertialFrameChange (f : FourVector → FourVector) : Prop :=
  ∀ x y, minkowski (f x - f y) (f x - f y) = minkowski (x - y) (x - y)

end PhysicsMath.Relativity.Special
