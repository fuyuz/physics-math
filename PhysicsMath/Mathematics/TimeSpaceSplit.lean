module

public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The time and space components of an event

An event of a spacetime with `d` space dimensions is a vector of `Fin (d + 1) → ℝ`, whose component
`0` is the time and whose other components, `Fin.tail`, are the position.

## Main results
- `contDiff_time`, `contDiff_tail`: both depend smoothly on the event
-/

@[expose] public section

open scoped ContDiff

namespace PhysicsMath.Mathematics

/-- The time of an event is a smooth function of the event. -/
theorem contDiff_time {d : ℕ} {n : ℕ∞ω} : ContDiff ℝ n fun p : Fin (d + 1) → ℝ => p 0 :=
  contDiff_apply ℝ (fun _ : Fin (d + 1) => ℝ) 0

/-- The position of an event is a smooth function of the event. -/
theorem contDiff_tail {d : ℕ} {n : ℕ∞ω} :
    ContDiff ℝ n (Fin.tail : (Fin (d + 1) → ℝ) → Fin d → ℝ) :=
  contDiff_pi.2 fun i => contDiff_apply ℝ (fun _ : Fin (d + 1) => ℝ) i.succ

end PhysicsMath.Mathematics
