module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Functions on the line that vanish far away

A function with derivative `c f²` for a constant `c` is monotone, so it is zero if it vanishes on
both sides. Pure analysis; no physical assumption is used.

## Main results
- `eq_zero_of_deriv_eq_const_mul_sq`
-/

@[expose] public section

open Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- A function on the line that increases or decreases and vanishes far away on both sides is
zero. -/
theorem eq_zero_of_deriv_eq_const_mul_sq {W f : ℝ → ℝ} {c : ℝ}
    (hW : ∀ x, HasDerivAt W (c * f x ^ 2) x) (h0 : Tendsto W (cocompact ℝ) (𝓝 0)) (x : ℝ) :
    W x = 0 := by
  have hb : Tendsto W atBot (𝓝 0) := h0.mono_left atBot_le_cocompact
  have ht : Tendsto W atTop (𝓝 0) := h0.mono_left atTop_le_cocompact
  have d : Differentiable ℝ W := fun x => (hW x).differentiableAt
  rcases le_total 0 c with hc | hc
  · have m : Monotone W := monotone_of_deriv_nonneg d fun x => by
      rw [(hW x).deriv]
      exact mul_nonneg hc (sq_nonneg _)
    exact le_antisymm (m.ge_of_tendsto ht x) (m.le_of_tendsto hb x)
  · have m : Antitone W := antitone_of_deriv_nonpos d fun x => by
      rw [(hW x).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg _)
    exact le_antisymm (m.ge_of_tendsto hb x) (m.le_of_tendsto ht x)

end PhysicsMath.Mathematics
