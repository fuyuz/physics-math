module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Order.Filter.Basic

/-!
# The square of the negative part

`x ↦ (min x 0)²` is continuously differentiable but not twice differentiable at `0`. Pure
analysis; no physical assumption is used.

## Main results
- `hasDerivAt_min_zero_sq`: the derivative is `2 min x 0`
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace PhysicsMath.Mathematics

/-- The derivative of `(min x 0)²` is `2 min x 0`, also at `x = 0`. -/
theorem hasDerivAt_min_zero_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ => min y 0 ^ 2) (2 * min x 0) x := by
  have hneg : ∀ t : ℝ, HasDerivWithinAt (fun y : ℝ => min y 0 ^ 2) (2 * t) (Iic 0) t := by
    intro t
    have h : HasDerivWithinAt (fun y : ℝ => y ^ 2) (2 * t) (Iic 0) t := by
      simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt
    by_cases ht : t ∈ Iic (0 : ℝ)
    · exact h.congr (fun y hy => by rw [min_eq_left (mem_Iic.1 hy)])
        (by rw [min_eq_left (mem_Iic.1 ht)])
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [closure_Iic])
  have hpos : ∀ t : ℝ, HasDerivWithinAt (fun y : ℝ => min y 0 ^ 2) 0 (Ici 0) t := by
    intro t
    by_cases ht : t ∈ Ici (0 : ℝ)
    · exact (hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ)).congr
        (fun y hy => by rw [min_eq_right (mem_Ici.1 hy), zero_pow two_ne_zero])
        (by rw [min_eq_right (mem_Ici.1 ht), zero_pow two_ne_zero])
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [closure_Ici])
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [min_eq_left hx.le]
    exact (hneg x).hasDerivAt (Iic_mem_nhds hx)
  · rw [min_self, mul_zero]
    have h1 := hneg 0
    rw [mul_zero] at h1
    have h := h1.union (hpos 0)
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h
  · rw [min_eq_right hx.le, mul_zero]
    exact (hpos x).hasDerivAt (Ici_mem_nhds hx)

end PhysicsMath.Mathematics
