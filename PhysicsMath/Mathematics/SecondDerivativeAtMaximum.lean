module

public import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# The second derivative at a maximum

Pure analysis; no physical assumption is used.

## Main results
- `deriv_deriv_nonpos_of_isLocalMax`
-/

@[expose] public section

open Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- At a local maximum of a continuous function the second derivative is not positive. -/
theorem deriv_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {x : ℝ} (hc : ContinuousAt f x)
    (hmax : IsLocalMax f x) : deriv (deriv f) x ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  have hmin : IsLocalMin f x := isLocalMin_of_deriv_deriv_pos hpos hmax.deriv_eq_zero hc
  have hconst : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [hmax, hmin] with s h₁ h₂
    exact le_antisymm h₁ h₂
  have : deriv (deriv f) x = 0 := by
    rw [hconst.deriv.deriv_eq]
    simp
  exact hpos.ne' this

end PhysicsMath.Mathematics
