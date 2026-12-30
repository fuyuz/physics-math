module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The difference quotient of the complex exponential

Pure mathematics; no physical assumption is used.

## Main results
- `tendsto_cexp_mul_sub_one_div`: `(e^{sc} - 1) / s → c` for `s → 0`
-/

@[expose] public section

open Filter
open scoped Topology

namespace PhysicsMath.Mathematics

theorem tendsto_cexp_mul_sub_one_div (c : ℂ) :
    Tendsto (fun s : ℂ => (Complex.exp (s * c) - 1) / s) (𝓝[≠] 0) (𝓝 c) := by
  have h : HasDerivAt (fun s : ℂ => Complex.exp (s * c)) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const c).cexp
  refine (hasDerivAt_iff_tendsto_slope_zero.1 h).congr fun s => ?_
  simp [div_eq_inv_mul]

end PhysicsMath.Mathematics
