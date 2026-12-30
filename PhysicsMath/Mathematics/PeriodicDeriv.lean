module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The derivative of a periodic function

Pure analysis; no physical assumption is used.

## Main results
- `periodic_deriv`
-/

@[expose] public section

open Function

namespace PhysicsMath.Mathematics

/-- The derivative of a periodic function has the same period. -/
theorem periodic_deriv {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {f : 𝕜 → E} {c : 𝕜} (hf : Periodic f c) : Periodic (deriv f) c :=
  fun x => by rw [← deriv_comp_add_const f c x, funext hf]

end PhysicsMath.Mathematics
