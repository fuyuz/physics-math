module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The limit of `arcsin x / x`

## Main results
- `tendsto_arcsin_div`, `tendsto_arcsin_div_comp`
-/

@[expose] public section

open Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- `arcsin x / x → 1` for `x → 0`. -/
theorem tendsto_arcsin_div : Tendsto (fun x => Real.arcsin x / x) (𝓝[≠] 0) (𝓝 1) := by
  have h : HasDerivAt Real.arcsin 1 0 := by
    simpa using Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
  refine h.tendsto_slope.congr fun x => ?_
  simp [slope_def_field]

/-- The same for a function that tends to zero without vanishing. -/
theorem tendsto_arcsin_div_comp {g : ℝ → ℝ} {l : Filter ℝ} (h0 : Tendsto g l (𝓝 0))
    (h : ∀ᶠ x in l, g x ≠ 0) : Tendsto (fun x => Real.arcsin (g x) / g x) l (𝓝 1) :=
  tendsto_arcsin_div.comp (tendsto_nhdsWithin_iff.2 ⟨h0, h⟩)

end PhysicsMath.Mathematics
