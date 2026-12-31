module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Order.ProjIcc

/-!
# Continuity of an integral with a parameter, for a function continuous on a rectangle

## Main results
- `continuousAt_intervalIntegral_of_continuousOn_prod`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Set Filter
open scoped Topology

/-- If `f` is continuous on `[c, d] × [a, b]`, then `r ↦ ∫_a^b f(r, z) dz` is continuous at every
inner point `r` of `[c, d]`. -/
theorem continuousAt_intervalIntegral_of_continuousOn_prod {f : ℝ × ℝ → ℝ} {a b c d r : ℝ}
    (hab : a ≤ b) (hr : r ∈ Ioo c d) (hf : ContinuousOn f (Icc c d ×ˢ Icc a b)) :
    ContinuousAt (fun r => ∫ z in a..b, f (r, z)) r := by
  have hcd : c ≤ d := (hr.1.trans hr.2).le
  set F : ℝ → ℝ → ℝ := fun r z => f ((projIcc c d hcd r : ℝ), (projIcc a b hab z : ℝ)) with hF
  have hFc : Continuous (Function.uncurry F) :=
    hf.comp_continuous
      (f := fun x : ℝ × ℝ => ((projIcc c d hcd x.1 : ℝ), (projIcc a b hab x.2 : ℝ)))
      (by fun_prop) fun x => ⟨(projIcc c d hcd x.1).2, (projIcc a b hab x.2).2⟩
  refine ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hFc a b).continuousAt).congr ?_
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
  refine intervalIntegral.integral_congr fun z hz => ?_
  rw [uIcc_of_le hab] at hz
  simp only [hF, projIcc_of_mem hcd (Ioo_subset_Icc_self hs), projIcc_of_mem hab hz]

end PhysicsMath.Mathematics
