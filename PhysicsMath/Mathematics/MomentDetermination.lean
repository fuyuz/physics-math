module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import PhysicsMath.Mathematics.MomentConvergence

/-!
# Measures on an interval and their moments

A finite measure on a compact interval is determined by its moments `∫ x^m`. This follows from
the convergence theorem of `MomentConvergence.lean`, that is from Weierstrass' theorem. Pure
analysis; nothing is assumed about nature.

## Main results
- `measure_eq_of_moments_eq`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Set Filter Polynomial
open scoped Topology

variable {μ ν : Measure ℝ}

/-- **The moments determine a finite measure on `[a, b]`.** -/
theorem measure_eq_of_moments_eq [IsFiniteMeasure μ] [IsFiniteMeasure ν] {a b : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) (hν : ∀ᵐ x ∂ν, x ∈ Icc a b)
    (hm : ∀ m : ℕ, ∫ x, x ^ m ∂μ = ∫ x, x ^ m ∂ν) : μ = ν := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have h := tendsto_integral_of_tendsto_moments (ν := fun _ : Unit => μ) (ν₀ := ν) (l := ⊤)
    (Eventually.of_forall fun _ => ⟨inferInstance, hμ⟩) hν
    (fun m => by rw [hm m]; exact tendsto_const_nhds) f.continuous.continuousOn
  exact tendsto_nhds_unique tendsto_const_nhds h

end PhysicsMath.Mathematics
