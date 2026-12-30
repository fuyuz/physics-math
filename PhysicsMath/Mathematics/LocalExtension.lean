module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Extending a function that is smooth near a point

A function that is `Cⁿ` on an open set agrees near every point of the set with a function that is
`Cⁿ` everywhere. So statements about globally differentiable functions apply locally, for example
to the field of a source away from the source. Pure analysis; no physical assumption is used.

## Main results
- `exists_contDiff_eqOn_ball`
-/

@[expose] public section

open Set Filter Metric
open scoped Topology ContDiff

namespace PhysicsMath.Mathematics

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function that is `Cⁿ` on an open set `U` agrees on a ball around `x ∈ U` with a function
that is `Cⁿ` everywhere. -/
theorem exists_contDiff_eqOn_ball {f : E → F} {U : Set E} {x : E} {n : ℕ∞} (hU : IsOpen U)
    (hx : x ∈ U) (hf : ContDiffOn ℝ n f U) :
    ∃ ε > 0, ball x ε ⊆ U ∧ ∃ g : E → F, ContDiff ℝ n g ∧ EqOn g f (ball x ε) := by
  obtain ⟨δ, hδ, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  let b : ContDiffBump x := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  refine ⟨δ / 4, by positivity, ?_, fun y => b y • f y, ?_, fun y hy => ?_⟩
  · exact (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hsub
  · refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ tsupport b
    · rw [b.tsupport_eq] at hy
      have hyU : y ∈ U :=
        hsub (closedBall_subset_closedBall (show δ / 2 ≤ δ by linarith) hy)
      exact b.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hyU))
    · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
      rw [hz, Pi.zero_apply, zero_smul]
  · have h1 : b y = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hy)
    simp only [h1, one_smul]

end PhysicsMath.Mathematics
