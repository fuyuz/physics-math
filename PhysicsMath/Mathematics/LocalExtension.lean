module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Extending a function that is smooth near a point

A function that is `Cⁿ` on an open set agrees near every point of the set with a function that is
`Cⁿ` everywhere. So statements about globally differentiable functions apply locally, for example
to the field of a source away from the source. Pure analysis; no physical assumption is used.

## Main results
- `exists_contDiff_eqOn_ball`
- `exists_contDiff_eqOn`: a path on an open set of times agrees near an interval with a path on
  all times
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

/-- A path that is `Cⁿ` on an open set `s` of times agrees, on a neighbourhood of an interval
`[a, b]` contained in `s`, with a path that is `Cⁿ` at all times. -/
theorem exists_contDiff_eqOn {x : ℝ → F} {s : Set ℝ} {n : ℕ∞} (hs : IsOpen s)
    (hx : ContDiffOn ℝ n x s) {a b : ℝ} (hab : uIcc a b ⊆ s) :
    ∃ y : ℝ → F, ContDiff ℝ n y ∧ ∃ u, IsOpen u ∧ uIcc a b ⊆ u ∧ u ⊆ s ∧ EqOn y x u := by
  obtain ⟨δ, hδ, hsub⟩ := isCompact_uIcc.exists_cthickening_subset_open hs hab
  have h2 : 0 < δ / 2 := half_pos hδ
  -- a smooth cutoff, equal to `1` near the interval and supported in `s`
  obtain ⟨χ, hχ, -, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff
    (s := Metric.thickening δ (uIcc a b)) (t := Metric.cthickening (δ / 2) (uIcc a b))
    (n := n) Metric.isOpen_thickening Metric.isClosed_cthickening
    (Metric.cthickening_subset_thickening' hδ (half_lt_self hδ) _)
  have htsupp : tsupport χ ⊆ s := by
    rw [tsupport, hsupp]
    exact (Metric.closure_thickening_subset_cthickening _ _).trans hsub
  have husub : Metric.thickening (δ / 2) (uIcc a b) ⊆ s :=
    (Metric.thickening_subset_cthickening _ _).trans
      ((Metric.cthickening_mono (half_le_self hδ.le) _).trans hsub)
  refine ⟨fun t => χ t • x t, contDiff_iff_contDiffAt.2 fun t => ?_,
    Metric.thickening (δ / 2) (uIcc a b), Metric.isOpen_thickening,
    Metric.self_subset_thickening h2 _, husub, fun t ht => ?_⟩
  · by_cases ht : t ∈ s
    · exact hχ.contDiffAt.smul (hx.contDiffAt (hs.mem_nhds ht))
    · have h0 : χ =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => ht (htsupp h)
      exact contDiffAt_const.congr_of_eventuallyEq
        (h0.mono fun r hr => show χ r • x r = (0 : F) by rw [hr, Pi.zero_apply, zero_smul])
  · have h1 : χ t = 1 := (hone t).1 (Metric.thickening_subset_cthickening _ _ ht)
    simp only [h1, one_smul]

end PhysicsMath.Mathematics
