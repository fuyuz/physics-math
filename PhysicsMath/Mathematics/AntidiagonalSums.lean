module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Summing over pairs of natural numbers by antidiagonals

Pure mathematics; no physical assumption is used.

## Main results
- `hasSum_sum_antidiagonal`
-/

@[expose] public section

open Finset

namespace PhysicsMath.Mathematics

/-- A summable family on pairs of natural numbers may be summed by the sum of the two. -/
theorem hasSum_sum_antidiagonal {α : Type*} [AddCommMonoid α] [TopologicalSpace α] [ContinuousAdd α]
    [RegularSpace α] {g : ℕ × ℕ → α} (hg : Summable g) :
    HasSum (fun k => ∑ p ∈ antidiagonal k, g p) (∑' p, g p) := by
  have h := (Equiv.hasSum_iff HasAntidiagonal.sigmaAntidiagonalEquivProd (f := g)).2 hg.hasSum
  refine h.sigma fun k => ?_
  rw [← sum_attach (antidiagonal k) g]
  exact hasSum_fintype _

end PhysicsMath.Mathematics
