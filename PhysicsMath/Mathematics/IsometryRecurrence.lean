module

public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.Sequences

/-!
# Recurrence of isometries

If the orbit of a point under an isometry stays in a compact set, it comes back arbitrarily close
to the point, again and again. Pure topology; no physical assumption is used.

## Main results
- `exists_le_and_dist_iterate_lt`
-/

@[expose] public section

open Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- **An isometry is recurrent** on an orbit that stays in a compact set: for every `ε > 0` and
`N` there is `n ≥ N` with `dist (f^[n] x) x < ε`. -/
theorem exists_le_and_dist_iterate_lt {α : Type*} [MetricSpace α] {f : α → α} (hf : Isometry f)
    {s : Set α} (hs : IsCompact s) {x : α} (hx : ∀ n, f^[n] x ∈ s) {ε : ℝ} (hε : 0 < ε)
    (N : ℕ) : ∃ n, N ≤ n ∧ dist (f^[n] x) x < ε := by
  obtain ⟨y, -, φ, hφ, hlim⟩ := hs.tendsto_subseq (x := fun k => f^[k * (N + 1)] x)
    fun k => hx _
  obtain ⟨i, hi⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq ε hε
  have h := hi i le_rfl (i + 1) (Nat.le_succ i)
  have hlt : φ i < φ (i + 1) := hφ (Nat.lt_succ_self i)
  refine ⟨(φ (i + 1) - φ i) * (N + 1), ?_, ?_⟩
  · have h1 : 1 * (N + 1) ≤ (φ (i + 1) - φ i) * (N + 1) :=
      Nat.mul_le_mul_right _ (Nat.sub_pos_of_lt hlt)
    omega
  · have hsplit : φ (i + 1) * (N + 1)
        = φ i * (N + 1) + (φ (i + 1) - φ i) * (N + 1) := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' hlt.le]
    have hiso : Isometry (f^[φ i * (N + 1)]) := by
      induction φ i * (N + 1) with
      | zero => exact isometry_id
      | succ k ih => exact ih.comp hf
    simp only [Function.comp_apply] at h
    rw [hsplit, Function.iterate_add_apply, hiso.dist_eq, dist_comm] at h
    exact h

end PhysicsMath.Mathematics
