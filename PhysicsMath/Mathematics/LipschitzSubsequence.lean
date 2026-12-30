module

public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Bases

/-!
# Subsequences of Lipschitz functions

A sequence of `1`-Lipschitz functions on the line that vanish at `0` has a subsequence that
converges at every point. Pure mathematics; no physical assumption is used.

## Main results
- `exists_subseq_tendsto_of_lipschitz`
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace PhysicsMath.Mathematics

/-- **A convergent subsequence** of `1`-Lipschitz functions vanishing at `0`. -/
theorem exists_subseq_tendsto_of_lipschitz {f : ℕ → ℝ → ℝ} (hf : ∀ n, LipschitzWith 1 (f n))
    (h0 : ∀ n, f n 0 = 0) :
    ∃ (k : ℕ → ℕ) (g : ℝ → ℝ), StrictMono k
      ∧ ∀ x, Tendsto (fun n => f (k n) x) atTop (𝓝 (g x)) := by
  have hK : IsCompact (univ.pi fun q : ℚ => Icc (-|(q : ℝ)|) |(q : ℝ)|) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hmem : ∀ n, (fun q : ℚ => f n q) ∈ univ.pi fun q : ℚ => Icc (-|(q : ℝ)|) |(q : ℝ)| := by
    intro n q _
    have h := (hf n).dist_le_mul (q : ℝ) 0
    rw [h0, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, NNReal.coe_one, one_mul] at h
    exact abs_le.1 h
  obtain ⟨g, -, k, hk, hg⟩ := hK.tendsto_subseq hmem
  have hcauchy : ∀ x, CauchySeq fun n => f (k n) x := by
    intro x
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨q, hq⟩ := Metric.denseRange_iff.1 Rat.denseRange_cast x (ε / 3) (by positivity)
    have hq' : CauchySeq fun n => f (k n) q := (tendsto_pi_nhds.1 hg q).cauchySeq
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 hq' (ε / 3) (by positivity)
    refine ⟨M, fun a ha b hb => ?_⟩
    have hL : ∀ n, dist (f (k n) x) (f (k n) q) ≤ dist x q := fun n => by
      simpa using (hf (k n)).dist_le_mul x q
    have h1 := dist_triangle4 (f (k a) x) (f (k a) q) (f (k b) q) (f (k b) x)
    have h2 := hL a
    have h3 := hL b
    rw [dist_comm (f (k b) x)] at h3
    have h4 := hM a ha b hb
    linarith
  choose G hG using fun x => cauchySeq_tendsto_of_complete (hcauchy x)
  exact ⟨k, G, hk, hG⟩

end PhysicsMath.Mathematics
