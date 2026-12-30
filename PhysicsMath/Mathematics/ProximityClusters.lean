module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Clusters of points of a finite metric space

The points of a metric space that are at distance at most `a` are the neighbours in a graph. A set
that is connected in this graph has a diameter of at most `a` times one less than the number of its
points. Sums of `e^(-c d(x, y))` are bounded independently of the number of points if the balls
grow polynomially. Pure mathematics; no physical assumption is used.

## Main results
- `dist_le_of_connected_induce`, `diam_le_of_connected_induce`
- `sum_exp_neg_dist_le`
-/

@[expose] public section

open Finset

namespace PhysicsMath.Mathematics

variable {α : Type*} [PseudoMetricSpace α]

/-- The graph whose neighbours are the distinct points at distance at most `a`. -/
def proximityGraph (a : ℝ) : SimpleGraph α := SimpleGraph.fromRel fun x y => dist x y ≤ a

theorem proximityGraph_adj {a : ℝ} {x y : α} :
    (proximityGraph a).Adj x y ↔ x ≠ y ∧ dist x y ≤ a := by
  simp [proximityGraph, dist_comm y x]

/-- The distance is at most `a` times the length of a path of steps of size at most `a`. -/
private theorem dist_le_length {a : ℝ} {s : Set α} {u v : s}
    (p : ((proximityGraph a).induce s).Walk u v) : dist (u : α) v ≤ a * p.length := by
  induction p with
  | nil => simp
  | @cons u w v h p ih =>
    have h1 : dist (u : α) w ≤ a := (proximityGraph_adj.1 h).2
    refine (dist_triangle _ (w : α) _).trans ((add_le_add h1 ih).trans_eq ?_)
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    ring

/-- Two points of a connected set of `n` points are at distance at most `a (n - 1)`. -/
theorem dist_le_of_connected_induce {a : ℝ} (ha : 0 ≤ a) {Z : Finset α}
    (h : ((proximityGraph a).induce (Z : Set α)).Connected) {x y : α} (hx : x ∈ Z) (hy : y ∈ Z) :
    dist x y ≤ a * (Z.card - 1) := by
  classical
  obtain ⟨p, hp⟩ := (h.preconnected ⟨x, hx⟩ ⟨y, hy⟩).exists_isPath
  refine (dist_le_length p).trans (mul_le_mul_of_nonneg_left ?_ ha)
  have h1 := hp.length_lt
  have e : Fintype.card (Z : Set α) = Z.card := by simp
  rw [e] at h1
  rw [le_sub_iff_add_le]
  exact_mod_cast h1

/-- The diameter of a connected set of `n` points is at most `a (n - 1)`. -/
theorem diam_le_of_connected_induce {a : ℝ} (ha : 0 ≤ a) {Z : Finset α}
    (h : ((proximityGraph a).induce (Z : Set α)).Connected) :
    Metric.diam (Z : Set α) ≤ a * (Z.card - 1) := by
  obtain ⟨⟨z, hz⟩⟩ := h.nonempty
  have h1 : (1 : ℝ) ≤ Z.card := by exact_mod_cast card_pos.2 ⟨z, hz⟩
  exact Metric.diam_le_of_forall_dist_le (mul_nonneg ha (sub_nonneg.2 h1))
    fun x hx y hy => dist_le_of_connected_induce ha h hx hy

variable (d : ℕ) {c : ℝ}

theorem summable_add_two_pow_mul_exp (hc : 0 < c) :
    Summable fun n : ℕ => ((n : ℝ) + 2) ^ d * Real.exp (-c * n) := by
  have h := (summable_nat_add_iff 2).2 (Real.summable_pow_mul_exp_neg_nat_mul d hc)
  refine (h.mul_left (Real.exp (c * 2))).congr fun n => ?_
  push_cast
  rw [mul_left_comm, ← Real.exp_add]
  ring_nf

/-- **Sums of exponentials over points whose balls grow polynomially**: if every ball of radius
`r` around `x` has at most `C (1 + r)^d` points, then
`∑_y e^(-c d(x, y)) ≤ C ∑_n (n + 2)^d e^(-c n)`, whatever the number of points. -/
theorem sum_exp_neg_dist_le [Fintype α] (hc : 0 < c) {C : ℝ} (hC : 0 ≤ C) (x : α)
    (h : ∀ r : ℝ, 0 ≤ r → ((univ.filter fun y => dist x y ≤ r).card : ℝ) ≤ C * (1 + r) ^ d) :
    ∑ y, Real.exp (-c * dist x y)
      ≤ C * ∑' n : ℕ, ((n : ℝ) + 2) ^ d * Real.exp (-c * n) := by
  classical
  set f : α → ℕ := fun y => ⌊dist x y⌋₊ with hf
  have h1 : ∑ y, Real.exp (-c * dist x y) ≤ ∑ y, Real.exp (-c * f y) :=
    sum_le_sum fun y _ => Real.exp_le_exp.2
      (mul_le_mul_of_nonpos_left (Nat.floor_le dist_nonneg) (neg_nonpos.2 hc.le))
  refine h1.trans ?_
  rw [sum_comp (fun n : ℕ => Real.exp (-c * n)) f, ← tsum_mul_left]
  refine le_trans (sum_le_sum fun n _ => ?_)
    (((summable_add_two_pow_mul_exp d hc).mul_left C).sum_le_tsum _ fun n _ => by positivity)
  rw [nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have e : (n : ℝ) + 2 = 1 + (n + 1) := by ring
  rw [e]
  refine le_trans (Nat.cast_le.2 (card_le_card fun y hy => ?_)) (h (n + 1) (by positivity))
  rw [mem_filter] at hy ⊢
  refine ⟨mem_univ _, ?_⟩
  rw [← hy.2]
  exact (Nat.lt_floor_add_one _).le

end PhysicsMath.Mathematics
