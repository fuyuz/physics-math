module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.Mathematics.RandomCurrents
public import PhysicsMath.Mathematics.GriffithsHurstSherman

/-!
# The differential inequality of Duminil-Copin and Tassion

The derivative of a correlation with respect to a coupling, and its lower bound in terms of the
probability that a cluster does not reach the *ghost* vertex. Derived from the random current
representation. No physical assumption is used.

## Main results
- `sum_clusterProb_le_deriv`: the differential inequality of Duminil-Copin and Tassion
- `hasDerivAt_currentCorr`: the derivative of a correlation with respect to the coupling

The inequalities of Simon and Lieb and of Griffiths, Hurst and Sherman are in `SimonLieb.lean` and
`GriffithsHurstSherman.lean`.

## References
- H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
  percolation and the Ising model*, Commun. Math. Phys. **343**, 725 (2016), arXiv:1502.03050
-/

@[expose] public section

open Finset Real
open scoped ENNReal NNReal symmDiff

namespace PhysicsMath.Mathematics

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {J : E → ℝ≥0}

/-! ### The differential inequality -/

/-- The probability that the cluster of `g` in the sum of two sourceless currents is `C`. -/
noncomputable def clusterProb (ends : E → V × V) (J : E → ℝ≥0) (g : V) (C : Finset V) : ℝ := by
  classical
  exact (pairSum ends J J ∅ ∅ (fun N => if cluster ends N g = C then 1 else 0)
    / (currentSum ends J ∅ * currentSum ends J ∅)).toReal

omit [DecidableEq E] in
theorem clusterProb_nonneg (g : V) (C : Finset V) : 0 ≤ clusterProb ends J g C :=
  ENNReal.toReal_nonneg

omit [DecidableEq E] in
open Classical in
private theorem pairSum_ne_top_of_le_one (A B : Finset V) (G : (E → ℕ) → ℝ≥0∞)
    (hG : ∀ N, G N ≤ 1) : pairSum ends J J A B G ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (pairSum_mono ends J J A B fun N _ => hG N)
  rw [pairSum_one]
  exact ENNReal.mul_ne_top (currentSum_ne_top ends J A) (currentSum_ne_top ends J B)

omit [DecidableEq E] in
open Classical in
private theorem ofReal_clusterProb (g : V) (C : Finset V) :
    pairSum ends J J ∅ ∅ (fun N => if cluster ends N g = C then 1 else 0)
      = ENNReal.ofReal (clusterProb ends J g C) * (currentSum ends J ∅ * currentSum ends J ∅) := by
  have h : pairSum ends J J ∅ ∅ (fun N => if cluster ends N g = C then 1 else 0) ≠ ⊤ :=
    pairSum_ne_top_of_le_one _ _ _ fun N => by split <;> simp
  unfold clusterProb
  rw [ENNReal.ofReal_toReal (ENNReal.div_ne_top h (sum_mul_ne_zero J J)),
    ENNReal.div_mul_cancel (sum_mul_ne_zero J J) (sum_mul_ne_top J J)]

open Classical in
/-- Sources `{o} ∆ {x}` outside the cluster of `g` weigh `⟨o x⟩` outside the cluster times the
weight of the cluster. -/
private theorem pairSum_outside_cluster {C : Finset V} {g o x : V} (hg : g ∈ C) (ho : o ∉ C)
    (hx : x ∉ C) :
    pairSum ends J J ({o} ∆ {x}) ∅ (fun N => if cluster ends N g = C then 1 else 0)
      = ENNReal.ofReal (currentCorr ends (innerCoupling ends Cᶜ J) ({o} ∆ {x})
          * clusterProb ends J g C) * (currentSum ends J ∅ * currentSum ends J ∅) := by
  have h := pairSum_cluster_split (ends := ends) (J := J) (z := g) (x := g) (x' := g) (y := o)
    (y' := x) hg hg hg ho hx
  rw [symmDiff_self, bot_symmDiff] at h
  rw [h, bot_eq_empty, ofReal_clusterProb, ENNReal.ofReal_mul (currentCorr_nonneg ends _ _),
    mul_assoc]

/-- The sets that contain `g` but not `o`. -/
def separating (g o : V) : Finset (Finset V) := univ.filter fun C => g ∈ C ∧ o ∉ C

omit [Fintype E] [DecidableEq E] in
theorem mem_separating {g o : V} {C : Finset V} : C ∈ separating g o ↔ g ∈ C ∧ o ∉ C := by
  simp [separating]

omit [DecidableEq E] in
/-- The clusters of `g` that avoid `o` have total probability `1 - ⟨o g⟩²`. -/
theorem sum_clusterProb (g o : V) :
    ∑ C ∈ separating g o, clusterProb ends J g C = 1 - currentCorr ends J ({o} ∆ {g}) ^ 2 := by
  classical
  classical
  set c := currentCorr ends J ({o} ∆ {g}) with hc
  set W := currentSum ends J ∅ * currentSum ends J ∅ with hW
  have hc1 : c ^ 2 ≤ 1 := pow_le_one₀ (currentCorr_nonneg ends _ _) (currentCorr_le_one ends _ _)
  have hsplit : W = pairSum ends J J ∅ ∅ (fun N => if Connected ends univ N o g then 1 else 0)
      + pairSum ends J J ∅ ∅ (fun N => if cluster ends N g ∈ separating g o then 1 else 0) := by
    rw [hW, ← pairSum_one ends, ← pairSum_add]
    refine pairSum_congr ends _ _ _ _ fun N _ => ?_
    have hiff : cluster ends N g ∈ separating g o ↔ ¬Connected ends univ N o g := by
      rw [mem_separating]
      exact ⟨fun h c => h.2 (mem_cluster.mpr c.symm),
        fun h => ⟨mem_cluster.mpr .refl, fun c => h (mem_cluster.mp c).symm⟩⟩
    by_cases h : Connected ends univ N o g
    · rw [ite_eq_left h, ite_eq_right fun h' => hiff.mp h' h, add_zero]
    · rw [ite_eq_right h, ite_eq_left (hiff.mpr h), zero_add]
  have hconn : pairSum ends J J ∅ ∅ (fun N => if Connected ends univ N o g then 1 else 0)
      = ENNReal.ofReal (c ^ 2) * W := by
    have h := switching_pair (ends := ends) J ({o} ∆ {g}) o g (fun _ => 1)
    rw [symmDiff_self, bot_eq_empty] at h
    rw [← h, pairSum_one_eq, sq]
  have hsum : pairSum ends J J ∅ ∅
        (fun N => if cluster ends N g ∈ separating g o then 1 else 0)
      = ENNReal.ofReal (∑ C ∈ separating g o, clusterProb ends J g C) * W := by
    rw [pairSum_mem_cluster, ENNReal.ofReal_sum_of_nonneg fun C _ => clusterProb_nonneg _ _,
      sum_mul]
    exact sum_congr rfl fun C _ => ofReal_clusterProb _ _
  rw [hconn, hsum, ← add_mul, ← ENNReal.ofReal_add (sq_nonneg c)
    (sum_nonneg fun C _ => clusterProb_nonneg _ _)] at hsplit
  have h : (1 : ℝ≥0∞) * W = ENNReal.ofReal (c ^ 2
      + ∑ C ∈ separating g o, clusterProb ends J g C) * W := by rw [one_mul]; exact hsplit
  rw [ENNReal.mul_left_inj (sum_mul_ne_zero J J) (sum_mul_ne_top J J), eq_comm,
    ENNReal.ofReal_eq_one] at h
  linarith

/-- The clusters of `g` that avoid `o` and `x`, weighted by `⟨o x⟩` outside, add up to at most the
truncated correlation of `o` and `x`. -/
theorem sum_clusterProb_mul_corr_le (g o x : V) :
    ∑ C ∈ separating g o with x ∉ C,
        currentCorr ends (innerCoupling ends Cᶜ J) ({o} ∆ {x}) * clusterProb ends J g C
      ≤ currentCorr ends J ({o} ∆ {x})
        - currentCorr ends J ({o} ∆ {g}) * currentCorr ends J ({x} ∆ {g}) := by
  classical
  set W := currentSum ends J ∅ * currentSum ends J ∅ with hW
  set T := (separating g o).filter (fun C => x ∉ C) with hT
  have hsets : ({o} ∆ {g} : Finset V) ∆ ({x} ∆ {g}) = {o} ∆ {x} := by
    rw [symmDiff_comm ({x} : Finset V), symmDiff_through]
  have hsplit : pairSum ends J J ({o} ∆ {x}) ∅ (fun _ => 1)
      = pairSum ends J J ({o} ∆ {x}) ∅ (fun N => if Connected ends univ N x g then 1 else 0)
        + pairSum ends J J ({o} ∆ {x}) ∅
          (fun N => if Connected ends univ N x g then 0 else 1) := by
    rw [← pairSum_add]
    exact pairSum_congr ends _ _ _ _ fun N _ => by split <;> simp
  have hconn : pairSum ends J J ({o} ∆ {x}) ∅ (fun N => if Connected ends univ N x g then 1 else 0)
      = ENNReal.ofReal (currentCorr ends J ({o} ∆ {g}) * currentCorr ends J ({x} ∆ {g})) * W := by
    have h := switching_pair (ends := ends) J ({o} ∆ {g}) x g (fun _ => 1)
    rw [hsets] at h
    rw [← h, pairSum_one_eq]
  have hle : ∑ C ∈ T, pairSum ends J J ({o} ∆ {x}) ∅
        (fun N => if cluster ends N g = C then 1 else 0)
      ≤ pairSum ends J J ({o} ∆ {x}) ∅ (fun N => if Connected ends univ N x g then 0 else 1) := by
    rw [← pairSum_mem_cluster]
    refine pairSum_mono ends _ _ _ _ fun N _ => ?_
    split_ifs with h h'
    exacts [absurd (mem_cluster.mpr h'.symm) (mem_filter.mp h).2, le_rfl, zero_le, zero_le]
  have hsum : ∑ C ∈ T, pairSum ends J J ({o} ∆ {x}) ∅
        (fun N => if cluster ends N g = C then 1 else 0)
      = ENNReal.ofReal (∑ C ∈ T, currentCorr ends (innerCoupling ends Cᶜ J) ({o} ∆ {x})
          * clusterProb ends J g C) * W := by
    rw [ENNReal.ofReal_sum_of_nonneg fun C _ => mul_nonneg (currentCorr_nonneg ends _ _)
      (clusterProb_nonneg _ _), sum_mul]
    refine sum_congr rfl fun C hC => ?_
    obtain ⟨hC, hx⟩ := mem_filter.mp hC
    rw [mem_separating] at hC
    exact pairSum_outside_cluster hC.1 hC.2 hx
  have h := add_le_add_right (hsum ▸ hle) (pairSum ends J J ({o} ∆ {x}) ∅
    (fun N => if Connected ends univ N x g then 1 else 0))
  rw [← hsplit, pairSum_one_eq, currentCorr_empty, mul_one, hconn, ← add_mul,
    ← ENNReal.ofReal_add (mul_nonneg (currentCorr_nonneg ends _ _) (currentCorr_nonneg ends _ _))
      (sum_nonneg fun C _ => mul_nonneg (currentCorr_nonneg ends _ _) (clusterProb_nonneg _ _)),
    ENNReal.mul_le_mul_iff_left (sum_mul_ne_zero J J) (sum_mul_ne_top J J),
    ENNReal.ofReal_le_ofReal_iff (currentCorr_nonneg ends _ _)] at h
  linarith

open Classical in
/-- One orientation of the edge `e = {x, y}` in the differential inequality. -/
private theorem pairSum_oriented_le {g o x y : V} {c : ℝ}
    (hc : currentCorr ends J ({y} ∆ {g}) ≤ c) :
    ∑ C ∈ separating g o with o ∉ C ∧ x ∉ C ∧ y ∈ C, pairSum ends J J ({o} ∆ {x}) ∅
        (fun N => if cluster ends N g = C then 1 else 0)
      ≤ ENNReal.ofReal c * pairSum ends J J (({o} ∆ {g}) ∆ ({x} ∆ {y})) ∅
          (fun N => if x ∈ cluster ends N o ∧ y ∉ cluster ends N o then 1 else 0) := by
  have hsets : (({o} ∆ {g}) ∆ ({x} ∆ {y}) : Finset V) = ({o} ∆ {x}) ∆ ({y} ∆ {g}) := by
    rw [symmDiff_comm ({y} : Finset V) {g}]
    exact symmDiff_symmDiff_symmDiff_comm _ _ _ _
  set G : (E → ℕ) → ℝ≥0∞ := fun N =>
    if y ∈ cluster ends N g ∧ g ∉ cluster ends N o then 1 else 0 with hG
  -- The sum over the clusters of `g` is at most the sum over the event.
  have h1 : ∑ C ∈ separating g o with o ∉ C ∧ x ∉ C ∧ y ∈ C, pairSum ends J J ({o} ∆ {x}) ∅
        (fun N => if cluster ends N g = C then 1 else 0)
      ≤ pairSum ends J J ({o} ∆ {x}) ∅ G := by
    rw [← pairSum_mem_cluster]
    refine pairSum_mono ends _ _ _ _ fun N _ => ?_
    split_ifs with h
    swap
    · exact zero_le
    obtain ⟨hsep, -, -, hy⟩ := mem_filter.mp h
    rw [mem_separating] at hsep
    have hgo : g ∉ cluster ends N o := fun hg =>
      hsep.2 (mem_cluster.mpr (mem_cluster.mp hg).symm)
    simp only [hG, hy, hgo, not_false_eq_true, and_self, ↓reduceIte, le_refl]
  -- Switch the sources `{y} ∆ {g}` to the second current.
  have h2 : pairSum ends J J ({o} ∆ {x}) ∅ G
      = pairSum ends J J (({o} ∆ {g}) ∆ ({x} ∆ {y})) ({y} ∆ {g})
          (fun N => if g ∉ cluster ends N o then 1 else 0) := by
    rw [switching_pair J _ y g, hsets, symmDiff_symmDiff_cancel_right]
    refine pairSum_congr ends _ _ _ _ fun N _ => ?_
    have hiff : Connected ends univ N y g ↔ y ∈ cluster ends N g :=
      ⟨fun h => mem_cluster.mpr h.symm, fun h => (mem_cluster.mp h).symm⟩
    by_cases hy : y ∈ cluster ends N g <;> simp [hG, hiff, hy]
  set T : Finset (Finset V) := univ.filter fun C => o ∈ C ∧ x ∈ C ∧ y ∉ C ∧ g ∉ C with hT
  have h3 : pairSum ends J J (({o} ∆ {g}) ∆ ({x} ∆ {y})) ({y} ∆ {g})
        (fun N => if g ∉ cluster ends N o then 1 else 0)
      ≤ ∑ C ∈ T, pairSum ends J J (({o} ∆ {g}) ∆ ({x} ∆ {y})) ({y} ∆ {g})
        (fun N => if cluster ends N o = C then 1 else 0) := by
    rw [← pairSum_mem_cluster, pairSum_sourced, pairSum_sourced J J _ _
      (fun N => if cluster ends N o ∈ T then 1 else 0)]
    refine pairSum_mono ends _ _ _ _ fun N hN => ?_
    by_cases hs : Sourced ends univ N ({y} ∆ {g})
    swap
    · rw [ite_eq_right hs, ite_eq_right hs]
    · rw [ite_eq_left hs, ite_eq_left hs]
      refine ite_one_zero_mono fun hg => mem_filter.mpr ⟨mem_univ _, ?_⟩
      have ho : o ∈ cluster ends N o := mem_cluster.mpr .refl
      have hconn : Connected ends univ N y g := (sourced_iff_connected univ N y g).mp hs
      have hy : y ∉ cluster ends N o := fun h =>
        hg (mem_cluster.mpr ((mem_cluster.mp h).trans hconn))
      have hN' : sources ends N = {o} ∆ {x} := by
        rw [hN, hsets, symmDiff_symmDiff_cancel_right]
      have heven : Even (sources ends N ∩ cluster ends N o).card := by
        convert even_card_sources_cluster (ends := ends) N o using 3
        ext v
        simp [mem_cluster]
      have hx : x ∈ cluster ends N o := by
        by_contra hx
        have hodd : (({o} ∆ {x}) : Finset V) ∩ cluster ends N o = {o} := by
          ext v; simp only [mem_inter, mem_symmDiff, mem_singleton]; grind
        rw [hN', hodd, card_singleton] at heven
        exact Nat.not_even_one heven
      exact ⟨ho, hx, hy, hg⟩
  -- Inside a cluster, removing the sources of the second current costs `⟨y g⟩`.
  have h4 : ∀ C ∈ T, pairSum ends J J (({o} ∆ {g}) ∆ ({x} ∆ {y})) ({y} ∆ {g})
        (fun N => if cluster ends N o = C then 1 else 0)
      ≤ ENNReal.ofReal c * pairSum ends J J (({o} ∆ {g}) ∆ ({x} ∆ {y})) ∅
        (fun N => if cluster ends N o = C then 1 else 0) := by
    intro C hC
    obtain ⟨-, ho, hx, hy, hg⟩ := mem_filter.mp hC
    have e1 : (({o} ∆ {x}) ∆ ({y} ∆ {g}) : Finset V) ∩ C = {o} ∆ {x} := by
      ext v; simp only [mem_inter, mem_symmDiff, mem_singleton]; grind
    have e2 : (({o} ∆ {x}) ∆ ({y} ∆ {g}) : Finset V) \ C = {y} ∆ {g} := by
      ext v; simp only [mem_sdiff, mem_symmDiff, mem_singleton]; grind
    have e3 : ({y} ∆ {g} : Finset V) ∩ C = ∅ := by
      ext v; simp only [mem_inter, mem_symmDiff, mem_singleton, notMem_empty]; grind
    have e4 : ({y} ∆ {g} : Finset V) \ C = {y} ∆ {g} := by
      ext v; simp only [mem_sdiff, mem_symmDiff, mem_singleton]; grind
    rw [hsets, pairSum_cluster J _ _ ho, pairSum_cluster J _ _ ho, e1, e2, e3, e4, empty_inter,
      empty_sdiff,
      currentSum_eq_currentCorr ends (innerCoupling ends Cᶜ J) ({y} ∆ {g})]
    have hle : ENNReal.ofReal (currentCorr ends (innerCoupling ends Cᶜ J) ({y} ∆ {g}))
        ≤ ENNReal.ofReal c :=
      ENNReal.ofReal_le_ofReal ((currentCorr_inner_le _ _).trans hc)
    set a := pairSum ends (innerCoupling ends C J) (innerCoupling ends C J) ({o} ∆ {x}) ∅
      (fun N => if ∀ v ∈ C, Connected ends univ N o v then 1 else 0)
    set r := ENNReal.ofReal (currentCorr ends (innerCoupling ends Cᶜ J) ({y} ∆ {g}))
    set Z := currentSum ends (innerCoupling ends Cᶜ J) ∅
    calc a * (r * Z * (r * Z)) = r * (a * (r * Z * Z)) := by ring
      _ ≤ ENNReal.ofReal c * (a * (r * Z * Z)) := mul_le_mul_left hle _
  have h5 : ∑ C ∈ T, pairSum ends J J (({o} ∆ {g}) ∆ ({x} ∆ {y})) ∅
        (fun N => if cluster ends N o = C then 1 else 0)
      ≤ pairSum ends J J (({o} ∆ {g}) ∆ ({x} ∆ {y})) ∅
        (fun N => if x ∈ cluster ends N o ∧ y ∉ cluster ends N o then 1 else 0) := by
    rw [← pairSum_mem_cluster]
    exact pairSum_mono ends _ _ _ _ fun N _ => ite_one_zero_mono fun h =>
      ⟨(mem_filter.mp h).2.2.1, (mem_filter.mp h).2.2.2.1⟩
  refine h1.trans (h2.trans_le (h3.trans ((sum_le_sum h4).trans ?_)))
  rw [← mul_sum]
  exact mul_le_mul_right h5 _

omit [DecidableEq E] in
/-- The truncated correlation of the two spins of the ghost `g` and `o` with the edge `e`: the sum
over two currents in which the ends of `e` are not connected. -/
private theorem pairSum_not_connected (g o : V) (e : E)
    [DecidablePred fun N => Connected ends univ N (ends e).1 (ends e).2] :
    pairSum ends J J (({o} ∆ {g}) ∆ edgeSet ends e) ∅
        (fun N => if Connected ends univ N (ends e).1 (ends e).2 then 0 else 1)
      = ENNReal.ofReal (currentCorr ends J (({o} ∆ {g}) ∆ edgeSet ends e)
          - currentCorr ends J ({o} ∆ {g}) * currentCorr ends J (edgeSet ends e))
        * (currentSum ends J ∅ * currentSum ends J ∅) := by
  set W := currentSum ends J ∅ * currentSum ends J ∅ with hW
  have hWtop : W ≠ ⊤ := sum_mul_ne_top J J
  set A := ({o} ∆ {g} : Finset V) ∆ edgeSet ends e with hA
  set a := currentCorr ends J ({o} ∆ {g}) * currentCorr ends J (edgeSet ends e) with ha
  have ha0 : 0 ≤ a := mul_nonneg (currentCorr_nonneg ends _ _) (currentCorr_nonneg ends _ _)
  have hsplit : pairSum ends J J A ∅ (fun _ => 1)
      = pairSum ends J J A ∅
          (fun N => if Connected ends univ N (ends e).1 (ends e).2 then 1 else 0)
        + pairSum ends J J A ∅
          (fun N => if Connected ends univ N (ends e).1 (ends e).2 then 0 else 1) := by
    rw [← pairSum_add]
    exact pairSum_congr ends _ _ _ _ fun N _ => by split <;> simp
  have hconn : pairSum ends J J A ∅
        (fun N => if Connected ends univ N (ends e).1 (ends e).2 then 1 else 0)
      = ENNReal.ofReal a * W := by
    have h := switching_pair (ends := ends) J ({o} ∆ {g}) (ends e).1 (ends e).2 (fun _ => 1)
    rw [show ({(ends e).1} ∆ {(ends e).2} : Finset V) = edgeSet ends e from rfl] at h
    rw [← hA] at h
    rw [← h, pairSum_one_eq]
  rw [pairSum_one_eq, currentCorr_empty, mul_one, hconn, ← hW] at hsplit
  rw [ENNReal.ofReal_sub _ ha0, ENNReal.sub_mul fun _ _ => hWtop]
  exact ENNReal.eq_sub_of_add_eq (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWtop)
    (by rw [add_comm]; exact hsplit.symm)

open Classical in
/-- The differential inequality for one edge. -/
private theorem sum_edge_le (g o : V) (e : E) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ v, v = (ends e).1 ∨ v = (ends e).2 → currentCorr ends J ({v} ∆ {g}) ≤ c) :
    ∑ C ∈ separating g o with Crosses ends C e,
        currentCorr ends (innerCoupling ends Cᶜ J) ({o} ∆ {innerEnd ends Cᶜ e})
          * clusterProb ends J g C
      ≤ c * (currentCorr ends J (({o} ∆ {g}) ∆ edgeSet ends e)
        - currentCorr ends J ({o} ∆ {g}) * currentCorr ends J (edgeSet ends e)) := by
  set W := currentSum ends J ∅ * currentSum ends J ∅ with hW
  set p := (ends e).1 with hp
  set q := (ends e).2 with hq
  have hnc := pairSum_not_connected (ends := ends) (J := J) g o e
  rw [← hp, ← hq, ← hW] at hnc
  have hW0 : W ≠ 0 := sum_mul_ne_zero J J
  have hWtop : W ≠ ⊤ := sum_mul_ne_top J J
  clear_value W
  -- One orientation of the edge.
  have hor : ∀ x y : V, edgeSet ends e = {x} ∆ {y} → currentCorr ends J ({y} ∆ {g}) ≤ c →
      ENNReal.ofReal (∑ C ∈ separating g o with o ∉ C ∧ x ∉ C ∧ y ∈ C,
          currentCorr ends (innerCoupling ends Cᶜ J) ({o} ∆ {x}) * clusterProb ends J g C) * W
        ≤ ENNReal.ofReal c * pairSum ends J J (({o} ∆ {g}) ∆ edgeSet ends e) ∅
          (fun N => if x ∈ cluster ends N o ∧ y ∉ cluster ends N o then 1 else 0) := by
    intro x y hxy hy
    rw [hxy, hW]
    refine le_of_eq_of_le ?_ (pairSum_oriented_le hy)
    rw [ENNReal.ofReal_sum_of_nonneg fun C _ => mul_nonneg (currentCorr_nonneg ends _ _)
      (clusterProb_nonneg _ _), sum_mul]
    refine sum_congr rfl fun C hC => ?_
    obtain ⟨hC, ho, hx, -⟩ := mem_filter.mp hC
    exact (pairSum_outside_cluster (mem_separating.mp hC).1 ho hx).symm
  have h1 := hor p q rfl (hc q (.inr rfl))
  have h2 := hor q p (symmDiff_comm _ _) (hc p (.inl rfl))
  -- The two orientations are disjoint events, contained in "`p` and `q` are not connected".
  have h3 : pairSum ends J J (({o} ∆ {g}) ∆ edgeSet ends e) ∅
        (fun N => if p ∈ cluster ends N o ∧ q ∉ cluster ends N o then 1 else 0)
      + pairSum ends J J (({o} ∆ {g}) ∆ edgeSet ends e) ∅
        (fun N => if q ∈ cluster ends N o ∧ p ∉ cluster ends N o then 1 else 0)
      ≤ pairSum ends J J (({o} ∆ {g}) ∆ edgeSet ends e) ∅
        (fun N => if Connected ends univ N p q then 0 else 1) := by
    rw [← pairSum_add]
    refine pairSum_mono ends _ _ _ _ fun N _ => ?_
    by_cases h : Connected ends univ N p q
    · have hiff : p ∈ cluster ends N o ↔ q ∈ cluster ends N o := by
        simp only [mem_cluster]
        exact ⟨fun hp => hp.trans h, fun hq => hq.trans h.symm⟩
      simp [h, hiff]
    · rw [ite_eq_right h]
      split_ifs with a b
      · exact absurd a.1 b.2
      all_goals simp
  have h4 := (add_le_add h1 h2).trans_eq (mul_add _ _ _).symm
  have h5 := h4.trans (mul_le_mul_right h3 _)
  rw [hnc, ← add_mul, ← mul_assoc, ← ENNReal.ofReal_mul hc0,
    ENNReal.mul_le_mul_iff_left hW0 hWtop] at h5
  have hnn : ∀ x y : V, 0 ≤ ∑ C ∈ separating g o with o ∉ C ∧ x ∉ C ∧ y ∈ C,
      currentCorr ends (innerCoupling ends Cᶜ J) ({o} ∆ {x}) * clusterProb ends J g C :=
    fun x y => sum_nonneg fun C _ => mul_nonneg (currentCorr_nonneg ends _ _)
      (clusterProb_nonneg _ _)
  have htr : 0 ≤ currentCorr ends J (({o} ∆ {g}) ∆ edgeSet ends e)
      - currentCorr ends J ({o} ∆ {g}) * currentCorr ends J (edgeSet ends e) := by
    refine sub_nonneg.mpr ?_
    have h := characterExpect_mul_le (K := fun e => (J e : ℝ))
      (χ := fun e => setChar (edgeSet ends e)) (fun e => (J e).2) (setChar ({o} ∆ {g}))
      (setChar (edgeSet ends e))
    have hmul : ∀ σ : V → ℤˣ, signValue (setChar ({o} ∆ {g}) σ)
        * signValue (setChar (edgeSet ends e) σ)
        = signValue (setChar (({o} ∆ {g}) ∆ edgeSet ends e) σ) := fun σ => by
      rw [← map_mul, ← MonoidHom.mul_apply, setChar_mul]
    simp only [hmul] at h
    exact h
  rw [← ENNReal.ofReal_add (hnn p q) (hnn q p),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc0 htr)] at h5
  refine le_trans ?_ h5
  -- The crossing edge has exactly one of the two orientations.
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun C hC => ?_
  have ho := (mem_separating.mp hC).2
  have hnn' : ∀ x : V, 0 ≤ currentCorr ends (innerCoupling ends Cᶜ J) ({o} ∆ {x})
      * clusterProb ends J g C :=
    fun x => mul_nonneg (currentCorr_nonneg ends _ _) (clusterProb_nonneg _ _)
  simp only [Crosses, innerEnd, ← hp, ← hq]
  by_cases h1 : p ∈ C <;> by_cases h2 : q ∈ C <;> simp [h1, h2, ho]

/-- **The differential inequality** of Duminil-Copin and Tassion, before the infimum over sets is
taken. The edges in `F` are those whose coupling is varied, and `c` bounds the mean spin `⟨v g⟩` at
their ends. The left side is the mean, over the cluster `C` of the ghost in two sourceless
currents, of the sum of `⟨o x⟩` outside `C` over the edges of `F` from `x ∉ C` into `C`. -/
theorem sum_clusterProb_le_deriv (g o : V) (F : Finset E) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ e ∈ F, ∀ v, v = (ends e).1 ∨ v = (ends e).2 → currentCorr ends J ({v} ∆ {g}) ≤ c) :
    ∑ C ∈ separating g o, (∑ e ∈ F with Crosses ends C e,
        currentCorr ends (innerCoupling ends Cᶜ J) ({o} ∆ {innerEnd ends Cᶜ e}))
          * clusterProb ends J g C
      ≤ c * ∑ e ∈ F, (currentCorr ends J (({o} ∆ {g}) ∆ edgeSet ends e)
        - currentCorr ends J ({o} ∆ {g}) * currentCorr ends J (edgeSet ends e)) := by
  rw [mul_sum]
  have h : ∑ e ∈ F, ∑ C ∈ separating g o with Crosses ends C e,
        currentCorr ends (innerCoupling ends Cᶜ J) ({o} ∆ {innerEnd ends Cᶜ e})
          * clusterProb ends J g C
      ≤ ∑ e ∈ F, c * (currentCorr ends J (({o} ∆ {g}) ∆ edgeSet ends e)
        - currentCorr ends J ({o} ∆ {g}) * currentCorr ends J (edgeSet ends e)) :=
    Finset.sum_le_sum fun e he => sum_edge_le g o e hc0 (hc e he)
  refine le_trans (le_of_eq ?_) h
  simp only [sum_filter, sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]

/-! ### The derivative -/

/-- The couplings equal to `t` on the edges in `F`, and `J` elsewhere. -/
noncomputable def couplingAt (F : Finset E) (J : E → ℝ≥0) (t : ℝ) : E → ℝ≥0 :=
  fun e => if e ∈ F then t.toNNReal else J e

/-- **The derivative of a correlation** with respect to the common coupling `t > 0` of the edges in
`F` is the sum of the truncated correlations with these edges. -/
theorem hasDerivAt_currentCorr (F : Finset E) (J : E → ℝ≥0) (A : Finset V) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => currentCorr ends (couplingAt F J s) A)
      (∑ e ∈ F, (currentCorr ends (couplingAt F J t) (A ∆ edgeSet ends e)
        - currentCorr ends (couplingAt F J t) A
          * currentCorr ends (couplingAt F J t) (edgeSet ends e))) t := by
  set χ : E → (V → ℤˣ) →* ℤˣ := fun e => setChar (edgeSet ends e) with hχ
  set w : ℝ → (V → ℤˣ) → ℝ := fun s σ =>
    Real.exp (∑ e, (if e ∈ F then s else (J e : ℝ)) * signValue (χ e σ)) with hw
  have hcorr : ∀ s, 0 < s → ∀ B : Finset V, currentCorr ends (couplingAt F J s) B
      = (∑ σ, signValue (setChar B σ) * w s σ) / ∑ σ, w s σ := by
    intro s hs B
    have h : ∀ e, (couplingAt F J s e : ℝ) = if e ∈ F then s else (J e : ℝ) := fun e => by
      unfold couplingAt; split
      exacts [Real.coe_toNNReal s hs.le, rfl]
    simp only [currentCorr, characterExpect, characterWeight, h, hw, hχ]
  have hderiv : ∀ σ, HasDerivAt (fun s => w s σ) (w t σ * ∑ e ∈ F, signValue (χ e σ)) t := by
    intro σ
    refine HasDerivAt.exp ?_
    have h : HasDerivAt (fun s => ∑ e, (if e ∈ F then s else (J e : ℝ)) * signValue (χ e σ))
        (∑ e, if e ∈ F then signValue (χ e σ) else 0) t := by
      refine HasDerivAt.fun_sum fun e _ => ?_
      by_cases he : e ∈ F
      · simp only [ite_eq_left he]
        simpa using (hasDerivAt_id t).mul_const (signValue (χ e σ))
      · simp only [ite_eq_right he]
        exact hasDerivAt_const _ _
    rwa [sum_ite_mem, univ_inter] at h
  have hZ : 0 < ∑ σ, w t σ := sum_pos (fun σ _ => Real.exp_pos _) univ_nonempty
  have hN := HasDerivAt.fun_sum (u := univ) fun σ (_ : σ ∈ univ) =>
    (hderiv σ).const_mul (signValue (setChar A σ))
  have hD := HasDerivAt.fun_sum (u := univ) fun σ (_ : σ ∈ univ) => hderiv σ
  have h := hN.div hD hZ.ne'
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [eventually_gt_nhds ht] with s hs
    exact hcorr s hs A
  have hsum1 : ∑ σ, signValue (setChar A σ) * (w t σ * ∑ e ∈ F, signValue (χ e σ))
      = ∑ e ∈ F, ∑ σ, signValue (setChar (A ∆ edgeSet ends e) σ) * w t σ := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => sum_congr rfl fun σ _ => ?_
    rw [← setChar_mul, MonoidHom.mul_apply, map_mul, hχ]
    ring
  have hsum2 : ∑ σ, w t σ * ∑ e ∈ F, signValue (χ e σ)
      = ∑ e ∈ F, ∑ σ, signValue (setChar (edgeSet ends e) σ) * w t σ := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun e _ => sum_congr rfl fun σ _ => mul_comm _ _
  simp only [hcorr t ht, hsum1, hsum2]
  set Z := ∑ σ, w t σ
  set M := ∑ σ, signValue (setChar A σ) * w t σ
  rw [sum_sub_distrib, ← mul_sum, ← sum_div, ← sum_div]
  field_simp [hZ.ne']

end PhysicsMath.Mathematics
