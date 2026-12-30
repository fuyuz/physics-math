module

public import PhysicsMath.StatisticalMechanics.Percolation.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Set.Finite.List

/-!
# Percolation on the tree: an exactly solved transition

In the tree in which every site has `k` successors, the successors of the root are roots of
independent copies of the tree. So the probability `θ` of an infinite open cluster solves
`θ = 1 - (1 - p θ)^k`, and it is the largest solution in `[0, 1]`. Hence `p_c = 1/k`, and at
`p_c` there is no infinite cluster although the mean cluster size is infinite.

## Physical assumptions
- Bond percolation (`Percolation/Basic.lean`) on the tree with `k` successors at every site. The
  root has `k` neighbours, every other site `k + 1`.

## Main definitions
- `treeGraph k`: the sites are words in `k` letters; `w` is joined to its successors `i :: w`

## Main results
- `theta_tree_eq`: `θ = 1 - (1 - p θ)^k`
- `le_theta_tree_of_le`: `θ` is the largest solution in `[0, 1]`
- `theta_tree_eq_zero_iff`, `criticalProbability_tree`: `p_c = 1/k`, with `θ(p_c) = 0`
- `meanClusterSize_tree`: `χ = (1 - k p)⁻¹`, infinite from `p_c` on

The solution with two successors and the critical exponents are in `TreeExponents.lean`.

## References
- S. R. Broadbent, J. M. Hammersley, Proc. Camb. Philos. Soc. **53**, 629 (1957)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SimpleGraph Set Filter Topology unitInterval
open PhysicsMath.Mathematics
open scoped ENNReal

namespace PhysicsMath.StatisticalMechanics.Percolation

variable {k : ℕ} {p : I} {ω : Set (Sym2 (List (Fin k)))}

/-- The **tree** in which every site has `k` successors: a site is a word in `k` letters, and `w`
is joined to `i :: w`. The root is the empty word. -/
def treeGraph (k : ℕ) : SimpleGraph (List (Fin k)) where
  Adj w v := (∃ i, v = i :: w) ∨ ∃ i, w = i :: v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun w h => by
    rcases h with ⟨i, h⟩ | ⟨i, h⟩ <;> simpa using congrArg List.length h⟩

theorem treeGraph_adj_cons (i : Fin k) (w : List (Fin k)) : (treeGraph k).Adj w (i :: w) :=
  Or.inl ⟨i, rfl⟩

/-- All bonds between the root and `w` are open. -/
def OpenBranch (ω : Set (Sym2 (List (Fin k)))) : List (Fin k) → Prop
  | [] => True
  | i :: w => s(w, i :: w) ∈ ω ∧ OpenBranch ω w

/-- **In a tree the root reaches `w` iff the bonds of the branch to `w` are open.** -/
theorem reachable_root_iff {w : List (Fin k)} :
    (openGraph (treeGraph k) ω).Reachable [] w ↔ OpenBranch ω w := by
  constructor
  · have key : ∀ {a b : List (Fin k)}, (openGraph (treeGraph k) ω).Walk a b →
        OpenBranch ω a → OpenBranch ω b := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons a c b h _ ih =>
        intro ha
        refine ih ?_
        obtain ⟨hadj, hω⟩ := openGraph_adj.1 h
        rcases hadj with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact ⟨hω, ha⟩
        · exact ha.2
    rintro ⟨q⟩
    exact key q trivial
  · induction w with
    | nil => exact fun _ => .rfl
    | cons i w ih =>
      rintro ⟨h, hw⟩
      exact (ih hw).trans (Adj.reachable (openGraph_adj.2 ⟨treeGraph_adj_cons i w, h⟩))

/-- The bonds of the branch from the root to `w`. -/
def branchBonds : List (Fin k) → Finset (Sym2 (List (Fin k)))
  | [] => ∅
  | i :: w => insert s(w, i :: w) (branchBonds w)

theorem openBranch_iff_forall {w : List (Fin k)} :
    OpenBranch ω w ↔ ∀ e ∈ branchBonds w, e ∈ ω := by
  induction w with
  | nil => simp [OpenBranch, branchBonds]
  | cons i w ih => simp [OpenBranch, branchBonds, ih]

private theorem length_le_of_mem_branchBonds {w a : List (Fin k)} {e : Sym2 (List (Fin k))}
    (he : e ∈ branchBonds w) (ha : a ∈ e) : a.length ≤ w.length := by
  induction w with
  | nil => simp [branchBonds] at he
  | cons i w ih =>
    rcases Finset.mem_insert.1 he with rfl | he
    · rcases Sym2.mem_iff.1 ha with rfl | rfl <;> simp
    · exact (ih he).trans (by simp)

theorem card_branchBonds (w : List (Fin k)) : (branchBonds w).card = w.length := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [branchBonds, Finset.card_insert_of_notMem, ih, List.length_cons]
    intro h
    have := length_le_of_mem_branchBonds h (Sym2.mem_mk_right _ _)
    simp at this

theorem branchBonds_subset_edgeSet (w : List (Fin k)) :
    (branchBonds w : Set (Sym2 (List (Fin k)))) ⊆ (treeGraph k).edgeSet := by
  induction w with
  | nil => simp [branchBonds]
  | cons i w ih =>
    rw [branchBonds, Finset.coe_insert]
    exact insert_subset (treeGraph_adj_cons i w) ih

/-- The root is connected to `w` with probability `p` to the length of `w`. -/
theorem bondMeasure_real_connEvent_tree (p : I) (w : List (Fin k)) :
    (bondMeasure (treeGraph k) p).real (connEvent (treeGraph k) [] w) = (p : ℝ) ^ w.length := by
  have : connEvent (treeGraph k) [] w = {ω | ∀ e ∈ branchBonds w, e ∈ ω} :=
    Set.ext fun ω => reachable_root_iff.trans openBranch_iff_forall
  rw [this, bondMeasure, setBernoulli_real_forall_mem (branchBonds_subset_edgeSet w),
    card_branchBonds]

/-! ### The recursion -/

/-- Some branch of length `n` is open. -/
def levelEvent (k n : ℕ) : Set (Set (Sym2 (List (Fin k)))) :=
  {ω | ∃ w : List (Fin k), w.length = n ∧ OpenBranch ω w}

theorem measurableSet_openBranch (w : List (Fin k)) :
    MeasurableSet {ω : Set (Sym2 (List (Fin k))) | OpenBranch ω w} := by
  simp only [openBranch_iff_forall]
  exact measurableSet_setOf_forall_mem _ (branchBonds w).countable_toSet

theorem measurableSet_levelEvent (k n : ℕ) : MeasurableSet (levelEvent k n) := by
  simp only [levelEvent, Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun w => (MeasurableSet.const _).inter (measurableSet_openBranch w)

theorem antitone_levelEvent (k : ℕ) : Antitone (levelEvent k) := by
  refine antitone_nat_of_succ_le fun n ω => ?_
  rintro ⟨w, hw, h⟩
  cases w with
  | nil => simp at hw
  | cons i w => exact ⟨w, by simpa using hw, h.2⟩

private theorem openBranch_drop {w : List (Fin k)} (h : OpenBranch ω w) (m : ℕ) :
    OpenBranch ω (w.drop m) := by
  induction w generalizing m with
  | nil => simpa using h
  | cons i w ih =>
    cases m with
    | zero => exact h
    | succ m => exact ih h.2 m

/-- The root percolates iff there are open branches of every length. -/
theorem percolationEvent_tree (k : ℕ) :
    percolationEvent (treeGraph k) [] = ⋂ n, levelEvent k n := by
  ext ω
  have hcl : cluster (treeGraph k) ω [] = {w | OpenBranch ω w} :=
    Set.ext fun w => reachable_root_iff
  rw [percolationEvent, mem_ofPred_eq, hcl, mem_iInter]
  constructor
  · intro h n
    obtain ⟨w, hw, hn⟩ : ∃ w ∈ {w | OpenBranch ω w}, n ≤ w.length := by
      by_contra hc
      push Not at hc
      exact h ((List.finite_length_le (Fin k) n).subset fun w hw => (hc w hw).le)
    exact ⟨w.drop (w.length - n), by simp; omega, openBranch_drop hw _⟩
  · intro h hfin
    obtain ⟨N, hN⟩ := (hfin.image List.length).bddAbove
    obtain ⟨w, hw, hopen⟩ := h (N + 1)
    have hmem : w ∈ {w | OpenBranch ω w} := hopen
    have := hN (Set.mem_image_of_mem List.length hmem)
    omega

/-- The bonds of the subtree behind the `i`-th successor of the root, moved to the root. -/
private def subtree (i : Fin k) (ω : Set (Sym2 (List (Fin k)))) : Set (Sym2 (List (Fin k))) :=
  Sym2.map (· ++ [i]) ⁻¹' ω

private theorem openBranch_append (i : Fin k) (w : List (Fin k)) :
    OpenBranch ω (w ++ [i]) ↔ s([], [i]) ∈ ω ∧ OpenBranch (subtree i ω) w := by
  induction w with
  | nil => simp [OpenBranch]
  | cons j w ih =>
    simp only [List.cons_append, OpenBranch, ih]
    exact and_left_comm

/-- The event of an open branch of length `n + 1` through the `i`-th successor. -/
private def throughEvent (i : Fin k) (n : ℕ) : Set (Set (Sym2 (List (Fin k)))) :=
  {ω | s([], [i]) ∈ ω} ∩ subtree i ⁻¹' levelEvent k n

private theorem levelEvent_succ (k n : ℕ) :
    levelEvent k (n + 1) = (⋂ i, (throughEvent (k := k) i n)ᶜ)ᶜ := by
  rw [compl_iInter]
  simp only [compl_compl]
  ext ω
  rw [mem_iUnion]
  constructor
  · rintro ⟨w, hw, h⟩
    rcases w.eq_nil_or_concat' with rfl | ⟨v, i, rfl⟩
    · simp at hw
    rw [openBranch_append] at h
    exact ⟨i, h.1, v, by simpa using hw, h.2⟩
  · rintro ⟨i, h1, v, hv, h⟩
    exact ⟨v ++ [i], by simpa using hv, (openBranch_append i v).2 ⟨h1, h⟩⟩

/-- The bonds that `throughEvent i` depends on. -/
private def throughBonds (i : Fin k) : Set (Sym2 (List (Fin k))) :=
  {s([], [i])} ∪ range (Sym2.map (· ++ [i]))

private theorem root_bond_notMem_range (i j : Fin k) :
    s([], [j]) ∉ range (Sym2.map (· ++ [i] : List (Fin k) → List (Fin k))) := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨-, h2⟩
    · simp at h1
    · simp at h2

private theorem pairwise_disjoint_throughBonds :
    Pairwise (Function.onFun Disjoint (throughBonds (k := k))) := by
  intro i j hij
  rw [Function.onFun, throughBonds, throughBonds, disjoint_union_left, disjoint_union_right,
    disjoint_union_right]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [disjoint_singleton]
    intro h
    rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h, -⟩
    · exact hij (by simpa using h)
    · simp at h
  · exact disjoint_singleton_left.2 (root_bond_notMem_range j i)
  · exact disjoint_singleton_right.2 (root_bond_notMem_range i j)
  · rw [Set.disjoint_left]
    rintro _ ⟨e, rfl⟩ ⟨e', he⟩
    induction e using Sym2.ind with
    | _ a b =>
      induction e' using Sym2.ind with
      | _ c d =>
        have key : ∀ u v : List (Fin k), u ++ [j] = v ++ [i] → False := fun u v h =>
          hij (by simpa using (List.append_inj' h rfl).2.symm)
        rcases Sym2.eq_iff.1 he with ⟨h, -⟩ | ⟨h, -⟩ <;> exact key _ _ h

private theorem preimage_edgeSet_tree (i : Fin k) :
    Sym2.map (· ++ [i]) ⁻¹' (treeGraph k).edgeSet = (treeGraph k).edgeSet := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    change (treeGraph k).Adj (a ++ [i]) (b ++ [i]) ↔ (treeGraph k).Adj a b
    simp only [treeGraph, ← List.cons_append, List.append_left_inj]

private theorem real_throughEvent (p : I) (i : Fin k) (n : ℕ) :
    (bondMeasure (treeGraph k) p).real (throughEvent i n)
      = p * (bondMeasure (treeGraph k) p).real (levelEvent k n) := by
  have hm : Measurable (subtree (k := k) i) := measurable_preimage_sym2Map _
  have hbond : MeasurableSet {ω : Set (Sym2 (List (Fin k))) | s([], [i]) ∈ ω} :=
    measurableSet_setOfPred.2 (measurable_set_mem _)
  have hdet : DeterminedBy {s([], [i])} {ω : Set (Sym2 (List (Fin k))) | s([], [i]) ∈ ω} :=
    fun a b h => by simpa using Set.ext_iff.1 h s([], [i])
  have hsub : DeterminedBy (range (Sym2.map (· ++ [i]))) (subtree i ⁻¹' levelEvent k n) :=
    determinedBy_preimage_preimage _ _
  have h1 : (bondMeasure (treeGraph k) p).real {ω | s([], [i]) ∈ ω} = p := by
    have := setBernoulli_real_forall_mem (u := (treeGraph k).edgeSet) (F := {s([], [i])})
      (by simpa using treeGraph_adj_cons i []) p
    unfold bondMeasure
    simpa using this
  have h2 : (bondMeasure (treeGraph k) p).real (subtree i ⁻¹' levelEvent k n)
      = (bondMeasure (treeGraph k) p).real (levelEvent k n) := by
    have hinj : Function.Injective (· ++ [i] : List (Fin k) → List (Fin k)) :=
      List.append_left_injective _
    rw [measureReal_def, measureReal_def, ← Measure.map_apply hm (measurableSet_levelEvent k n),
      bondMeasure]
    unfold subtree
    rw [setBernoulli_map_preimage (Sym2.map.injective hinj),
      preimage_edgeSet_tree]
  rw [throughEvent, bondMeasure, setBernoulli_real_inter_of_disjoint hbond
    (hm (measurableSet_levelEvent k n)) hdet hsub
    (disjoint_singleton_left.2 (root_bond_notMem_range i i)), ← bondMeasure, h1, h2]

/-- **The recursion** `a_{n+1} = 1 - (1 - p a_n)^k` for the probability of an open branch of
length `n`. -/
theorem real_levelEvent_succ (p : I) (n : ℕ) :
    (bondMeasure (treeGraph k) p).real (levelEvent k (n + 1))
      = 1 - (1 - p * (bondMeasure (treeGraph k) p).real (levelEvent k n)) ^ k := by
  have hm : ∀ i : Fin k, MeasurableSet (throughEvent i n) := fun i =>
    (measurableSet_setOfPred.2 (measurable_set_mem _)).inter
      (measurable_preimage_sym2Map _ (measurableSet_levelEvent k n))
  have hdet : ∀ i : Fin k, DeterminedBy (throughBonds i) (throughEvent i n)ᶜ := fun i => by
    refine (DeterminedBy.inter (E := throughBonds i) ?_ ?_).compl
    · exact DeterminedBy.mono (E := {s([], [i])})
        (fun a b h => by simpa using Set.ext_iff.1 h s([], [i])) subset_union_left
    · exact (determinedBy_preimage_preimage _ _).mono subset_union_right
  have hprod := setBernoulli_real_biInter (u := (treeGraph k).edgeSet) (p := p)
    (Finset.univ : Finset (Fin k)) (fun i _ => (hm i).compl) (fun i _ => hdet i)
    (pairwise_disjoint_throughBonds.set_pairwise _)
  simp only [Finset.mem_univ, iInter_true] at hprod
  rw [levelEvent_succ, probReal_compl_eq_one_sub (MeasurableSet.iInter fun i => (hm i).compl),
    bondMeasure, hprod]
  have h := fun i : Fin k => real_throughEvent p i n
  simp only [bondMeasure] at h ⊢
  simp only [probReal_compl_eq_one_sub (hm _), h, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

theorem tendsto_levelEvent (p : I) :
    Tendsto (fun n => (bondMeasure (treeGraph k) p).real (levelEvent k n)) atTop
      (𝓝 (theta (treeGraph k) p [])) := by
  have h := tendsto_measure_iInter_atTop (μ := bondMeasure (treeGraph k) p)
    (s := levelEvent k) (fun n => (measurableSet_levelEvent k n).nullMeasurableSet)
    (antitone_levelEvent k) ⟨0, measure_ne_top _ _⟩
  rw [theta, percolationEvent_tree]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h

/-- **The equation of the percolation probability**: `θ = 1 - (1 - p θ)^k`. -/
theorem theta_tree_eq (k : ℕ) (p : I) :
    theta (treeGraph k) p [] = 1 - (1 - p * theta (treeGraph k) p []) ^ k := by
  refine tendsto_nhds_unique ((tendsto_levelEvent (k := k) p).comp (tendsto_add_atTop_nat 1)) ?_
  simp only [Function.comp_def, real_levelEvent_succ]
  exact tendsto_const_nhds.sub ((tendsto_const_nhds.sub
    (tendsto_const_nhds.mul (tendsto_levelEvent p))).pow k)

/-- **`θ` is the largest solution**: every `x ≤ 1` with `x ≤ 1 - (1 - p x)^k` is at most
`θ`. -/
theorem le_theta_tree_of_le {x : ℝ} (h1 : x ≤ 1) (hx : x ≤ 1 - (1 - p * x) ^ k) :
    x ≤ theta (treeGraph k) p [] := by
  refine ge_of_tendsto' (tendsto_levelEvent p) fun n => ?_
  induction n with
  | zero =>
    have : levelEvent k 0 = univ := eq_univ_of_forall fun ω => ⟨[], rfl, trivial⟩
    rw [this, probReal_univ]
    exact h1
  | succ n ih =>
    rw [real_levelEvent_succ]
    refine hx.trans (sub_le_sub_left (pow_le_pow_left₀ ?_ ?_ k) 1)
    · exact sub_nonneg.2 ((mul_le_of_le_one_right p.2.1 measureReal_le_one).trans p.2.2)
    · exact sub_le_sub_left (mul_le_mul_of_nonneg_left ih p.2.1) 1

/-! ### The critical point -/

/-- `(1 - y)^k ≤ 1/(1 + k y)` for `y ∈ [0, 1]`. -/
private theorem pow_one_sub_mul_le_one {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) (k : ℕ) :
    (1 - y) ^ k * (1 + k * y) ≤ 1 := by
  have h : 1 + k * y ≤ (1 + y) ^ k := one_add_mul_le_pow (by linarith) k
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg (by linarith) k)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)

/-- **Percolation for `k p > 1`**: `θ ≥ (k p - 1)/(k p)`. -/
theorem le_theta_tree (h : 1 < (k : ℝ) * p) :
    ((k : ℝ) * p - 1) / (k * p) ≤ theta (treeGraph k) p [] := by
  have hkp : 0 < (k : ℝ) * p := one_pos.trans h
  set x : ℝ := ((k : ℝ) * p - 1) / (k * p) with hx
  have hx0 : 0 ≤ x := div_nonneg (by linarith) hkp.le
  have hx1 : x ≤ 1 := (div_le_one hkp).2 (by linarith)
  refine le_theta_tree_of_le hx1 ?_
  have h1 := pow_one_sub_mul_le_one (mul_nonneg p.2.1 hx0) 
    ((mul_le_of_le_one_right p.2.1 hx1).trans p.2.2) k
  have h2 : 1 + (k : ℝ) * (p * x) = k * p := by
    rw [← mul_assoc, hx, mul_div_cancel₀ _ hkp.ne']; ring
  rw [h2, ← le_div_iff₀ hkp] at h1
  have h3 : x = 1 - 1 / (k * p) := by rw [hx, sub_div, div_self hkp.ne']
  linarith

/-- **No percolation for `k p ≤ 1`**, except on the line with every bond open. -/
theorem theta_tree_eq_zero (h : (k : ℝ) * p ≤ 1) (hp : (p : ℝ) < 1) :
    theta (treeGraph k) p [] = 0 := by
  set t := theta (treeGraph k) p [] with ht
  by_contra h0
  have ht0 : 0 < t := lt_of_le_of_ne (theta_nonneg _ _ _) (Ne.symm h0)
  have ht1 : t ≤ 1 := theta_le_one _ _ _
  have heq : t = 1 - (1 - p * t) ^ k := theta_tree_eq k p
  have hp0 : 0 < (p : ℝ) := by
    refine p.2.1.lt_of_ne' fun hp0 => ?_
    rw [hp0] at heq
    simp at heq
    exact h0 heq
  have hy0 : 0 < p * t := mul_pos hp0 ht0
  have hy1 : p * t < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hp0.le ht1) hp
  -- Bernoulli's inequality, strict from the second successor on.
  obtain _ | _ | m := k
  · simp at heq; exact h0 heq
  · rw [pow_one] at heq
    have : t * (1 - p) = 0 := by linear_combination heq
    rcases mul_eq_zero.1 this with h | h
    · exact h0 h
    · linarith
  · have hb : 1 - ((m + 1 : ℕ) : ℝ) * (p * t) ≤ (1 - p * t) ^ (m + 1) := by
      have := one_add_mul_le_pow (a := -(p * t : ℝ)) (by linarith) (m + 1)
      simpa [← sub_eq_add_neg] using this
    have hs : 1 - ((m + 2 : ℕ) : ℝ) * (p * t) < (1 - p * t) ^ (m + 2) := by
      have h2 := mul_le_mul_of_nonneg_right hb (by linarith : (0 : ℝ) ≤ 1 - p * t)
      rw [← pow_succ] at h2
      refine lt_of_lt_of_le ?_ h2
      push_cast
      nlinarith [mul_pos (mul_pos hy0 hy0) (by positivity : (0 : ℝ) < m + 1)]
    have h3 : ((m + 2 : ℕ) : ℝ) * p * t ≤ t := mul_le_of_le_one_left ht0.le h
    rw [mul_assoc] at h3
    linarith

theorem theta_tree_eq_zero_iff (hp : (p : ℝ) < 1) :
    theta (treeGraph k) p [] = 0 ↔ (k : ℝ) * p ≤ 1 := by
  refine ⟨fun h0 => ?_, fun h => theta_tree_eq_zero h hp⟩
  by_contra h
  push Not at h
  have := le_theta_tree h
  rw [h0] at this
  exact this.not_gt (div_pos (by linarith) (by linarith))

/-- **The critical probability of the tree** with `k` successors is `1/k`. -/
theorem criticalProbability_tree (hk : k ≠ 0) :
    criticalProbability (treeGraph k) [] = (k : ℝ)⁻¹ := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
  have hinv : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1
  refine criticalProbability_eq_of ⟨inv_nonneg.2 hk0.le, hinv⟩ (fun p hp => ?_) fun p hp => ?_
  · refine theta_tree_eq_zero ?_ (hp.trans_le hinv)
    have := mul_le_mul_of_nonneg_left hp.le hk0.le
    rwa [mul_inv_cancel₀ hk0.ne'] at this
  · have h : 1 < (k : ℝ) * p := by
      have := mul_lt_mul_of_pos_left hp hk0
      rwa [mul_inv_cancel₀ hk0.ne'] at this
    exact (div_pos (by linarith) (by linarith)).trans_le (le_theta_tree h)

/-! ### The mean cluster size -/

/-- **The mean cluster size** is `1/(1 - k p)`; it is infinite for `k p ≥ 1`. -/
theorem meanClusterSize_tree (k : ℕ) (p : I) :
    meanClusterSize (treeGraph k) p [] = (1 - (k : ℝ≥0∞) * ENNReal.ofReal p)⁻¹ := by
  have h : ∀ w : List (Fin k), bondMeasure (treeGraph k) p (connEvent (treeGraph k) [] w)
      = ENNReal.ofReal p ^ w.length := fun w => by
    rw [← ofReal_measureReal (measure_ne_top _ _), bondMeasure_real_connEvent_tree,
      ENNReal.ofReal_pow p.2.1]
  have hlevel : ∀ n : ℕ, ∑' v : List.Vector (Fin k) n, ENNReal.ofReal p ^ v.toList.length
      = ((k : ℝ≥0∞) * ENNReal.ofReal p) ^ n := fun n => by
    simp only [List.Vector.toList_length, tsum_fintype, Finset.sum_const, Finset.card_univ,
      card_vector, Fintype.card_fin, nsmul_eq_mul, mul_pow, Nat.cast_pow]
  rw [meanClusterSize, tsum_congr h, ← ENNReal.tsum_geometric,
    ← (Equiv.sigmaFiberEquiv (List.length : List (Fin k) → ℕ)).tsum_eq
      fun w => ENNReal.ofReal p ^ w.length, tsum_sigma']
  exact tsum_congr hlevel

end PhysicsMath.StatisticalMechanics.Percolation
