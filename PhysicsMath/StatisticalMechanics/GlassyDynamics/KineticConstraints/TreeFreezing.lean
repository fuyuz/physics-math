module

public import Mathlib.Data.Set.Finite.List
public import PhysicsMath.StatisticalMechanics.GlassyDynamics.KineticConstraints.BetheLattice
public import PhysicsMath.StatisticalMechanics.GlassyDynamics.KineticConstraints.FrozenCore

/-!
# On large trees with a filled boundary the dynamics is not ergodic

The finite tree of depth `n` in which every site above the last level has `k` children, with the
last level as a filled boundary. The root belongs to the frozen core (`FrozenCore.lean`) exactly if
it is frozen in relation to its subtree in the sense of `BetheLattice.lean`. So with the
probability `B_n ≥ B` the root of a randomly filled tree stays filled in every configuration that
legal moves can reach, and every site above the boundary stays filled for ever with a probability
of at least `p B^k`: where the frozen fraction `B` is positive, a positive fraction of the sites
never moves, whatever the size of the tree.

## Physical assumptions (inputs that describe the system)
Sites filled independently with the probability `p`; the constraint of `FrozenCore.lean` with a
filled boundary.

## Main definitions
- `TreeSite k n`, `treeSiteGraph`, `treeBoundary`, `emptySites`

## Main results
- `root_mem_frozenCore_iff`
- `measureReal_root_mem_frozenCore`: the probability is `B_n`
- `frozenFraction_le_measureReal_root_stays_filled`
- `le_measureReal_mem_frozenCore`: every site above the boundary

## References
- M. Sellitto, G. Biroli, C. Toninelli, Europhys. Lett. **69**, 496 (2005)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set unitInterval Relation

namespace PhysicsMath.StatisticalMechanics.GlassyDynamics

open Mathematics

variable {k f n : ℕ} {p : I}

/-- The sites of the tree of depth `n`: words in `Fin k` of length at most `n`. -/
abbrev TreeSite (k n : ℕ) := {w : List (Fin k) // w.length ≤ n}

noncomputable instance : Fintype (TreeSite k n) := (List.finite_length_le (Fin k) n).fintype

/-- The tree: `w` is joined to its children `w ++ [a]`. -/
def treeSiteGraph (k n : ℕ) : SimpleGraph (TreeSite k n) :=
  SimpleGraph.fromRel fun v w => ∃ a, w.1 = v.1 ++ [a]

noncomputable instance : DecidableRel (treeSiteGraph k n).Adj := Classical.decRel _

theorem treeSiteGraph_adj {v w : TreeSite k n} :
    (treeSiteGraph k n).Adj v w ↔ v ≠ w ∧ ((∃ a, w.1 = v.1 ++ [a]) ∨ ∃ a, v.1 = w.1 ++ [a]) :=
  Iff.rfl

/-- The root of the tree. -/
def treeRoot (k n : ℕ) : TreeSite k n := ⟨[], Nat.zero_le n⟩

open Classical in
/-- The boundary: the sites of the last level. -/
noncomputable def treeBoundary (k n : ℕ) : Finset (TreeSite k n) := {v | v.1.length = n}

open Classical in
/-- The empty sites of the finite tree, if `s` is the set of filled sites: the boundary is
filled. -/
noncomputable def emptySites (n : ℕ) (s : Set (List (Fin k))) : Finset (TreeSite k n) :=
  {v | v.1.length < n ∧ v.1 ∉ s}

theorem mem_emptySites {s : Set (List (Fin k))} {v : TreeSite k n} :
    v ∈ emptySites n s ↔ v.1.length < n ∧ v.1 ∉ s := by
  classical
  simp [emptySites]

theorem mem_treeBoundary {v : TreeSite k n} : v ∈ treeBoundary k n ↔ v.1.length = n := by
  classical
  simp [treeBoundary]

/-- The subtree below `w` is frozen at its root. -/
private def RelFrozen (f n : ℕ) (s : Set (List (Fin k))) (w : List (Fin k)) : Prop :=
  (w ++ ·) ⁻¹' s ∈ frozenEvent k f (n - w.length)

private theorem relFrozen_of_length_eq {s : Set (List (Fin k))} {w : List (Fin k)}
    (h : w.length = n) : RelFrozen f n s w := by
  rw [RelFrozen, h, Nat.sub_self]
  exact mem_univ _

private theorem relFrozen_iff {s : Set (List (Fin k))} {w : List (Fin k)} (h : w.length < n) :
    RelFrozen f n s w ↔ w ∈ s ∧ {a : Fin k | ¬RelFrozen f n s (w ++ [a])}.ncard < f := by
  have e : ∀ a : Fin k, (List.cons a) ⁻¹' ((w ++ ·) ⁻¹' s) = ((w ++ [a]) ++ ·) ⁻¹' s := fun a => by
    ext u
    simp
  have hl : ∀ a : Fin k, n - (w ++ [a]).length = n - w.length - 1 := fun a => by
    rw [List.length_append, List.length_singleton, Nat.sub_sub]
  rw [RelFrozen, show n - w.length = n - w.length - 1 + 1 by omega]
  simp only [frozenEvent, mem_ofPred_eq, mem_preimage, List.append_nil, e, RelFrozen, hl]

/-- A site of the subtree of `v` all of whose ancestors down to `v` are frozen. -/
private def Chain (f n : ℕ) (s : Set (List (Fin k))) (v w : List (Fin k)) : Prop :=
  v <+: w ∧ ∀ u, v <+: u → u <+: w → RelFrozen f n s u

/-- The frozen chains below a site `v` form a blocked set, if at most `j < f` neighbours of `v`
lie outside them. -/
private theorem isBlockedSet_chain {s : Set (List (Fin k))} {v : List (Fin k)}
    [DecidablePred fun w : TreeSite k n => Chain f n s v w.1]
    (hv : v.length < n → ∀ x : TreeSite k n, x.1 = v →
      ((treeSiteGraph k n).neighborFinset x
        \ ({w : TreeSite k n | Chain f n s v w.1} : Finset (TreeSite k n))).card < f) :
    IsBlockedSet (treeSiteGraph k n) f (treeBoundary k n) (emptySites n s)
      ({w : TreeSite k n | Chain f n s v w.1} : Finset (TreeSite k n)) := by
  classical
  refine ⟨Finset.disjoint_left.2 fun x hx hE => ?_, fun x hx hB => ?_⟩
  · rw [Finset.mem_filter] at hx
    rw [mem_emptySites] at hE
    have h := hx.2.2 x.1 hx.2.1 (List.prefix_refl _)
    exact hE.2 ((relFrozen_iff hE.1).1 h).1
  rw [Finset.mem_filter] at hx
  have hxn : x.1.length < n := x.2.lt_of_ne fun h => hB (mem_treeBoundary.2 h)
  have hxf := hx.2.2 x.1 hx.2.1 (List.prefix_refl _)
  by_cases hxv : x.1 = v
  · exact hv (hxv ▸ hxn) x hxv
  have hcard := ((relFrozen_iff hxn).1 hxf).2
  -- the neighbours outside are children that are not frozen
  set bad : Finset (Fin k) := {a | ¬RelFrozen f n s (x.1 ++ [a])} with hbad
  have hbadc : bad.card < f := by
    rwa [ncard_eq_toFinset_card',
          show ({a | ¬RelFrozen f n s (x.1 ++ [a])} : Set (Fin k)).toFinset
      = bad by ext; simp [hbad]] at hcard
  set child : Fin k → TreeSite k n := fun a => ⟨x.1 ++ [a], by simp; omega⟩ with hchild
  refine (Finset.card_le_card (t := bad.image child) fun y hy => ?_).trans_lt
    (Finset.card_image_le.trans_lt hbadc)
  rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, treeSiteGraph_adj, Finset.mem_filter] at hy
  obtain ⟨⟨_, h | h⟩, hy⟩ := hy
  · obtain ⟨a, ha⟩ := h
    refine Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hfr => hy ?_⟩,
      Subtype.ext ha.symm⟩
    refine ⟨Finset.mem_univ _, ha ▸ hx.2.1.trans (List.prefix_append _ _), fun u hvu huy => ?_⟩
    rw [ha, List.prefix_concat_iff] at huy
    rcases huy with rfl | huy
    · exact hfr
    · exact hx.2.2 u hvu huy
  · -- the parent is in the set
    obtain ⟨a, ha⟩ := h
    have hvy : v <+: y.1 := by
      have := hx.2.1
      rw [ha, List.prefix_concat_iff] at this
      exact this.resolve_left fun h => hxv (ha.trans h.symm)
    refine absurd ⟨Finset.mem_univ _, hvy, fun u hvu huy => ?_⟩ hy
    exact hx.2.2 u hvu (huy.trans (ha ▸ List.prefix_append _ _))

/-- **The root of the finite tree is in the frozen core exactly if it is frozen in relation to its
subtree.** -/
theorem root_mem_frozenCore_iff (s : Set (List (Fin k))) :
    treeRoot k n ∈ frozenCore (treeSiteGraph k n) f (treeBoundary k n) (emptySites n s)
      ↔ s ∈ frozenEvent k f n := by
  classical
  have h0 : RelFrozen f n s [] ↔ s ∈ frozenEvent k f n := by
    simp [RelFrozen]
  rw [← h0]
  constructor
  · intro hroot
    set C := frozenCore (treeSiteGraph k n) f (treeBoundary k n) (emptySites n s) with hC
    have hCb : IsBlockedSet (treeSiteGraph k n) f (treeBoundary k n) (emptySites n s) C :=
      isBlockedSet_frozenCore
    -- by induction from the boundary: a site of the core below a site of the core is frozen
    have key : ∀ j, ∀ v : TreeSite k n, n - v.1.length = j → v ∈ C →
        (∀ u : TreeSite k n, ∀ a, v.1 = u.1 ++ [a] → u ∈ C) → RelFrozen f n s v.1 := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro v hj hv hpar
        rcases v.2.lt_or_eq with hlt | heq
        swap
        · exact relFrozen_of_length_eq heq
        have hvs : v.1 ∈ s := by
          by_contra h
          exact Finset.disjoint_left.1 hCb.1 hv (mem_emptySites.2 ⟨hlt, h⟩)
        have hcnt := hCb.2 v hv fun h => hlt.ne (mem_treeBoundary.1 h)
        refine (relFrozen_iff hlt).2 ⟨hvs, lt_of_le_of_lt ?_ hcnt⟩
        set child : Fin k → TreeSite k n := fun a => ⟨v.1 ++ [a], by simp; omega⟩ with hchild
        rw [← ncard_coe_finset]
        refine ncard_le_ncard_of_injOn child (fun a ha => ?_) (fun a _ b _ h => ?_)
          (Finset.finite_toSet _)
        · rw [Finset.mem_coe, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, treeSiteGraph_adj]
          refine ⟨⟨fun h => ?_, .inl ⟨a, rfl⟩⟩, fun hc => ha ?_⟩
          · have := congrArg (fun w : TreeSite k n => w.1.length) h
            simp [hchild] at this
          have hl : n - (child a).1.length < j := by
            simp only [hchild, List.length_append, List.length_singleton]
            omega
          refine ih _ hl (child a) rfl hc fun u b hub => ?_
          have : v = u := Subtype.ext (List.append_inj_left' hub rfl)
          exact this ▸ hv
        · have := congrArg Subtype.val h
          simpa [hchild] using this
    exact key _ (treeRoot k n) rfl hroot fun u a h => by simp [treeRoot] at h
  · intro h
    refine (isBlockedSet_chain (v := []) fun _ x hx => ?_).subset_frozenCore ?_
    · -- the root has no parent
      have hxn : x.1.length < n := by rw [hx]; simpa
      have hcard := ((relFrozen_iff (w := []) (by simpa)).1 h).2
      set bad : Finset (Fin k) := {a | ¬RelFrozen f n s [a]} with hbad
      have hbadc : bad.card < f := by
        rwa [ncard_eq_toFinset_card',
          show ({a | ¬RelFrozen f n s ([] ++ [a])} : Set (Fin k)).toFinset = bad by
            ext; simp [hbad]] at hcard
      set child : Fin k → TreeSite k n := fun a => ⟨[a], by simp; omega⟩ with hchild
      refine (Finset.card_le_card (t := bad.image child) fun y hy => ?_).trans_lt
        (Finset.card_image_le.trans_lt hbadc)
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, treeSiteGraph_adj,
        Finset.mem_filter] at hy
      obtain ⟨⟨_, h' | h'⟩, hy⟩ := hy
      · obtain ⟨a, ha⟩ := h'
        rw [hx, List.nil_append] at ha
        refine Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hfr => hy ?_⟩,
          Subtype.ext ha.symm⟩
        refine ⟨Finset.mem_univ _, List.nil_prefix, fun u _ huy => ?_⟩
        rw [ha, ← List.nil_append [a], List.prefix_concat_iff, List.prefix_nil] at huy
        rcases huy with rfl | rfl
        · exact hfr
        · exact h
      · obtain ⟨a, ha⟩ := h'
        rw [hx] at ha
        simp at ha
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, List.nil_prefix, fun u _ hu => ?_⟩
      rw [List.prefix_nil.1 hu]
      exact h

/-- **The probability that the root of the randomly filled tree is in the frozen core** is
`B_n`. -/
theorem measureReal_root_mem_frozenCore (k f n : ℕ) (p : I) :
    setBer((univ : Set (List (Fin k))), p).real {s | treeRoot k n
        ∈ frozenCore (treeSiteGraph k n) f (treeBoundary k n) (emptySites n s)}
      = frozenProbability k f n p := by
  simp only [root_mem_frozenCore_iff, ofPred_mem_eq, frozenProbability]

/-- **Non-ergodicity**: with at least the probability `B` of the infinite tree, the root of the
randomly filled tree of any depth stays filled in every configuration that legal moves reach. -/
theorem frozenFraction_le_measureReal_root_stays_filled (k f n : ℕ) (p : I) :
    frozenFraction k f p ≤ setBer((univ : Set (List (Fin k))), p).real
      {s | ∀ E, ReflTransGen (FacilitatedStep (treeSiteGraph k n) f (treeBoundary k n))
        (emptySites n s) E → treeRoot k n ∉ E} := by
  refine (frozenFraction_le n).trans ?_
  rw [← measureReal_root_mem_frozenCore]
  refine measureReal_mono fun s hs E hE h => ?_
  exact Finset.disjoint_left.1 (disjoint_frozenCore_of_facilitatedReach hE) hs h

/-- **A positive fraction of the sites never moves**: for `f ≥ 2`, every site above the boundary is
in the frozen core with a probability of at least `p B^k`, whatever the depth of the tree. -/
theorem le_measureReal_mem_frozenCore (hf : 2 ≤ f) (v : TreeSite k n)
    (hv : v.1.length < n) (p : I) :
    p * frozenFraction k f p ^ k ≤ setBer((univ : Set (List (Fin k))), p).real
      {s | v ∈ frozenCore (treeSiteGraph k n) f (treeBoundary k n) (emptySites n s)} := by
  classical
  set d := n - v.1.length - 1 with hd
  -- the site is filled and all its children are frozen
  set X : Set (Set (List (Fin k))) :=
    {t | [] ∈ t ∧ {a : Fin k | (List.cons a) ⁻¹' t ∈ frozenEvent k f d} ∈ ({univ} : Set _)}
    with hX
  have hXm : MeasurableSet X := by
    rw [hX, ofPred_and]
    refine (measurableSet_setOf_mem []).inter ?_
    have hm : Measurable fun t : Set (List (Fin k)) =>
        {a : Fin k | (List.cons a) ⁻¹' t ∈ frozenEvent k f d} := by
      refine measurable_set_iff.2 fun a => ?_
      have h : Measurable fun s : Set (List (Fin k)) => (List.cons a) ⁻¹' s :=
        measurable_set_iff.2 fun u => measurable_set_mem (a :: u)
      exact measurableSet_setOfPred.1 (h (measurableSet_frozenEvent k f d))
    exact hm (measurableSet_singleton _)
  have hsub : (fun s => (v.1 ++ ·) ⁻¹' s) ⁻¹' X
      ⊆ {s | v ∈ frozenCore (treeSiteGraph k n) f (treeBoundary k n) (emptySites n s)} := by
    intro s ⟨hvs, hall⟩
    rw [mem_preimage, List.append_nil] at hvs
    have hch : ∀ a, RelFrozen f n s (v.1 ++ [a]) := fun a => by
      have h : a ∈ {a : Fin k | (List.cons a) ⁻¹' ((v.1 ++ ·) ⁻¹' s) ∈ frozenEvent k f d} := by
        rw [mem_singleton_iff.1 hall]
        exact mem_univ _
      have e : (List.cons a) ⁻¹' ((v.1 ++ ·) ⁻¹' s) = ((v.1 ++ [a]) ++ ·) ⁻¹' s := by
        ext u
        simp
      rw [RelFrozen, show n - (v.1 ++ [a]).length = d by
        rw [List.length_append, List.length_singleton, hd, Nat.sub_sub], ← e]
      exact h
    have hvf : RelFrozen f n s v.1 := by
      refine (relFrozen_iff hv).2 ⟨hvs, ?_⟩
      simp only [hch, not_true_eq_false, ofPred_false, ncard_empty]
      omega
    refine (isBlockedSet_chain (v := v.1) fun _ x hx => ?_).subset_frozenCore ?_
    · -- only the parent lies outside
      refine lt_of_le_of_lt (Finset.card_le_one.2 fun y hy z hz => ?_) (by omega : 1 < f)
      have key : ∀ y ∈ (treeSiteGraph k n).neighborFinset x \ ({w | Chain f n s v.1 w.1}
          : Finset (TreeSite k n)), ∃ a, v.1 = y.1 ++ [a] := by
        intro y hy
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, treeSiteGraph_adj,
          Finset.mem_filter] at hy
        obtain ⟨⟨_, h | h⟩, hy⟩ := hy
        · obtain ⟨a, ha⟩ := h
          rw [hx] at ha
          refine absurd ⟨Finset.mem_univ _, ha ▸ List.prefix_append _ _, fun u hvu huy => ?_⟩ hy
          rw [ha, List.prefix_concat_iff] at huy
          rcases huy with rfl | huy
          · exact hch a
          · rw [huy.eq_of_length (le_antisymm huy.length_le hvu.length_le)]
            exact hvf
        · rwa [hx] at h
      obtain ⟨a, ha⟩ := key y hy
      obtain ⟨b, hb⟩ := key z hz
      exact Subtype.ext (List.append_inj_left' (ha.symm.trans hb) rfl)
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, List.prefix_refl _, fun u hvu huv => ?_⟩
      rw [huv.eq_of_length (le_antisymm huv.length_le hvu.length_le)]
      exact hvf
  refine le_trans ?_ (measureReal_mono hsub)
  have hshift : Measurable fun s : Set (List (Fin k)) => (v.1 ++ ·) ⁻¹' s :=
    measurable_set_iff.2 fun u => measurable_set_mem (v.1 ++ u)
  rw [← map_measureReal_apply hshift hXm,
    setBernoulli_map_preimage (List.append_right_injective v.1), preimage_univ, hX,
    setBernoulli_real_root_and_children, setBernoulli_real_singleton _ (subset_univ _) finite_univ,
    Set.sdiff_self, ncard_empty, pow_zero, mul_one, ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ frozenFraction_mem_Icc.1 (frozenFraction_le d) k) p.2.1

end PhysicsMath.StatisticalMechanics.GlassyDynamics
