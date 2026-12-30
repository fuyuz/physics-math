module

public import PhysicsMath.StatisticalMechanics.Sandpiles.Burning

/-!
# Recurrent configurations and spanning trees

Let `Δ` be symmetric with the entries `0` and `-1` off the diagonal: the Laplacian of a graph on
the sites together with one more vertex, the sink, to which the site `x` has `∑_y Δ x y` edges.
There are as many recurrent configurations as spanning trees of this graph. With the count of the
recurrent configurations this is the matrix-tree theorem of Kirchhoff: there are `det Δ` spanning
trees.

A spanning tree is described by its edges towards the sink: one edge at every site, such that
following them leads from every site to the sink. The proof compares, for every assignment of
distances to the sites, the trees with these distances and the configurations that burn at these
times.

## Physical assumptions
The rule of toppling of `Toppling.lean` and the assumption that an avalanche is over before the
next grain is added. Both are inputs that describe a model.

## Main definitions
- `SinkEdge Δ x`: the edges at the site `x`
- `IsSinkTree f`: the edges `f` form a spanning tree

## Main results
- `nonempty_recurrentConfigs_equiv_sinkTree`: the correspondence
- `card_sinkTree`: **the matrix-tree theorem**, there are `det Δ` spanning trees

## References
- G. Kirchhoff, *Ueber die Auflösung der Gleichungen, auf welche man bei der Untersuchung der
  linearen Vertheilung galvanischer Ströme geführt wird*, Ann. Phys. **148**, 497 (1847)
- S. N. Majumdar, D. Dhar, *Equivalence between the Abelian sandpile model and the q→0 limit of
  the Potts model*, Physica A **185**, 129 (1992)
-/

@[expose] public section

open Finset Matrix

namespace PhysicsMath.StatisticalMechanics.Sandpiles

variable {V : Type*} [Fintype V] [DecidableEq V] {Δ : Matrix V V ℤ} {hΔ : IsTopplingMatrix Δ}

/-- The neighbours of the site `x`. -/
def neighbours (Δ : Matrix V V ℤ) (x : V) : Finset V := univ.filter fun y => y ≠ x ∧ Δ x y < 0

/-- The edges at the site `x`: one to each neighbour and `∑_y Δ x y` edges to the sink. -/
abbrev SinkEdge (Δ : Matrix V V ℤ) (x : V) := neighbours Δ x ⊕ Fin (∑ y, Δ x y).toNat

/-- One step along the chosen edges towards the sink, which is `none`. -/
def sinkStep (f : ∀ x, SinkEdge Δ x) : Option V → Option V
  | none => none
  | some x => Sum.elim (fun y => some y.1) (fun _ => none) (f x)

/-- One edge at every site forms a **spanning tree** if following the edges leads from every site
to the sink. -/
def IsSinkTree (f : ∀ x, SinkEdge Δ x) : Prop := ∀ x, ∃ n, (sinkStep f)^[n] (some x) = none

/-- The edges at `x` that lead one step closer to the sink, for the distances `d`: `d x = 0` for
the sites next to the sink. -/
private def layerEdges (d : V → ℕ) (x : V) : Finset (SinkEdge Δ x) :=
  (univ.filter fun y : neighbours Δ x => d x = d y.1 + 1).disjSum (if d x = 0 then univ else ∅)

private theorem inl_mem_layerEdges {d : V → ℕ} {x : V} {y : neighbours Δ x} :
    Sum.inl y ∈ layerEdges (Δ := Δ) d x ↔ d x = d y.1 + 1 := by
  simp [layerEdges]

private theorem inr_mem_layerEdges {d : V → ℕ} {x : V} {i : Fin (∑ y, Δ x y).toNat} :
    Sum.inr i ∈ layerEdges (Δ := Δ) d x ↔ d x = 0 := by
  unfold layerEdges
  rw [inr_mem_disjSum]
  split_ifs with h <;> simp [h]

private theorem iterate_of_mem_layerEdges {d : V → ℕ} {f : ∀ x, SinkEdge Δ x}
    (h : ∀ x, f x ∈ layerEdges d x) (x : V) :
    (sinkStep f)^[d x + 1] (some x) = none ∧ ∀ n ≤ d x, (sinkStep f)^[n] (some x) ≠ none := by
  induction hk : d x generalizing x with
  | zero =>
    have h' := h x
    refine ⟨?_, fun n hn => by simp [Nat.le_zero.1 hn]⟩
    rcases e : f x with y | i
    · rw [e, inl_mem_layerEdges] at h'
      omega
    · simp [sinkStep, e]
  | succ k ih =>
    have h' := h x
    rcases e : f x with y | i
    swap
    · rw [e, inr_mem_layerEdges] at h'
      omega
    rw [e, inl_mem_layerEdges] at h'
    have hy : d y.1 = k := by omega
    have hs : sinkStep f (some x) = some y.1 := by simp [sinkStep, e]
    obtain ⟨h1, h2⟩ := ih y.1 hy
    refine ⟨by rw [Function.iterate_succ_apply, hs, h1], fun n hn => ?_⟩
    cases n with
    | zero => simp
    | succ n =>
      rw [Function.iterate_succ_apply, hs]
      exact h2 n (by omega)

/-- The trees with the distances `d` are those that use only edges one step closer to the sink. -/
private theorem exists_layer_iff (f : ∀ x, SinkEdge Δ x) (d : V → ℕ) :
    (∀ x, f x ∈ layerEdges d x)
      ↔ ∀ x, (sinkStep f)^[d x + 1] (some x) = none
        ∧ ∀ n ≤ d x, (sinkStep f)^[n] (some x) ≠ none := by
  refine ⟨iterate_of_mem_layerEdges, fun h x => ?_⟩
  have h1 := (h x).1
  have h2 := (h x).2
  rw [Function.iterate_succ_apply] at h1
  rcases e : f x with y | i
  swap
  · have hs : sinkStep f (some x) = none := by simp [sinkStep, e]
    rw [inr_mem_layerEdges]
    by_contra h0
    exact h2 1 (Nat.one_le_iff_ne_zero.2 h0) hs
  have hs : sinkStep f (some x) = some y.1 := by simp [sinkStep, e]
  rw [hs] at h1
  have h3 := (h y.1).1
  have h4 := (h y.1).2
  -- both distances are first passage times
  have le1 : d y.1 + 1 ≤ d x := by
    by_contra hc
    exact h4 (d x) (by omega) h1
  have le2 : d x ≤ d y.1 + 1 := by
    by_contra hc
    exact h2 (d y.1 + 2) (by omega) (by rw [Function.iterate_succ_apply, hs, h3])
  rw [inl_mem_layerEdges]
  exact le_antisymm le2 le1

/-- The number of neighbours of `x` that have not burnt before the time `k`, if the site `y` burns
at the time `d y`. -/
private def unburnt (Δ : Matrix V V ℤ) (d : V → ℕ) (x : V) (k : ℕ) : ℕ :=
  ((neighbours Δ x).filter fun y => k ≤ d y).card

/-- One more than the largest number of grains of a site that burns at the time `d x`. -/
private def burnBound (Δ : Matrix V V ℤ) (d : V → ℕ) (x : V) : ℤ :=
  if d x = 0 then Δ x x else unburnt Δ d x (d x - 1)

/-- The configuration `η` burns at the times `d`. -/
private def Burns (Δ : Matrix V V ℤ) (d : V → ℕ) (η : V → ℤ) : Prop :=
  ∀ x, (unburnt Δ d x (d x) : ℤ) ≤ η x ∧ η x < burnBound Δ d x

private theorem diag_eq (h01 : ∀ x y, x ≠ y → -1 ≤ Δ x y) (hΔ : IsTopplingMatrix Δ) (x : V) :
    Δ x x = (∑ y, Δ x y) + (neighbours Δ x).card := by
  have h : ∑ y ∈ univ.erase x, Δ x y = -((neighbours Δ x).card : ℤ) := by
    have e : neighbours Δ x = (univ.erase x).filter fun y => Δ x y < 0 := by
      ext y
      simp [neighbours]
    rw [e, card_filter, Nat.cast_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun y hy => ?_
    have hne := (ne_of_mem_erase hy).symm
    have := h01 x y hne
    have := hΔ.offDiag_nonpos x y hne
    split_ifs <;> omega
  rw [← add_sum_erase _ _ (mem_univ x), h]
  omega

private theorem sum_neg_eq_card (h01 : ∀ x y, x ≠ y → -1 ≤ Δ x y) (hΔ : IsTopplingMatrix Δ)
    (hs : Δ.IsSymm) (F : Finset V) (x : V) :
    ∑ y ∈ F.erase x, -Δ y x = ((neighbours Δ x).filter (· ∈ F)).card := by
  have e : (neighbours Δ x).filter (· ∈ F) = (F.erase x).filter fun y => Δ x y < 0 := by
    ext y
    simp only [neighbours, mem_filter, mem_univ, true_and, mem_erase]
    tauto
  rw [e, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun y hy => ?_
  have hne := (ne_of_mem_erase hy).symm
  have := h01 x y hne
  have := hΔ.offDiag_nonpos x y hne
  rw [hs.apply x y]
  split_ifs <;> omega

private theorem unburnt_anti (d : V → ℕ) (x : V) {k l : ℕ} (h : k ≤ l) :
    unburnt Δ d x l ≤ unburnt Δ d x k :=
  card_le_card (monotone_filter_right _ fun _ _ hy => h.trans hy)

/-- A configuration burns at only one set of times. -/
private theorem Burns.unique {d d' : V → ℕ} {η : V → ℤ} (h : Burns Δ d η) (h' : Burns Δ d' η) :
    d = d' := by
  have key : ∀ k x, d x = k ↔ d' x = k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have hlt : ∀ y, k ≤ d y ↔ k ≤ d' y := fun y => by
        rw [← not_iff_not, not_le, not_le]
        exact ⟨fun hy => by rw [(ih _ hy y).1 rfl]; exact hy,
          fun hy => by rw [(ih _ hy y).2 rfl]; exact hy⟩
      have hN : ∀ x, unburnt Δ d x k = unburnt Δ d' x k := fun x => by
        simp only [unburnt, hlt]
      have one : ∀ (e e' : V → ℕ), Burns Δ e η → Burns Δ e' η →
          (∀ x, unburnt Δ e x k = unburnt Δ e' x k) → ∀ x, e x = k → k ≤ e' x → e' x = k := by
        intro e e' he he' hN x hx hle
        by_contra hne
        have h1 := (he x).1
        have h2 := (he' x).2
        rw [hx, hN] at h1
        rw [burnBound, ite_eq_right (by omega)] at h2
        have := unburnt_anti (Δ := Δ) e' x (show k ≤ e' x - 1 by omega)
        omega
      exact fun x => ⟨fun hx => one d d' h h' hN x hx ((hlt x).1 hx.ge),
        fun hx => one d' d h' h (fun z => (hN z).symm) x hx ((hlt x).2 hx.ge)⟩
  funext x
  exact ((key (d x) x).1 rfl).symm

/-- The recurrent configurations are those that burn at some times. -/
private theorem isRecurrent_iff_exists_burns (h01 : ∀ x y, x ≠ y → -1 ≤ Δ x y) (hs : Δ.IsSymm)
    (η : StableConfig Δ) : IsRecurrent hΔ η ↔ ∃ d, Burns Δ d η := by
  have hT : IsTopplingMatrix Δᵀ := hs.symm ▸ hΔ
  rw [isRecurrent_iff_burning hT]
  simp only [sum_neg_eq_card h01 hΔ hs]
  constructor
  swap
  · rintro ⟨d, hd⟩ F hF
    obtain ⟨x, hx, hmin⟩ := exists_min_image F d hF
    refine ⟨x, hx, le_trans ?_ (hd x).1⟩
    exact_mod_cast card_le_card (s := (neighbours Δ x).filter (· ∈ F))
      (monotone_filter_right _ fun y _ hy => hmin y hy)
  intro h
  -- burn in rounds
  set burnt : ℕ → Finset V := fun k => Nat.rec ∅ (fun _ B => B ∪ univ.filter fun x =>
    (((neighbours Δ x).filter (· ∈ Bᶜ)).card : ℤ) ≤ (η : V → ℤ) x) k with hburnt
  have hsucc : ∀ k, burnt (k + 1) = burnt k ∪ univ.filter fun x =>
      (((neighbours Δ x).filter (· ∈ (burnt k)ᶜ)).card : ℤ) ≤ (η : V → ℤ) x := fun k => rfl
  have hzero : burnt 0 = ∅ := rfl
  have hmono : Monotone burnt := monotone_nat_of_le_succ fun k => by
    rw [hsucc]
    exact subset_union_left
  have hcard : ∀ k, min k (Fintype.card V) ≤ (burnt k).card := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rcases (burnt k)ᶜ.eq_empty_or_nonempty with he | hne
      · rw [compl_eq_empty_iff] at he
        have := card_le_card (hmono (Nat.le_add_right k 1))
        rw [he, card_univ] at this
        omega
      obtain ⟨x, hx, hle⟩ := h _ hne
      have hlt : (burnt k).card < (burnt (k + 1)).card := by
        refine card_lt_card ⟨hmono (Nat.le_add_right k 1), fun hsub => ?_⟩
        refine mem_compl.1 hx (hsub ?_)
        rw [hsucc]
        exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hle⟩)
      omega
  have hex : ∀ x, ∃ k, x ∈ burnt (k + 1) := fun x => by
    refine ⟨Fintype.card V, ?_⟩
    have h1 := hcard (Fintype.card V)
    rw [min_self] at h1
    exact hmono (Nat.le_succ _) (eq_univ_of_card _ (le_antisymm (card_le_univ _) h1) ▸ mem_univ x)
  set d : V → ℕ := fun x => Nat.find (hex x) with hd
  have hmem : ∀ x k, x ∈ (burnt k)ᶜ ↔ k ≤ d x := fun x k => by
    rw [mem_compl]
    cases k with
    | zero => simp [hzero]
    | succ k =>
      rw [Nat.succ_le_iff]
      refine ⟨fun hx => ?_, fun h hx => Nat.find_min (hex x) h hx⟩
      by_contra hc
      exact hx (hmono (show d x + 1 ≤ k + 1 by omega) (Nat.find_spec (hex x)))
  have hN : ∀ x k, ((neighbours Δ x).filter (· ∈ (burnt k)ᶜ)).card = unburnt Δ d x k :=
      fun x k => by
    simp only [unburnt, hmem]
  refine ⟨d, fun x => ⟨?_, ?_⟩⟩
  · have h1 : x ∈ burnt (d x + 1) := Nat.find_spec (hex x)
    rw [hsucc, mem_union] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 (mem_compl.1 ((hmem x (d x)).2 le_rfl))
    · rw [mem_filter, hN] at h1
      exact h1.2
  · unfold burnBound
    split_ifs with h0
    · exact η.isStable x
    have h1 : x ∉ burnt (d x) := mem_compl.1 ((hmem x (d x)).2 le_rfl)
    rw [show d x = d x - 1 + 1 by omega, hsucc, mem_union, not_or, mem_filter, not_and, hN] at h1
    have := h1.2 (mem_univ x)
    omega

/-- There are as many numbers of grains that burn at the time `d x` as edges one step closer to
the sink. -/
private theorem card_layerEdges (h01 : ∀ x y, x ≠ y → -1 ≤ Δ x y) (hΔ : IsTopplingMatrix Δ)
    (d : V → ℕ) (x : V) :
    (layerEdges (Δ := Δ) d x).card
      = (Ico (unburnt Δ d x (d x) : ℤ) (burnBound Δ d x)).card := by
  have h : (layerEdges (Δ := Δ) d x).card
      = ((neighbours Δ x).filter fun y => d x = d y + 1).card
        + if d x = 0 then (∑ y, Δ x y).toNat else 0 := by
    rw [layerEdges, card_disjSum]
    congr 1
    · rw [card_filter, card_filter]
      exact sum_coe_sort (neighbours Δ x) fun y => if d x = d y + 1 then 1 else 0
    · split_ifs <;> simp
  rw [h, Int.card_Ico, burnBound]
  split_ifs with h0
  · have h1 : ((neighbours Δ x).filter fun y => d x = d y + 1) = ∅ :=
      filter_eq_empty_iff.2 fun y _ => by omega
    have h2 : unburnt Δ d x (d x) = (neighbours Δ x).card := by
      rw [unburnt, h0, filter_true_of_mem fun _ _ => Nat.zero_le _]
    have := diag_eq h01 hΔ x
    rw [h1, card_empty, h2]
    omega
  have h1 : unburnt Δ d x (d x - 1)
      = ((neighbours Δ x).filter fun y => d x = d y + 1).card + unburnt Δ d x (d x) := by
    have e : (neighbours Δ x).filter (fun y => d x - 1 ≤ d y)
        = (neighbours Δ x).filter (fun y => d x = d y + 1)
          ∪ (neighbours Δ x).filter fun y => d x ≤ d y := by
      rw [← filter_or]
      exact filter_congr fun y _ => by omega
    rw [unburnt, unburnt, e, card_union_of_disjoint]
    exact disjoint_filter.2 fun y _ h => by omega
  omega

/-- **Recurrent configurations correspond one to one to spanning trees** of the graph with the
sink. -/
theorem nonempty_recurrentConfigs_equiv_sinkTree (hΔ : IsTopplingMatrix Δ) (hs : Δ.IsSymm)
    (h01 : ∀ x y, x ≠ y → -1 ≤ Δ x y) :
    Nonempty (recurrentConfigs hΔ ≃ {f : ∀ x, SinkEdge Δ x // IsSinkTree f}) := by
  classical
  -- the times of burning and the distances to the sink
  have htime : ∀ η : recurrentConfigs hΔ, ∃ d, Burns Δ d η.1 := fun η =>
    (isRecurrent_iff_exists_burns h01 hs η.1).1 (mem_recurrentConfigs.1 η.2)
  have hdist : ∀ f : {f : ∀ x, SinkEdge Δ x // IsSinkTree f}, ∃ d : V → ℕ,
      ∀ x, f.1 x ∈ layerEdges d x := fun f => by
    refine ⟨fun x => Nat.find (f.2 x) - 1, (exists_layer_iff _ _).2 fun x => ?_⟩
    have hpos : Nat.find (f.2 x) ≠ 0 := fun h => by
      have := Nat.find_spec (f.2 x)
      rw [h] at this
      simp at this
    refine ⟨?_, fun n hn => Nat.find_min (f.2 x) (by omega)⟩
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hpos)]
    exact Nat.find_spec (f.2 x)
  choose τ hτ using htime
  choose δ hδ using hdist
  refine ⟨Equiv.ofFiberEquiv (f := τ) (g := δ) fun d => Fintype.equivOfCardEq ?_⟩
  have hR : Fintype.card {η // τ η = d}
      = (Fintype.piFinset fun x => Ico (unburnt Δ d x (d x) : ℤ) (burnBound Δ d x)).card := by
    refine card_bij (s := univ) (fun η _ => ((η.1.1 : StableConfig Δ) : V → ℤ))
      (fun η _ => ?_) (fun η _ θ _ h => ?_) fun η hη => ?_
    · have h := hτ η.1
      rw [η.2] at h
      exact Fintype.mem_piFinset.2 fun x => mem_Ico.2 (h x)
    · exact Subtype.ext (Subtype.ext (Subtype.ext h))
    · have hb : Burns Δ d η := fun x => mem_Ico.1 (Fintype.mem_piFinset.1 hη x)
      have hmem : η ∈ stableConfigs Δ := by
        refine mem_stableConfigs.2 ⟨fun x => (Int.natCast_nonneg _).trans (hb x).1, fun x => ?_⟩
        refine (hb x).2.trans_le ?_
        unfold burnBound
        split_ifs
        · exact le_rfl
        · have h1 : unburnt Δ d x (d x - 1) ≤ (neighbours Δ x).card := card_filter_le _ _
          have := diag_eq h01 hΔ x
          have := hΔ.rowSum_nonneg x
          omega
      have hrec : IsRecurrent hΔ ⟨η, hmem⟩ :=
        (isRecurrent_iff_exists_burns h01 hs _).2 ⟨d, hb⟩
      set θ : recurrentConfigs hΔ := ⟨⟨η, hmem⟩, mem_recurrentConfigs.2 hrec⟩ with hθ
      exact ⟨⟨θ, (hτ θ).unique hb⟩, mem_univ _, rfl⟩
  have hF : Fintype.card {f // δ f = d} = (Fintype.piFinset (layerEdges (Δ := Δ) d)).card := by
    refine card_bij (s := univ) (fun f _ => f.1.1) (fun f _ => ?_)
      (fun f _ g _ h => Subtype.ext (Subtype.ext h)) fun f hf => ?_
    · have h := hδ f.1
      rw [f.2] at h
      exact Fintype.mem_piFinset.2 h
    · have h : ∀ x, f x ∈ layerEdges d x := Fintype.mem_piFinset.1 hf
      have htree : IsSinkTree f := fun x => ⟨_, (iterate_of_mem_layerEdges h x).1⟩
      refine ⟨⟨⟨f, htree⟩, funext fun x => ?_⟩, mem_univ _, rfl⟩
      have h1 := (exists_layer_iff _ _).1 h x
      have h2 := (exists_layer_iff _ _).1 (hδ ⟨f, htree⟩) x
      have le1 : δ ⟨f, htree⟩ x ≤ d x := by
        by_contra hc
        exact h2.2 (d x + 1) (by omega) h1.1
      have le2 : d x ≤ δ ⟨f, htree⟩ x := by
        by_contra hc
        exact h1.2 (δ ⟨f, htree⟩ x + 1) (by omega) h2.1
      exact le_antisymm le1 le2
  rw [hR, hF, Fintype.card_piFinset, Fintype.card_piFinset]
  exact prod_congr rfl fun x _ => (card_layerEdges h01 hΔ d x).symm

open scoped Classical in
/-- **The matrix-tree theorem** (Kirchhoff): the graph with the sink has `det Δ` spanning
trees. -/
theorem card_sinkTree (hΔ : IsTopplingMatrix Δ) (hs : Δ.IsSymm)
    (h01 : ∀ x y, x ≠ y → -1 ≤ Δ x y) :
    (Fintype.card {f : ∀ x, SinkEdge Δ x // IsSinkTree f} : ℤ) = Δ.det := by
  obtain ⟨e⟩ := nonempty_recurrentConfigs_equiv_sinkTree hΔ hs h01
  rw [← card_recurrentConfigs hΔ, ← Fintype.card_congr e, Fintype.card_coe]

end PhysicsMath.StatisticalMechanics.Sandpiles
