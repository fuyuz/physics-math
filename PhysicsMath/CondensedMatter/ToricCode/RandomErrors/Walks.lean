module

public import PhysicsMath.CondensedMatter.ToricCode.RandomErrors.Decoder
public import PhysicsMath.CondensedMatter.ToricCode.TorusCode

/-!
# Closed walks on the torus

A closed chain of edges of the torus that is not a boundary contains the edges of a closed walk
that uses no edge twice and whose edges alone form a closed chain that is not a boundary. Such a
walk has at least `min L₁ L₂` steps, and there are at most `L₁ L₂ · 4 · 3^(ℓ-1)` sets of `ℓ` edges
of this kind.

## Physical assumptions
None beyond the postulates of quantum mechanics. The lattice describes the system (an input).

## Main definitions
- `walkEdges v w`, `walkEnd v w`: a walk from `v` with the list `w` of directions
- `cycleSets L₁ L₂ ℓ`: the closed sets of `ℓ` edges of such walks that are not boundaries

## Main results
- `exists_cycleSet`: every closed chain that is not a boundary contains one
- `min_le_of_mem_cycleSets`: it has at least `min L₁ L₂` edges
- `card_cycleSets_le`: there are at most `L₁ L₂ · 4 · 3^(ℓ-1)` of them

## References
- E. Dennis, A. Kitaev, A. Landahl, J. Preskill, *Topological quantum memory*, J. Math. Phys.
  **43**, 4452 (2002), doi 10.1063/1.1499754
-/

@[expose] public section

open Matrix Finset

namespace PhysicsMath.CondensedMatter.ToricCode

open PhysicsMath.Mathematics

variable {L₁ L₂ : ℕ}

/-- A step on the square lattice: an axis, and whether one goes backwards. -/
abbrev WalkDir := Fin 2 × Bool

/-- The vector of a step. -/
def stepVec (δ : WalkDir) : TorusVertex L₁ L₂ := if δ.2 then -torusStep δ.1 else torusStep δ.1

/-- The edge along which one steps from `v` in the direction `δ`. -/
def walkEdge (v : TorusVertex L₁ L₂) (δ : WalkDir) : TorusEdge L₁ L₂ :=
  if δ.2 then (v - torusStep δ.1, δ.1) else (v, δ.1)

/-- Where the walk from `v` ends. -/
def walkEnd (v : TorusVertex L₁ L₂) : List WalkDir → TorusVertex L₁ L₂
  | [] => v
  | δ :: w => walkEnd (v + stepVec δ) w

/-- The edges of the walk from `v`, in the order of the steps. -/
def walkEdges (v : TorusVertex L₁ L₂) : List WalkDir → List (TorusEdge L₁ L₂)
  | [] => []
  | δ :: w => walkEdge v δ :: walkEdges (v + stepVec δ) w

/-- The vertices of the walk from `v`, including the start. -/
def walkVerts (v : TorusVertex L₁ L₂) : List WalkDir → List (TorusVertex L₁ L₂)
  | [] => [v]
  | δ :: w => v :: walkVerts (v + stepVec δ) w

theorem walkEnd_append (v : TorusVertex L₁ L₂) (w w' : List WalkDir) :
    walkEnd v (w ++ w') = walkEnd (walkEnd v w) w' := by
  induction w generalizing v with
  | nil => rfl
  | cons δ w ih => exact ih _

theorem walkEdges_append (v : TorusVertex L₁ L₂) (w w' : List WalkDir) :
    walkEdges v (w ++ w') = walkEdges v w ++ walkEdges (walkEnd v w) w' := by
  induction w generalizing v with
  | nil => rfl
  | cons δ w ih => exact congrArg (List.cons _) (ih _)

theorem walkVerts_append_singleton (v : TorusVertex L₁ L₂) (w : List WalkDir) (δ : WalkDir) :
    walkVerts v (w ++ [δ]) = walkVerts v w ++ [walkEnd v (w ++ [δ])] := by
  induction w generalizing v with
  | nil => rfl
  | cons γ w ih => exact congrArg (List.cons _) (ih _)

theorem length_walkEdges (v : TorusVertex L₁ L₂) (w : List WalkDir) :
    (walkEdges v w).length = w.length := by
  induction w generalizing v with
  | nil => rfl
  | cons δ w ih => exact congrArg Nat.succ (ih _)

theorem exists_take_of_mem_walkVerts {v x : TorusVertex L₁ L₂} {w : List WalkDir}
    (h : x ∈ walkVerts v w) : ∃ j ≤ w.length, walkEnd v (w.take j) = x := by
  induction w generalizing v with
  | nil => exact ⟨0, le_rfl, (List.mem_singleton.1 h).symm⟩
  | cons δ w ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · obtain ⟨j, hj, h⟩ := ih h
      exact ⟨j + 1, Nat.succ_le_succ hj, h⟩

theorem mem_walkVerts_self (v : TorusVertex L₁ L₂) (w : List WalkDir) : v ∈ walkVerts v w := by
  cases w <;> exact List.mem_cons_self

private theorem walkEnd_mem_walkVerts (v : TorusVertex L₁ L₂) (w : List WalkDir) :
    walkEnd v w ∈ walkVerts v w := by
  induction w generalizing v with
  | nil => exact List.mem_singleton_self _
  | cons δ w ih => exact List.mem_cons_of_mem _ (ih _)

variable [NeZero L₁] [NeZero L₂]

/-- The boundary of one edge: its two ends. -/
theorem d1_mulVec_single_edge (f : TorusEdge L₁ L₂) :
    (torus L₁ L₂).d1 *ᵥ Pi.single f 1
      = Pi.single f.1 1 + Pi.single (f.1 + torusStep f.2) 1 := by
  rw [mulVec_single_one]
  rfl

/-- The boundary of the edge of one step: the two vertices of the step. -/
theorem d1_mulVec_single_walkEdge (v : TorusVertex L₁ L₂) (δ : WalkDir) :
    (torus L₁ L₂).d1 *ᵥ Pi.single (walkEdge v δ) 1
      = Pi.single v 1 + Pi.single (v + stepVec δ) 1 := by
  rw [d1_mulVec_single_edge, walkEdge, stepVec]
  split_ifs
  · rw [sub_add_cancel, ← sub_eq_add_neg, add_comm]
  · rfl

/-- The boundary of a walk without a repeated edge: its two ends. -/
theorem d1_mulVec_chainOf_walk (v : TorusVertex L₁ L₂) (w : List WalkDir)
    (h : (walkEdges v w).Nodup) :
    (torus L₁ L₂).d1 *ᵥ chainOf (walkEdges v w).toFinset
      = Pi.single v 1 + Pi.single (walkEnd v w) 1 := by
  induction w generalizing v with
  | nil =>
    have h0 : chainOf (∅ : Finset (TorusEdge L₁ L₂)) = 0 := rfl
    change (torus L₁ L₂).d1 *ᵥ chainOf ∅ = Pi.single v 1 + Pi.single v 1
    rw [h0, mulVec_zero, add_self_binary]
  | cons δ w ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    have h3 : chainOf (walkEdges v (δ :: w)).toFinset
        = Pi.single (walkEdge v δ) 1 + chainOf (walkEdges (v + stepVec δ) w).toFinset := by
      funext x
      by_cases hx : x = walkEdge v δ
      · subst hx
        simp [chainOf, walkEdges, h1]
      · simp [chainOf, walkEdges, hx]
    rw [h3, mulVec_add, d1_mulVec_single_walkEdge, ih _ h2, add_assoc,
      ← add_assoc (Pi.single (v + stepVec δ) 1), add_self_binary, zero_add]
    rfl

/-- An edge at the vertex `u` is the edge of a step from `u`. -/
private theorem exists_walkEdge_eq {u : TorusVertex L₁ L₂} {f : TorusEdge L₁ L₂}
    (h : (torus L₁ L₂).d1 u f = 1) : ∃ δ, walkEdge u δ = f := by
  change (Pi.single f.1 1 + Pi.single (f.1 + torusStep f.2) 1 : TorusVertex L₁ L₂ → ZMod 2) u
    = 1 at h
  by_cases h1 : u = f.1
  · exact ⟨(f.2, false), by rw [h1]; rfl⟩
  by_cases h2 : u = f.1 + torusStep f.2
  · refine ⟨(f.2, true), ?_⟩
    change (u - torusStep f.2, f.2) = f
    rw [h2, add_sub_cancel_right]
  rw [Pi.add_apply, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, add_zero] at h
  exact absurd h zero_ne_one

private theorem mem_walkVerts_of_mem_walkEdges {v u : TorusVertex L₁ L₂} {w : List WalkDir}
    {f : TorusEdge L₁ L₂} (hf : f ∈ walkEdges v w) (h : (torus L₁ L₂).d1 u f = 1) :
    u ∈ walkVerts v w := by
  induction w generalizing v with
  | nil => exact absurd hf List.not_mem_nil
  | cons δ w ih =>
    rcases List.mem_cons.1 hf with rfl | hf
    · have h' := congrFun (d1_mulVec_single_walkEdge v δ) u
      rw [mulVec_single_one] at h'
      change (torus L₁ L₂).d1 u (walkEdge v δ) = _ at h'
      rw [h, Pi.add_apply] at h'
      by_cases h1 : u = v
      · exact h1 ▸ mem_walkVerts_self _ _
      by_cases h2 : u = v + stepVec δ
      · exact List.mem_cons_of_mem _ (h2 ▸ mem_walkVerts_self _ _)
      rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, add_zero] at h'
      exact absurd h' one_ne_zero
    · exact List.mem_cons_of_mem _ (ih hf)

/-- **A path cannot stop**: if every vertex has an even number of edges of `c`, then a walk in `c`
that visits no vertex twice and starts at an edge of `c` has an unused edge of `c` at its end. -/
private theorem exists_unused_edge {c : Finset (TorusEdge L₁ L₂)}
    (hc : (torus L₁ L₂).d1 *ᵥ chainOf c = 0) {v : TorusVertex L₁ L₂} {w : List WalkDir}
    (hsub : ∀ e ∈ walkEdges v w, e ∈ c) (hverts0 : (walkVerts v w).Nodup)
    (hstart : ∃ f ∈ c, (torus L₁ L₂).d1 v f = 1) :
    ∃ f ∈ c, (torus L₁ L₂).d1 (walkEnd v w) f = 1 ∧ f ∉ walkEdges v w := by
  set u := walkEnd v w with hu
  rcases List.eq_nil_or_concat' w with rfl | ⟨w0, δ, hw0⟩
  · obtain ⟨f, hf, h⟩ := hstart
    exact ⟨f, hf, h, List.not_mem_nil⟩
  set u0 := walkEnd v w0 with hu0
  have hedges : walkEdges v w = walkEdges v w0 ++ [walkEdge u0 δ] := by
    rw [hw0, walkEdges_append]
    rfl
  have hverts : walkVerts v w = walkVerts v w0 ++ [u] := by
    rw [hu, hw0, walkVerts_append_singleton]
  have huv : u ∉ walkVerts v w0 := fun h =>
    (List.nodup_append.1 (hverts ▸ hverts0)).2.2 u h u (List.mem_singleton_self u) rfl
  have hlast : walkEdge u0 δ ∈ c := hsub _ (by
    rw [hedges]
    exact List.mem_append_right _ (List.mem_singleton_self _))
  -- the last edge ends at `u`
  have hlast1 : (torus L₁ L₂).d1 u (walkEdge u0 δ) = 1 := by
    have h := congrFun (d1_mulVec_single_walkEdge u0 δ) u
    rw [mulVec_single_one] at h
    change (torus L₁ L₂).d1 u (walkEdge u0 δ) = _ at h
    have h1 : u = u0 + stepVec δ := by
      rw [hu, hw0, walkEnd_append]
      rfl
    have h2 : u ≠ u0 := fun h2 => by
      refine huv (h2 ▸ ?_)
      have hlast0 : ∀ (x : TorusVertex L₁ L₂) (l : List WalkDir),
          walkEnd x l ∈ walkVerts x l := by
        intro x l
        induction l generalizing x with
        | nil => exact List.mem_singleton_self _
        | cons γ l ih => exact List.mem_cons_of_mem _ (ih _)
      exact hlast0 v w0
    rw [h, Pi.add_apply, Pi.single_eq_of_ne h2, ← h1, Pi.single_eq_same, zero_add]
  -- the number of edges of `c` at `u` is even
  have hsum : ∑ f ∈ c, (torus L₁ L₂).d1 u f = 0 := by
    have h := congrFun hc u
    simp only [mulVec, dotProduct, chainOf, mul_ite, mul_one, mul_zero, sum_ite_mem,
      univ_inter, Pi.zero_apply] at h
    exact h
  obtain ⟨f, hf, hne', hf1⟩ : ∃ f ∈ c, f ≠ walkEdge u0 δ ∧ (torus L₁ L₂).d1 u f = 1 := by
    by_contra h
    push Not at h
    have h01 : ∀ y : ZMod 2, y ≠ 1 → y = 0 := by decide
    rw [sum_eq_single_of_mem _ hlast fun f hf hne' => h01 _ (h f hf hne'), hlast1] at hsum
    exact one_ne_zero hsum
  refine ⟨f, hf, hf1, fun hmem => ?_⟩
  rw [hedges] at hmem
  rcases List.mem_append.1 hmem with h | h
  · exact huv (mem_walkVerts_of_mem_walkEdges h hf1)
  · exact hne' (List.mem_singleton.1 h)

/-- If a walk in a minimal closed set `c` without a repeated edge returns to a vertex that it has
visited before its last step, then the part after that visit runs through all of `c`. -/
private theorem exists_walk_of_return {c : Finset (TorusEdge L₁ L₂)}
    (hmin : ∀ T ⊆ c, (torus L₁ L₂).d1 *ᵥ chainOf T = 0 → T = ∅ ∨ T = c)
    {v : TorusVertex L₁ L₂} {w : List WalkDir} {δ : WalkDir}
    (hnodup' : (walkEdges v (w ++ [δ])).Nodup) (hsub' : ∀ e ∈ walkEdges v (w ++ [δ]), e ∈ c)
    (hback : walkEnd v (w ++ [δ]) ∈ walkVerts v w) :
    ∃ v w, (walkEdges v w).Nodup ∧ (walkEdges v w).toFinset = c ∧ walkEnd v w = v := by
  set w' := w ++ [δ] with hw'
  -- so the last part of the walk is closed
  obtain ⟨j, hj, hx⟩ := exists_take_of_mem_walkVerts hback
  have htake : w.take j = w'.take j := (List.take_append_of_le_length hj).symm
  rw [htake] at hx
  set x := walkEnd v w' with hxdef
  have hclosed : walkEnd x (w'.drop j) = x := by
    conv_lhs => rw [← hx]
    rw [← walkEnd_append, List.take_append_drop]
  have hsplit : walkEdges v w' = walkEdges v (w'.take j) ++ walkEdges x (w'.drop j) := by
    conv_lhs => rw [← List.take_append_drop j w']
    rw [walkEdges_append, hx]
  have hnd : (walkEdges x (w'.drop j)).Nodup := (hsplit ▸ hnodup').of_append_right
  have hTc : (walkEdges x (w'.drop j)).toFinset ⊆ c := fun e he =>
    hsub' e (hsplit ▸ List.mem_append_right _ (List.mem_toFinset.1 he))
  have hT0 : (torus L₁ L₂).d1 *ᵥ chainOf (walkEdges x (w'.drop j)).toFinset = 0 := by
    rw [d1_mulVec_chainOf_walk _ _ hnd, hclosed, add_self_binary]
  refine ⟨x, w'.drop j, hnd, (hmin _ hTc hT0).resolve_left fun h => ?_, hclosed⟩
  have h1 := congrArg card h
  rw [List.toFinset_card_of_nodup hnd, length_walkEdges, List.length_drop, card_empty, hw',
    List.length_append, List.length_singleton] at h1
  omega

/-- A set of edges that is closed, not a boundary, and has no proper closed part is the set of the
edges of a closed walk without a repeated edge. -/
private theorem exists_walk_of_minimal (c : Finset (TorusEdge L₁ L₂))
    (hc : (torus L₁ L₂).d1 *ᵥ chainOf c = 0) (hne : c.Nonempty)
    (hmin : ∀ T ⊆ c, (torus L₁ L₂).d1 *ᵥ chainOf T = 0 → T = ∅ ∨ T = c) :
    ∃ v w, (walkEdges v w).Nodup ∧ (walkEdges v w).toFinset = c ∧ walkEnd v w = v := by
  classical
  by_cases hloop : ∃ g ∈ c, g.1 = g.1 + torusStep g.2
  · -- a loop (on a torus of width one) is already closed
    obtain ⟨g, hg, h⟩ := hloop
    have h0 : (torus L₁ L₂).d1 *ᵥ chainOf {g} = 0 := by
      have h1 : chainOf {g} = Pi.single g 1 := by
        funext x
        simp [chainOf, Pi.single_apply]
      rw [h1, d1_mulVec_single_edge, ← h, add_self_binary]
    have h1 := (hmin {g} (singleton_subset_iff.2 hg) h0).resolve_left
      (singleton_nonempty _).ne_empty
    exact ⟨g.1, [(g.2, false)], List.nodup_singleton _, h1, h.symm⟩
  push Not at hloop
  have hends : ∀ f ∈ c, (torus L₁ L₂).d1 f.1 f = 1 := fun f hf => by
    change (Pi.single f.1 1 + Pi.single (f.1 + torusStep f.2) 1 :
      TorusVertex L₁ L₂ → ZMod 2) f.1 = 1
    rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (hloop f hf), add_zero]
  -- walks in `c` that visit no vertex twice, from an end of an edge of `c`
  let Path : TorusVertex L₁ L₂ → List WalkDir → Prop := fun v w =>
    (walkEdges v w).Nodup ∧ (∀ e ∈ walkEdges v w, e ∈ c) ∧ (walkVerts v w).Nodup
      ∧ ∃ f ∈ c, (torus L₁ L₂).d1 v f = 1
  have hlen : ∀ v w, Path v w → w.length ≤ #c := fun v w h => by
    rw [← length_walkEdges v w, ← List.toFinset_card_of_nodup h.1]
    exact card_le_card fun e he => h.2.1 e (List.mem_toFinset.1 he)
  set lengths := (range (#c + 1)).filter fun n => ∃ v w, Path v w ∧ w.length = n with hlengths
  have hlengths_ne : lengths.Nonempty := by
    obtain ⟨g, hg⟩ := hne
    exact ⟨0, mem_filter.2 ⟨mem_range.2 (Nat.succ_pos _), g.1, [],
      ⟨List.nodup_nil, fun e he => absurd he List.not_mem_nil, List.nodup_singleton _,
        g, hg, hends g hg⟩, rfl⟩⟩
  -- take a longest one
  obtain ⟨v, w, hw, hmax⟩ := (mem_filter.1 (lengths.max'_mem hlengths_ne)).2
  have hlongest : ∀ v' w', Path v' w' → w'.length ≤ w.length := fun v' w' h => by
    rw [hmax]
    exact lengths.le_max' _ (mem_filter.2
      ⟨mem_range.2 (Nat.lt_succ_of_le (hlen _ _ h)), v', w', h, rfl⟩)
  set u := walkEnd v w with hu
  -- there is an unused edge of `c` at its end
  obtain ⟨f, hfc, hf1, hfw⟩ := exists_unused_edge hc hw.2.1 hw.2.2.1 hw.2.2.2
  -- extend the walk by this edge
  obtain ⟨δ, hδ⟩ := exists_walkEdge_eq hf1
  set w' := w ++ [δ] with hw'
  have hedges' : walkEdges v w' = walkEdges v w ++ [f] := by
    rw [hw', walkEdges_append, ← hu, ← hδ]
    rfl
  have hnodup' : (walkEdges v w').Nodup := by
    rw [hedges']
    exact List.nodup_append.2 ⟨hw.1, List.nodup_singleton _, fun a ha b hb h =>
      hfw (List.mem_singleton.1 hb ▸ h ▸ ha)⟩
  have hsub' : ∀ e ∈ walkEdges v w', e ∈ c := fun e he => by
    rw [hedges'] at he
    rcases List.mem_append.1 he with h | h
    · exact hw.2.1 e h
    · exact List.mem_singleton.1 h ▸ hfc
  -- its new end has been visited before
  have hback : walkEnd v w' ∈ walkVerts v w := by
    by_contra h
    have hpath : Path v w' := by
      refine ⟨hnodup', hsub', ?_, hw.2.2.2⟩
      rw [hw', walkVerts_append_singleton]
      exact List.nodup_append.2 ⟨hw.2.2.1, List.nodup_singleton _, fun a ha b hb hab =>
        h (List.mem_singleton.1 hb ▸ hab ▸ ha)⟩
    have := hlongest _ _ hpath
    rw [hw', List.length_append, List.length_singleton] at this
    omega
  exact exists_walk_of_return hmin hnodup' hsub' hback

/-! ### The closed walks that are not boundaries -/

/-- The list of directions never turns back after the direction `δ`. -/
def wordsAfter : ℕ → WalkDir → Finset (List WalkDir)
  | 0, _ => {[]}
  | n + 1, δ => (univ.erase (δ.1, !δ.2)).biUnion fun γ => (wordsAfter n γ).image (List.cons γ)

/-- The lists of `n + 1` directions that never turn back. -/
def words (n : ℕ) : Finset (List WalkDir) :=
  univ.biUnion fun δ => (wordsAfter n δ).image (List.cons δ)

private theorem card_wordsAfter_le (n : ℕ) (δ : WalkDir) : #(wordsAfter n δ) ≤ 3 ^ n := by
  induction n generalizing δ with
  | zero => exact le_of_eq (card_singleton _)
  | succ n ih =>
    have h3 : #(univ.erase (δ.1, !δ.2)) = 3 := by
      rw [card_erase_of_mem (mem_univ _)]
      rfl
    have h := sum_le_card_nsmul (univ.erase (δ.1, !δ.2))
      (fun γ => #((wordsAfter n γ).image (List.cons γ))) (3 ^ n)
      fun γ _ => card_image_le.trans (ih γ)
    rw [h3, smul_eq_mul, ← pow_succ'] at h
    exact card_biUnion_le.trans h

private theorem card_words_le (n : ℕ) : #(words n) ≤ 4 * 3 ^ n := by
  refine card_biUnion_le.trans ?_
  have h4 : #(univ : Finset WalkDir) = 4 := rfl
  rw [← h4]
  exact sum_le_card_nsmul _ _ _ fun δ _ => card_image_le.trans (card_wordsAfter_le n δ)

omit [NeZero L₁] [NeZero L₂] in
/-- A walk without a repeated edge does not turn back. -/
private theorem mem_wordsAfter {v : TorusVertex L₁ L₂} {δ : WalkDir} {w : List WalkDir}
    (h : (walkEdges v (δ :: w)).Nodup) : w ∈ wordsAfter w.length δ := by
  induction w generalizing v δ with
  | nil => exact mem_singleton_self _
  | cons γ w ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    refine mem_biUnion.2 ⟨γ, mem_erase.2 ⟨fun hγ => h1 ?_, mem_univ _⟩,
      mem_image.2 ⟨w, ih h2, rfl⟩⟩
    have hback : walkEdge (v + stepVec δ) γ = walkEdge v δ := by
      subst hγ
      obtain ⟨i, b⟩ := δ
      cases b
      · change (v + torusStep i - torusStep i, i) = (v, i)
        rw [add_sub_cancel_right]
      · change (v + -torusStep i, i) = (v - torusStep i, i)
        rw [← sub_eq_add_neg]
    exact hback ▸ List.mem_cons_self

variable (L₁ L₂) in
/-- The sets of `ℓ` edges of walks without a repeated edge that are closed and not boundaries. -/
noncomputable def cycleSets (ℓ : ℕ) : Finset (Finset (TorusEdge L₁ L₂)) := by
  classical
  exact ((univ ×ˢ words (ℓ - 1)).image fun x => (walkEdges x.1 x.2).toFinset).filter
    fun c => #c = ℓ ∧ (torus L₁ L₂).d1 *ᵥ chainOf c = 0 ∧ chainOf c ∉ (torus L₁ L₂).boundaries

theorem card_of_mem_cycleSets {ℓ : ℕ} {c : Finset (TorusEdge L₁ L₂)}
    (h : c ∈ cycleSets L₁ L₂ ℓ) : #c = ℓ := by
  classical
  exact (mem_filter.1 h).2.1

theorem d1_mulVec_of_mem_cycleSets {ℓ : ℕ} {c : Finset (TorusEdge L₁ L₂)}
    (h : c ∈ cycleSets L₁ L₂ ℓ) : (torus L₁ L₂).d1 *ᵥ chainOf c = 0 := by
  classical
  exact (mem_filter.1 h).2.2.1

theorem not_mem_boundaries_of_mem_cycleSets {ℓ : ℕ} {c : Finset (TorusEdge L₁ L₂)}
    (h : c ∈ cycleSets L₁ L₂ ℓ) : chainOf c ∉ (torus L₁ L₂).boundaries := by
  classical
  exact (mem_filter.1 h).2.2.2

/-- **A closed chain that is not a boundary has at least `min L₁ L₂` edges.** -/
theorem min_le_of_mem_cycleSets {ℓ : ℕ} {c : Finset (TorusEdge L₁ L₂)}
    (h : c ∈ cycleSets L₁ L₂ ℓ) : min L₁ L₂ ≤ ℓ := by
  by_contra hlt
  have hS := torus_hasDistance (L₁ := L₁) (L₂ := L₂) c
    (card_of_mem_cycleSets h ▸ not_le.1 hlt)
  exact not_mem_boundaries_of_mem_cycleSets h
    (hS.cycle _ (fun x hx => ite_eq_right hx) (d1_mulVec_of_mem_cycleSets h))

/-- **There are at most `L₁ L₂ · 4 · 3^(ℓ-1)` of these sets.** -/
theorem card_cycleSets_le (ℓ : ℕ) : #(cycleSets L₁ L₂ ℓ) ≤ L₁ * L₂ * (4 * 3 ^ (ℓ - 1)) := by
  classical
  refine (card_filter_le _ _).trans (card_image_le.trans ?_)
  rw [card_product, card_univ, Fintype.card_prod, ZMod.card, ZMod.card]
  exact Nat.mul_le_mul_left _ (card_words_le _)

/-- **Every closed chain that is not a boundary contains a closed walk that is not a
boundary.** -/
theorem exists_cycleSet {z : TorusEdge L₁ L₂ → ZMod 2} (hz : (torus L₁ L₂).d1 *ᵥ z = 0)
    (hnb : z ∉ (torus L₁ L₂).boundaries) :
    ∃ ℓ, ∃ c ∈ cycleSets L₁ L₂ ℓ, ∀ x ∈ c, z x = 1 := by
  classical
  set C := torus L₁ L₂ with hC
  set 𝒮 := (chainSupport z).powerset.filter fun c =>
    C.d1 *ᵥ chainOf c = 0 ∧ chainOf c ∉ C.boundaries with h𝒮
  have hne : 𝒮.Nonempty := ⟨chainSupport z, mem_filter.2
    ⟨mem_powerset_self _, by rwa [chainOf_chainSupport], by rwa [chainOf_chainSupport]⟩⟩
  obtain ⟨c, hc, hcmin⟩ := exists_min_image 𝒮 card hne
  obtain ⟨hcz, hc0, hcb⟩ := mem_filter.1 hc
  rw [mem_powerset] at hcz
  -- a smallest such set has no proper closed part
  have hmin : ∀ T ⊆ c, C.d1 *ᵥ chainOf T = 0 → T = ∅ ∨ T = c := by
    intro T hT hT0
    by_cases hTb : chainOf T ∈ C.boundaries
    · have hsum : chainOf (c \ T) = chainOf c + chainOf T := by
        funext x
        have h2 : (1 : ZMod 2) + 1 = 0 := by decide
        by_cases hx : x ∈ T
        · simp [chainOf, hx, hT hx, h2]
        · simp [chainOf, hx]
      have hmem : c \ T ∈ 𝒮 := by
        refine mem_filter.2 ⟨mem_powerset.2 (sdiff_subset.trans hcz), ?_, fun h => hcb ?_⟩
        · rw [hsum, mulVec_add, hc0, hT0, add_zero]
        · rw [hsum] at h
          have h' := sub_mem h hTb
          rwa [add_sub_cancel_right] at h'
      have h1 := hcmin _ hmem
      rw [card_sdiff_of_subset hT] at h1
      have h2 := card_le_card hT
      exact Or.inl (card_eq_zero.1 (by omega))
    · exact Or.inr (eq_of_subset_of_card_le hT (hcmin T (mem_filter.2
        ⟨mem_powerset.2 (hT.trans hcz), hT0, hTb⟩)))
  have hcne : c.Nonempty := by
    refine nonempty_of_ne_empty ?_
    rintro rfl
    exact hcb (zero_mem C.boundaries)
  obtain ⟨v, w, hnd, hwc, -⟩ := exists_walk_of_minimal c hc0 hcne hmin
  have hlen : w.length = #c := by
    rw [← hwc, List.toFinset_card_of_nodup hnd, length_walkEdges]
  refine ⟨#c, c, mem_filter.2 ⟨mem_image.2 ⟨(v, w), mem_product.2 ⟨mem_univ _, ?_⟩, hwc⟩,
    rfl, hc0, hcb⟩, fun x hx => ?_⟩
  · cases w with
    | nil => exact absurd hlen.symm (card_ne_zero.2 hcne)
    | cons δ w =>
      have hl : #c - 1 = w.length := by
        rw [← hlen, List.length_cons, Nat.add_sub_cancel]
      rw [hl]
      exact mem_biUnion.2 ⟨δ, mem_univ _, mem_image.2 ⟨w, mem_wordsAfter hnd, rfl⟩⟩
  · have h := hcz hx
    exact Fin.eq_one_of_ne_zero _ (mem_filter.1 h).2

end PhysicsMath.CondensedMatter.ToricCode
