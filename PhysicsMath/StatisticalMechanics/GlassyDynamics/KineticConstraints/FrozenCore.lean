module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Logic.Relation

/-!
# Facilitated spins: a frozen core survives all motion

Spins on a finite graph, each **empty** or **filled** (Fredrickson and Andersen). A site may change
only if at least `f` of its neighbours are empty; the sites of a set `Bd` (a boundary) never change.
Remove, again and again, the filled sites that could move: what is left is the **frozen core**, the
largest set of filled sites of which each (outside the boundary) has fewer than `f` neighbours
outside the set. It does not depend on the order of the removals and no legal move changes it. So
the sites of the core stay filled for ever, however long one waits.

## Physical assumptions (inputs that describe the system)
The constraint above. No rates are needed: the statements are about which configurations can be
reached. This is a model; it is not a statement about real liquids.

## Main definitions
- `CanMove`, `FacilitatedStep`, `IsBlockedSet`, `frozenCore`, `CullStep`

## Main results
- `frozenCore_of_facilitatedReach`, `disjoint_frozenCore_of_facilitatedReach`
- `compl_eq_frozenCore_of_culling`

## References
- G. H. Fredrickson, H. C. Andersen, *Kinetic Ising Model of the Glass Transition*, Phys. Rev.
  Lett. **53**, 1244 (1984)
- J. Chalupa, P. L. Leath, G. R. Reich, *Bootstrap percolation on a Bethe lattice*,
  J. Phys. C **12**, L31 (1979)
-/

@[expose] public section

open Finset Relation
open scoped symmDiff

namespace PhysicsMath.StatisticalMechanics.GlassyDynamics

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {f : ℕ} {Bd E E' C : Finset V} {x : V}

variable (G f Bd) in
/-- The site `x` can change in the configuration with the empty sites `E`: it is not on the
boundary and at least `f` of its neighbours are empty. -/
def CanMove (E : Finset V) (x : V) : Prop := x ∉ Bd ∧ f ≤ #(G.neighborFinset x ∩ E)

variable (G f Bd) in
/-- A legal move: one site that can move changes its state. -/
def FacilitatedStep (E E' : Finset V) : Prop := ∃ x, CanMove G f Bd E x ∧ E' = E ∆ {x}

private theorem neighborFinset_inter_symmDiff (E : Finset V) (x : V) :
    G.neighborFinset x ∩ (E ∆ {x}) = G.neighborFinset x ∩ E := by
  ext y
  simp only [mem_inter, SimpleGraph.mem_neighborFinset, mem_symmDiff, mem_singleton]
  refine and_congr_right fun h => ?_
  have : y ≠ x := h.ne'
  simp [this]

/-- Legal moves can be undone. -/
theorem FacilitatedStep.symm (h : FacilitatedStep G f Bd E E') : FacilitatedStep G f Bd E' E := by
  obtain ⟨x, ⟨hx, hf⟩, rfl⟩ := h
  exact ⟨x, ⟨hx, by rwa [neighborFinset_inter_symmDiff]⟩,
    (symmDiff_symmDiff_cancel_right _ _).symm⟩

variable (G f Bd) in
/-- A set of filled sites of which each site outside the boundary has fewer than `f` neighbours
outside the set. -/
def IsBlockedSet (E C : Finset V) : Prop :=
  Disjoint C E ∧ ∀ x ∈ C, x ∉ Bd → #(G.neighborFinset x \ C) < f

open Classical in
variable (G f Bd) in
/-- **The frozen core**: the union of all blocked sets. -/
noncomputable def frozenCore (E : Finset V) : Finset V :=
  {x | ∃ C, IsBlockedSet G f Bd E C ∧ x ∈ C}

theorem mem_frozenCore : x ∈ frozenCore G f Bd E ↔ ∃ C, IsBlockedSet G f Bd E C ∧ x ∈ C := by
  classical
  simp [frozenCore]

theorem IsBlockedSet.subset_frozenCore (h : IsBlockedSet G f Bd E C) : C ⊆ frozenCore G f Bd E :=
  fun _ hx => mem_frozenCore.2 ⟨C, h, hx⟩

/-- The frozen core is the largest blocked set. -/
theorem isBlockedSet_frozenCore : IsBlockedSet G f Bd E (frozenCore G f Bd E) := by
  refine ⟨disjoint_left.2 fun x hx => ?_, fun x hx hB => ?_⟩
  · obtain ⟨C, hC, hxC⟩ := mem_frozenCore.1 hx
    exact disjoint_left.1 hC.1 hxC
  · obtain ⟨C, hC, hxC⟩ := mem_frozenCore.1 hx
    exact (card_le_card (sdiff_subset_sdiff Subset.rfl hC.subset_frozenCore)).trans_lt
      (hC.2 x hxC hB)

/-- A site of a blocked set cannot move. -/
theorem IsBlockedSet.not_canMove (h : IsBlockedSet G f Bd E C) (hx : x ∈ C) :
    ¬CanMove G f Bd E x := fun hm => by
  refine not_le.2 (h.2 x hx hm.1) (hm.2.trans (card_le_card fun y hy => ?_))
  rw [mem_inter] at hy
  exact mem_sdiff.2 ⟨hy.1, fun hyC => disjoint_left.1 h.1 hyC hy.2⟩

private theorem frozenCore_subset_of_step (h : FacilitatedStep G f Bd E E') :
    frozenCore G f Bd E ⊆ frozenCore G f Bd E' := by
  obtain ⟨x, hm, rfl⟩ := h
  have hC := isBlockedSet_frozenCore (G := G) (f := f) (Bd := Bd) (E := E)
  refine IsBlockedSet.subset_frozenCore ⟨disjoint_left.2 fun y hy h => ?_, hC.2⟩
  have hyx : y ≠ x := fun e => hC.not_canMove (e ▸ hy) hm
  rw [mem_symmDiff, mem_singleton] at h
  rcases h with ⟨h, _⟩ | ⟨h, _⟩
  exacts [disjoint_left.1 hC.1 hy h, hyx h]

/-- **A legal move does not change the frozen core.** -/
theorem frozenCore_of_step (h : FacilitatedStep G f Bd E E') :
    frozenCore G f Bd E' = frozenCore G f Bd E :=
  (frozenCore_subset_of_step h.symm).antisymm (frozenCore_subset_of_step h)

/-- **No sequence of legal moves changes the frozen core.** -/
theorem frozenCore_of_facilitatedReach (h : ReflTransGen (FacilitatedStep G f Bd) E E') :
    frozenCore G f Bd E' = frozenCore G f Bd E := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => rw [frozenCore_of_step hstep, ih]

/-- **The sites of the frozen core stay filled for ever.** -/
theorem disjoint_frozenCore_of_facilitatedReach
    (h : ReflTransGen (FacilitatedStep G f Bd) E E') : Disjoint (frozenCore G f Bd E) E' := by
  rw [← frozenCore_of_facilitatedReach h]
  exact isBlockedSet_frozenCore.1

variable (G f Bd) in
/-- A step of the culling: a filled site that could move is removed, that is, made empty. -/
def CullStep (E E' : Finset V) : Prop := ∃ x ∉ E, CanMove G f Bd E x ∧ E' = insert x E

/-- **The culling ends with the frozen core, in whatever order it is done**: if after some removals
no filled site can be removed, the filled sites are exactly the frozen core. -/
theorem compl_eq_frozenCore_of_culling (h : ReflTransGen (CullStep G f Bd) E E')
    (hend : ∀ x ∉ E', ¬CanMove G f Bd E' x) : E'ᶜ = frozenCore G f Bd E := by
  have hmono : E ⊆ E' ∧ Disjoint (frozenCore G f Bd E) E' := by
    clear hend
    induction h with
    | refl => exact ⟨Subset.rfl, isBlockedSet_frozenCore.1⟩
    | tail _ hstep ih =>
      obtain ⟨x, _, hm, rfl⟩ := hstep
      refine ⟨ih.1.trans (subset_insert _ _), disjoint_insert_right.2 ⟨fun hx => ?_, ih.2⟩⟩
      exact IsBlockedSet.not_canMove ⟨ih.2, isBlockedSet_frozenCore.2⟩ hx hm
  refine Subset.antisymm (IsBlockedSet.subset_frozenCore
    ⟨disjoint_of_subset_right hmono.1 disjoint_compl_left, fun x hx hB => ?_⟩)
    fun x hx => mem_compl.2 (disjoint_left.1 hmono.2 hx)
  have h := hend x (mem_compl.1 hx)
  rw [CanMove, not_and, not_le] at h
  have e : G.neighborFinset x \ E'ᶜ = G.neighborFinset x ∩ E' := by
    rw [sdiff_compl]
  rw [e]
  exact h hB

end PhysicsMath.StatisticalMechanics.GlassyDynamics
