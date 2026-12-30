module

public import Mathlib.Logic.Relation
public import PhysicsMath.Mathematics.SwitchingLemma

/-!
# Connectivity by currents

Two vertices are joined if there is a path of edges that carry current. A subcurrent with
sources `{a} ∆ {b}` exists exactly if `a` and `b` are joined. The setting is that of
`SwitchingLemma.lean`. No physical assumption is used.

## Main definitions
- `Connected`: two vertices are joined by edges that carry current

## Main results
- `sourced_iff_connected`
-/

@[expose] public section

open Finset
open scoped symmDiff

namespace PhysicsMath.Mathematics

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (ends : E → V × V)

/-- Some edge of `F` that carries current joins `u` and `v`. -/
def CurrentAdj (F : Finset E) (n : E → ℕ) (u v : V) : Prop :=
  ∃ e ∈ F, n e ≠ 0 ∧ (ends e = (u, v) ∨ ends e = (v, u))

/-- `u` and `v` are joined by edges of `F` that carry current. -/
def Connected (F : Finset E) (n : E → ℕ) : V → V → Prop :=
  Relation.ReflTransGen (CurrentAdj ends F n)

variable {ends}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem Connected.symm {F : Finset E} {n : E → ℕ} {u v : V} (h : Connected ends F n u v) :
    Connected ends F n v u :=
  Std.Symm.symm (r := Relation.ReflTransGen (CurrentAdj ends F n))
    (self := @Relation.ReflTransGen.stdSymm _ _ ⟨fun _ _ ⟨e, he, hn, h⟩ => ⟨e, he, hn, h.symm⟩⟩)
    _ _ h

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem Connected.trans {F : Finset E} {n : E → ℕ} {u v w : V} (h : Connected ends F n u v)
    (h' : Connected ends F n v w) : Connected ends F n u w :=
  Relation.ReflTransGen.trans h h'

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem Connected.mono {F F' : Finset E} {n n' : E → ℕ} (hF : F ⊆ F')
    (hn : ∀ e ∈ F, n e ≠ 0 → n' e ≠ 0) {u v : V} (h : Connected ends F n u v) :
    Connected ends F' n' u v :=
  Relation.ReflTransGen.mono
    (show CurrentAdj ends F n ≤ CurrentAdj ends F' n' from
      fun _ _ ⟨e, he, h0, h⟩ => ⟨e, hF he, hn e he h0, h⟩) _ _ h

omit [DecidableEq E] in
/-- A current has an even number of sources in every set of vertices that no current leaves. -/
theorem even_card_sources_inter {n : E → ℕ} {C : Finset V}
    (hC : ∀ e, n e ≠ 0 → ((ends e).1 ∈ C ↔ (ends e).2 ∈ C)) :
    Even (sources ends n ∩ C).card := by
  have heven : Even (∑ v ∈ C, ∑ e, if v ∈ edgeSet ends e then n e else 0) := by
    rw [sum_comm]
    refine even_sum _ fun e _ => ?_
    rw [sum_ite_mem, sum_const, smul_eq_mul]
    rcases eq_or_ne (n e) 0 with h0 | h0
    · simp [h0]
    refine Even.mul_right ?_ _
    have h := hC e h0
    by_cases hxy : (ends e).1 = (ends e).2
    · simp [edgeSet, hxy, symmDiff_self]
    have hset : edgeSet ends e = {(ends e).1, (ends e).2} := by
      ext v
      simp only [edgeSet, mem_symmDiff, mem_singleton, mem_insert]
      grind
    by_cases hx : (ends e).1 ∈ C
    · have : C ∩ edgeSet ends e = {(ends e).1, (ends e).2} := by
        rw [hset, inter_eq_right]
        simp [insert_subset_iff, hx, h.mp hx]
      rw [this, card_pair hxy]
      exact even_two
    · have : C ∩ edgeSet ends e = ∅ := by
        rw [hset]
        ext v
        simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
        rintro hv (rfl | rfl)
        exacts [hx hv, hx (h.mpr hv)]
      simp [this]
  rw [even_sum_iff_even_card_odd] at heven
  refine (congrArg Even (congrArg card ?_)).mp heven
  ext v
  simp only [mem_filter, mem_inter, mem_sources, and_comm]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private theorem connected_of_adj_closed [Fintype V] (n : E → ℕ) (u : V)
    [DecidablePred (Connected ends univ n u)] (e : E) (h : n e ≠ 0) :
    (ends e).1 ∈ univ.filter (Connected ends univ n u)
      ↔ (ends e).2 ∈ univ.filter (Connected ends univ n u) := by
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun hu => hu.tail ⟨e, mem_univ _, h, .inl rfl⟩,
    fun hv => hv.tail ⟨e, mem_univ _, h, .inr rfl⟩⟩

omit [DecidableEq E] in
/-- A current has an even number of sources in the cluster of any vertex. -/
theorem even_card_sources_cluster (n : E → ℕ) (u : V) [DecidablePred (Connected ends univ n u)] :
    Even (sources ends n ∩ univ.filter (Connected ends univ n u)).card :=
  even_card_sources_inter (connected_of_adj_closed n u)

omit [DecidableEq E] in
/-- **A current with sources `{a} ∆ {b}` lies below `N` iff `a` and `b` are connected.** -/
theorem sourced_iff_connected (F : Finset E) (N : E → ℕ) (a b : V) :
    Sourced ends F N ({a} ∆ {b}) ↔ Connected ends F N a b := by
  classical
  classical
  constructor
  · rintro ⟨m, hm, hF, hs⟩
    rcases eq_or_ne a b with rfl | hab
    · exact .refl
    suffices Connected ends univ m a b by
      have h' : Connected ends F m a b := by
        have hle : CurrentAdj ends univ m ≤ CurrentAdj ends F m :=
          fun _ _ ⟨e, _, h0, h⟩ => ⟨e, hF e h0, h0, h⟩
        exact Relation.ReflTransGen.mono hle _ _ this
      exact h'.mono subset_rfl fun e _ h0 => by have := hm e; lia
    by_contra hcon
    have h := even_card_sources_cluster (ends := ends) m a
    have : sources ends m ∩ univ.filter (Connected ends univ m a) = {a} := by
      rw [hs]
      ext v
      simp only [mem_inter, mem_symmDiff, mem_singleton, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨rfl, -⟩ | ⟨rfl, -⟩, hv⟩
        exacts [rfl, absurd hv hcon]
      · rintro rfl
        exact ⟨.inl ⟨rfl, hab⟩, .refl⟩
    rw [this, card_singleton] at h
    exact Nat.not_even_one h
  · intro h
    have key : ∃ m : E → ℕ, (∀ e, m e ≠ 0 → e ∈ F ∧ N e ≠ 0) ∧ sources ends m = {a} ∆ {b} := by
      induction h with
      | refl =>
        exact ⟨0, fun e h => (h rfl).elim, by rw [sources_zero, symmDiff_self, bot_eq_empty]⟩
      | @tail u v _ huv ih =>
        obtain ⟨m, hm, hs⟩ := ih
        obtain ⟨e, he, h0, hends⟩ := huv
        have hsingle : sources ends (Pi.single e 1) = {u} ∆ {v} := by
          have h1 : sources ends (Pi.single e 1) = edgeSet ends e := by
            ext w
            rw [mem_sources, sum_eq_single e (fun f _ hf => by simp [hf]) (by simp)]
            by_cases hw : w ∈ edgeSet ends e <;> simp [hw]
          rw [h1, edgeSet]
          rcases hends with h | h <;> rw [h]
          exact symmDiff_comm _ _
        refine ⟨m + Pi.single e 1, fun f hf => ?_, ?_⟩
        · by_cases hfe : f = e
          · exact hfe ▸ ⟨he, h0⟩
          · exact hm f (by simpa [hfe] using hf)
        · rw [sources_add, hs, hsingle, symmDiff_assoc, symmDiff_symmDiff_cancel_left]
    obtain ⟨m, hm, hs⟩ := key
    refine ⟨fun e => m e % 2, fun e => ?_, fun e he => (hm e (by grind)).1, ?_⟩
    · rcases eq_or_ne (m e) 0 with h | h
      · simp [h]
      · have := (hm e h).2; lia
    · rw [← hs]
      have h : m = (fun e => m e % 2) + ((fun e => m e / 2) + fun e => m e / 2) := by
        funext e; simp only [Pi.add_apply]; lia
      conv_rhs => rw [h]
      rw [sources_add, sources_add, symmDiff_self, symmDiff_bot]

end PhysicsMath.Mathematics
