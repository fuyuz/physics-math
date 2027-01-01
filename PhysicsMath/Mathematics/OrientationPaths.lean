module

public import PhysicsMath.Mathematics.EulerianOrientations
public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Reversing paths in an oriented graph

The graph is given as in `Mathematics/EulerianOrientations.lean`: edge ends `D`, the involution
`ε` which exchanges the two ends of an edge, the vertex `v x` of an end, and an orientation `s`,
with `s x = true` if the edge points into `v x`.

A directed path is a list of ends, each the outgoing end of its edge, the edge of each one leading
to the vertex of the next. Reversing the edges of a directed path from `a` to `b` changes the net
inflow (ingoing minus outgoing ends) by `+2` at `a` and by `-2` at `b`, whatever the length of the
path. Two orientations have the same net inflow everywhere if and only if one is obtained from the
other by reversing directed closed paths one after the other.

## Main results
- `netInflow_reversePath`: the net inflow after reversing a path
- `netInflow_eq_iff_reflTransGen`: equal net inflow if and only if connected by reversing closed
  paths
-/

@[expose] public section

open Finset Equiv

namespace PhysicsMath.Mathematics

variable {D V : Type*} [DecidableEq D] {ε : Perm D} {v : D → V} {s t : D → Bool}

/-- Reverse the edge with the end `x`. -/
def reverseEdge (ε : Perm D) (s : D → Bool) (x : D) : D → Bool :=
  fun y => if y = x ∨ y = ε x then !s y else s y

/-- Reverse the edges of the list, one after the other. -/
def reversePath (ε : Perm D) : (D → Bool) → List D → (D → Bool)
  | s, [] => s
  | s, x :: p => reversePath ε (reverseEdge ε s x) p

/-- `p` is a directed path from `a` to `b`: its elements are outgoing ends, the first at `a`, and
every edge leads to the vertex of the next end, the last one to `b`. -/
def IsDirectedPath (ε : Perm D) (v : D → V) (s : D → Bool) : V → V → List D → Prop
  | a, b, [] => a = b
  | a, b, x :: p => v x = a ∧ s x = false ∧ IsDirectedPath ε v s (v (ε x)) b p

/-- No edge occurs twice in the list. -/
def DistinctEdges (ε : Perm D) (p : List D) : Prop :=
  p.Pairwise fun x y => y ≠ x ∧ y ≠ ε x

theorem isAlternating_reverseEdge (hε : IsPairing ε) (hs : IsAlternating ε s) (x : D) :
    IsAlternating ε (reverseEdge ε s x) := fun y => by
  have h : (ε y = x ∨ ε y = ε x) ↔ (y = x ∨ y = ε x) := by
    rw [ε.injective.eq_iff, or_comm]
    exact or_congr_right ⟨fun h => by rw [← h, hε.apply_apply],
      fun h => by rw [h, hε.apply_apply]⟩
  simp only [reverseEdge, h, hs y]
  split_ifs <;> rfl

theorem isAlternating_reversePath (hε : IsPairing ε) (hs : IsAlternating ε s) (p : List D) :
    IsAlternating ε (reversePath ε s p) := by
  induction p generalizing s with
  | nil => exact hs
  | cons x p ih => exact ih (isAlternating_reverseEdge hε hs x)

private theorem reverseEdge_of_distinct (hε : IsPairing ε) {x y : D} (h : y ≠ x ∧ y ≠ ε x) :
    reverseEdge ε s x y = s y ∧ reverseEdge ε s x (ε y) = s (ε y) := by
  have h1 : ¬(ε y = x ∨ ε y = ε x) := by
    rintro (h' | h')
    · exact h.2 (by rw [← h', hε.apply_apply])
    · exact h.1 (ε.injective h')
  exact ⟨ite_eq_right (not_or.2 h), ite_eq_right h1⟩

omit [DecidableEq D] in
private theorem isDirectedPath_congr {p : List D} {a b : V}
    (h : ∀ y ∈ p, s y = t y) (hp : IsDirectedPath ε v s a b p) :
    IsDirectedPath ε v t a b p := by
  induction p generalizing a with
  | nil => exact hp
  | cons x p ih =>
    exact ⟨hp.1, (h x List.mem_cons_self) ▸ hp.2.1,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) hp.2.2⟩

/-- The effect of reversing a path with distinct edges. -/
theorem reversePath_apply (hε : IsPairing ε) (p : List D) (hd : DistinctEdges ε p) (y : D) :
    reversePath ε s p y = if y ∈ p ∨ ε y ∈ p then !s y else s y := by
  induction p generalizing s with
  | nil => simp [reversePath]
  | cons x p ih =>
    obtain ⟨hx, hd⟩ := List.pairwise_cons.1 hd
    rw [reversePath, ih hd]
    have hεy : ε y = x ↔ y = ε x :=
      ⟨fun h => by rw [← h, hε.apply_apply], fun h => by rw [h, hε.apply_apply]⟩
    by_cases hy : y = x ∨ y = ε x
    · have h1 : ¬(y ∈ p ∨ ε y ∈ p) := by
        rintro (h | h)
        · exact hy.elim (hx y h).1 (hx y h).2
        · rcases hy with rfl | rfl
          · exact (hx _ h).2 rfl
          · exact (hx _ h).1 (hε.apply_apply x)
      have h2 : y ∈ x :: p ∨ ε y ∈ x :: p := by
        rcases hy with h | h
        · exact Or.inl (h ▸ List.mem_cons_self)
        · exact Or.inr (hεy.2 h ▸ List.mem_cons_self)
      rw [ite_eq_right h1, ite_eq_left h2]
      exact ite_eq_left hy
    · have h2 : (y ∈ x :: p ∨ ε y ∈ x :: p) ↔ (y ∈ p ∨ ε y ∈ p) := by
        have h3 : ¬ε y = x := fun h => hy (Or.inr (hεy.1 h))
        rw [List.mem_cons, List.mem_cons]
        constructor
        · rintro ((h | h) | (h | h))
          exacts [absurd (Or.inl h) hy, Or.inl h, absurd h h3, Or.inr h]
        · exact fun h => h.imp Or.inr Or.inr
      simp only [reverseEdge, ite_eq_right hy, h2]

section Excess

variable [Fintype D] [DecidableEq V]

/-- Reversing one edge which points away from `v x` raises the net inflow there by `2` and lowers
it by `2` at the other end. -/
theorem netInflow_reverseEdge (hε : IsPairing ε) (hs : IsAlternating ε s) {x : D} (hx : s x = false)
    (a : V) :
    netInflow v (reverseEdge ε s x) a
      = netInflow v s a + 2 * ((if v x = a then 1 else 0) - if v (ε x) = a then 1 else 0) := by
  have h : ∀ y, (if reverseEdge ε s x y then (1 : ℤ) else -1) = (if s y then 1 else -1)
      + 2 * ((if y = x then 1 else 0) - if y = ε x then 1 else 0) := by
    intro y
    have hxx : x ≠ ε x := (hε.apply_ne x).symm
    rcases eq_or_ne y x with rfl | h1
    · simp [reverseEdge, hx, hxx]
    rcases eq_or_ne y (ε x) with rfl | h2
    · simp [reverseEdge, hs x, hx, h1]
    simp [reverseEdge, h1, h2]
  rw [netInflow, netInflow, sum_congr rfl fun y _ => h y, sum_add_distrib, ← mul_sum,
  sum_sub_distrib]
  simp only [sum_ite_eq', mem_filter, mem_univ, true_and]

/-- **Reversing a directed path** from `a` to `b` raises the net inflow at `a` by `2` and lowers
it at `b` by `2`: the change does not depend on the length or the course of the path. -/
theorem netInflow_reversePath (hε : IsPairing ε) (hs : IsAlternating ε s) {p : List D}
    (hd : DistinctEdges ε p) {a b : V} (hp : IsDirectedPath ε v s a b p) (c : V) :
    netInflow v (reversePath ε s p) c
      = netInflow v s c + 2 * ((if a = c then 1 else 0) - if b = c then 1 else 0) := by
  induction p generalizing s a with
  | nil =>
    obtain rfl : a = b := hp
    simp [reversePath]
  | cons x p ih =>
    obtain ⟨hx, hd⟩ := List.pairwise_cons.1 hd
    have hp' : IsDirectedPath ε v (reverseEdge ε s x) (v (ε x)) b p :=
      isDirectedPath_congr (fun y hy => (reverseEdge_of_distinct hε (hx y hy)).1.symm) hp.2.2
    rw [reversePath, ih (isAlternating_reverseEdge hε hs x) hd hp',
      netInflow_reverseEdge hε hs hp.2.1, hp.1]
    ring

/-- `t` is obtained from `s` by reversing a directed closed path without repeated edges. -/
def ReversesLoop (ε : Perm D) (v : D → V) (s t : D → Bool) : Prop :=
  ∃ a p, p ≠ [] ∧ DistinctEdges ε p ∧ IsDirectedPath ε v s a a p ∧ t = reversePath ε s p

omit [DecidableEq D] [Fintype D] [DecidableEq V] in
private theorem isDirectedPath_range (g : ℕ → D) (n : ℕ)
    (hv : ∀ i, v (ε (g i)) = v (g (i + 1))) (hs : ∀ i, s (g i) = false) :
    IsDirectedPath ε v s (v (g 0)) (v (g n)) ((List.range n).map g) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine ⟨rfl, hs 0, ?_⟩
    rw [hv 0]
    exact ih (fun i => g (i + 1)) (fun i => hv (i + 1)) fun i => hs (i + 1)

omit [DecidableEq D] [Fintype D] [DecidableEq V] in
/-- If the edges of a finite set of outgoing ends can be continued inside the set, the set
contains a directed loop. -/
private theorem exists_loop_of_next [Finite D] (hs : IsAlternating ε s) {G : Set D}
    (hG : G.Nonempty) (hout : ∀ x ∈ G, s x = false) (hnext : ∀ x ∈ G, ∃ y ∈ G, v y = v (ε x)) :
    ∃ a p, p ≠ [] ∧ DistinctEdges ε p ∧ IsDirectedPath ε v s a a p ∧ ∀ y ∈ p, y ∈ G := by
  choose! f hfG hfv using hnext
  obtain ⟨x0, hx0⟩ := hG
  set F : G → G := fun x => ⟨f x.1, hfG x.1 x.2⟩ with hF
  -- a periodic point of the continuation
  obtain ⟨x, hx⟩ : ∃ x, x ∈ Function.periodicPts F := by
    obtain ⟨m, n, he, hmn⟩ : ∃ m n : ℕ, F^[m] ⟨x0, hx0⟩ = F^[n] ⟨x0, hx0⟩ ∧ m ≠ n := by
      simpa only [Function.Injective, not_forall, exists_prop] using
        not_injective_infinite_finite fun n => F^[n] ⟨x0, hx0⟩
    wlog hlt : m < n generalizing m n
    · exact this n m he.symm hmn.symm (by omega)
    refine ⟨F^[m] ⟨x0, hx0⟩, n - m, by omega, ?_⟩
    change F^[n - m] (F^[m] ⟨x0, hx0⟩) = F^[m] ⟨x0, hx0⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
    exact he.symm
  set n := Function.minimalPeriod F x with hn
  have hn0 : 0 < n := Function.minimalPeriod_pos_of_mem_periodicPts hx
  set g : ℕ → D := fun i => (F^[i] x).1 with hg
  have hgout : ∀ i, s (g i) = false := fun i => hout _ (F^[i] x).2
  have hv : ∀ i, v (ε (g i)) = v (g (i + 1)) := fun i => by
    simp only [hg, Function.iterate_succ_apply']
    exact (hfv _ (F^[i] x).2).symm
  have hpath := isDirectedPath_range (ε := ε) (v := v) (s := s) g n hv hgout
  have hgn : g n = g 0 := by
    simp only [hg, hn, Function.iterate_minimalPeriod, Function.iterate_zero_apply]
  rw [hgn] at hpath
  refine ⟨v (g 0), (List.range n).map g, by simpa using hn0.ne', ?_, hpath, fun y hy => ?_⟩
  · rw [DistinctEdges, List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {i j} hi hj (hij : i ≠ j) => ⟨fun he => hij ?_, ?_⟩)
      List.nodup_range
    · exact Function.iterate_injOn_Iio_minimalPeriod (f := F) (x := x)
        (List.mem_range.1 hi) (List.mem_range.1 hj) (Subtype.ext he.symm)
    · intro he
      have h1 := hgout j
      rw [he, hs, hgout i] at h1
      exact absurd h1 (by decide)
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hy
    exact (F^[i] x).2

omit [DecidableEq D] in
/-- Two orientations with the same net inflow at the vertex into which an edge points on which they
differ: another such edge leaves this vertex. -/
private theorem exists_differing_next (hs : IsAlternating ε s) (ht : IsAlternating ε t)
    (h : ∀ a, netInflow v s a = netInflow v t a) {x : D} (hx : s x ≠ t x) (hx0 : s x = false) :
    ∃ y, (s y ≠ t y ∧ s y = false) ∧ v y = v (ε x) := by
  by_contra hcon
  have hsx : s (ε x) = true := by rw [hs, hx0]; rfl
  have htx : t (ε x) = false := by
    have : s (ε x) ≠ t (ε x) := fun h' => hx (Bool.not_inj (by rw [← hs x, ← ht x]; exact h'))
    rw [hsx] at this
    exact Bool.eq_false_of_not_eq_true (Ne.symm this)
  refine (sum_lt_sum (s := univ.filter fun y => v y = v (ε x))
    (f := fun y => if t y then (1 : ℤ) else -1) (g := fun y => if s y then (1 : ℤ) else -1)
    (fun y hy => ?_) ⟨ε x, by simp, by simp [hsx, htx]⟩).ne' (h (v (ε x)))
  have hy' : v y = v (ε x) := (mem_filter.1 hy).2
  have hsy : s y = false → t y = false := fun h0 => by
    by_contra h1
    rw [Bool.not_eq_false] at h1
    exact hcon ⟨y, ⟨by rw [h0, h1]; decide, h0⟩, hy'⟩
  cases h1 : s y
  · simp [hsy h1]
  · cases t y <;> decide

omit [DecidableEq D] in
/-- Two orientations with the same net inflow which differ anywhere: there is a directed loop of `s`
inside the set of edges where they differ. -/
private theorem exists_loop (hs : IsAlternating ε s)
    (ht : IsAlternating ε t) (h : ∀ a, netInflow v s a = netInflow v t a) (hne : s ≠ t) :
    ∃ a p, p ≠ [] ∧ DistinctEdges ε p ∧ IsDirectedPath ε v s a a p ∧ ∀ y ∈ p, s y ≠ t y := by
  have hG : {x : D | s x ≠ t x ∧ s x = false}.Nonempty := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
    cases h1 : s x
    · exact ⟨x, hx, h1⟩
    · refine ⟨ε x, fun h' => hx (Bool.not_inj (by rw [← hs x, ← ht x]; exact h')), ?_⟩
      rw [hs, h1]
      rfl
  obtain ⟨a, p, h1, h2, h3, h4⟩ := exists_loop_of_next (v := v) hs hG (fun _ hx => hx.2)
    fun x hx => exists_differing_next hs ht h hx.1 hx.2
  exact ⟨a, p, h1, h2, h3, fun y hy => (h4 y hy).1⟩

private theorem reflTransGen_of_excess_eq (hε : IsPairing ε) (ht : IsAlternating ε t)
    (hs : IsAlternating ε s) (h : ∀ a, netInflow v s a = netInflow v t a) :
    Relation.ReflTransGen (ReversesLoop ε v) s t := by
  induction hn : (univ.filter fun x => s x ≠ t x).card using Nat.strong_induction_on
    generalizing s with
  | _ n ih =>
    rcases eq_or_ne s t with rfl | hne
    · exact .refl
    obtain ⟨a, p, hp0, hd, hp, hdiff⟩ := exists_loop hs ht h hne
    refine .head ⟨a, p, hp0, hd, hp, rfl⟩ (ih _ ?_ (isAlternating_reversePath hε hs p)
      (fun c => ?_) rfl)
    · have hflip : ∀ x, s x ≠ t x → s (ε x) ≠ t (ε x) := fun x hx h' =>
        hx (Bool.not_inj (by rw [← hs x, ← ht x]; exact h'))
      have hnew : ∀ x, (x ∈ p ∨ ε x ∈ p) → s x ≠ t x := by
        rintro x (hx | hx)
        · exact hdiff x hx
        · have := hflip _ (hdiff _ hx)
          rwa [hε.apply_apply] at this
      have heq : ∀ x, (x ∈ p ∨ ε x ∈ p) → reversePath ε s p x = t x := fun x hx => by
        rw [reversePath_apply hε p hd, ite_eq_left hx]
        exact (Bool.eq_not_of_ne (hnew x hx).symm).symm
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil p hp0
      rw [← hn]
      refine card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
      · rw [mem_filter] at hx ⊢
        refine ⟨mem_univ x, fun hst => hx.2 ?_⟩
        by_cases hxp : x ∈ p ∨ ε x ∈ p
        · exact heq x hxp
        · rw [reversePath_apply hε p hd, ite_eq_right hxp, hst]
      · have := hsub (mem_filter.2 ⟨mem_univ y, hdiff y hy⟩)
        exact (mem_filter.1 this).2 (heq y (Or.inl hy))
    · rw [netInflow_reversePath hε hs hd hp, sub_self, mul_zero, add_zero, h c]

/-- **Two orientations have the same net inflow at every vertex if and only if one is obtained from
the other by reversing directed closed paths one after the other.** -/
theorem netInflow_eq_iff_reflTransGen (hε : IsPairing ε) (hs : IsAlternating ε s)
    (ht : IsAlternating ε t) :
    (∀ a, netInflow v s a = netInflow v t a) ↔ Relation.ReflTransGen (ReversesLoop ε v) s t := by
  refine ⟨reflTransGen_of_excess_eq hε ht hs, fun h => ?_⟩
  suffices IsAlternating ε t ∧ ∀ a, netInflow v s a = netInflow v t a from this.2
  clear ht
  induction h with
  | refl => exact ⟨hs, fun _ => rfl⟩
  | tail _ hstep ih =>
    obtain ⟨c, p, _, hd, hp, rfl⟩ := hstep
    refine ⟨isAlternating_reversePath hε ih.1 p, fun a => ?_⟩
    rw [netInflow_reversePath hε ih.1 hd hp, sub_self, mul_zero, add_zero, ih.2 a]

end Excess

end PhysicsMath.Mathematics
