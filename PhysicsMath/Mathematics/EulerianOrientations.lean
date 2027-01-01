module

public import PhysicsMath.Mathematics.Pairings
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# Counting Eulerian orientations

A finite graph, possibly with several edges between the same vertices and with loops, is given by a
finite set `D` of edge ends, an involution `ε` of `D` without fixed points (the two ends of an edge)
and a map `v : D → V` (the vertex of an end). An orientation is a map `s : D → Bool` with
`s (ε x) = !s x`; `s x = true` means that the edge points into `v x`. It is Eulerian if at every
vertex as many ends are ingoing as outgoing.

A *pairing of the ends at the vertices* is a second involution `τ` without fixed points with
`v ∘ τ = v`. For any two pairings `ε` and `τ` there is a map with `s ∘ ε = !s` and `s ∘ τ = !s`:
the union of two perfect matchings is bipartite (`Mathematics/Pairings.lean`). Counting the pairs
`(τ, s)` in two ways gives the
lower bound on the number of Eulerian orientations.

## Main results
- `two_mul_prod_le_card_mul_prod`: if vertex `a` has `2 d a` ends and `D` is not empty, then
  `2 ∏ (2d)!/(d! 2^d) ≤ W ∏ d!`, where `W` is the number of Eulerian orientations
- `card_eulerian_le_prod_choose`: for a bipartite graph, `W ≤ ∏_{a ∈ A} C(2 d a, d a)`, where `A`
  is one of the two classes of vertices
- `card_orientations`: there are `2^(|D|/2)` orientations

## References
- A. Schrijver, *Bounds on the number of Eulerian orientations*, Combinatorica **3**, 375 (1983):
  the lower bound without the factor `2`, with a different proof, and an upper bound
- L. Pauling, *The structure and entropy of ice and of other crystals with some randomness of
  atomic arrangement*, J. Am. Chem. Soc. **57**, 2680 (1935)
-/

@[expose] public section

open Finset Equiv
open scoped Nat

namespace PhysicsMath.Mathematics

variable {D V : Type*}

/-! ### Orientations of a graph -/

section Graph

variable [Fintype D] [DecidableEq D] [DecidableEq V]

/-- The number of ingoing minus the number of outgoing ends at the vertex `a`. -/
def netInflow (v : D → V) (s : D → Bool) (a : V) : ℤ :=
  ∑ x with v x = a, if s x then 1 else -1

open scoped Classical in
/-- The orientations of the edges. -/
noncomputable def orientations (ε : Perm D) : Finset (D → Bool) :=
  univ.filter (IsAlternating ε)

open scoped Classical in
/-- The Eulerian orientations: those with as many ingoing as outgoing ends at every vertex. -/
noncomputable def eulerianOrientations (ε : Perm D) (v : D → V) : Finset (D → Bool) :=
  univ.filter fun s => IsAlternating ε s ∧ ∀ a, netInflow v s a = 0

theorem mem_orientations {ε : Perm D} {s : D → Bool} :
    s ∈ orientations ε ↔ IsAlternating ε s := by
  classical simp [orientations]

theorem mem_eulerianOrientations {ε : Perm D} {v : D → V} {s : D → Bool} :
    s ∈ eulerianOrientations ε v ↔ IsAlternating ε s ∧ ∀ a, netInflow v s a = 0 := by
  classical simp [eulerianOrientations]

omit [DecidableEq D] in
/-- The net inflow is the number of ingoing ends minus the number of outgoing ends. -/
theorem netInflow_eq_card_sub (v : D → V) (s : D → Bool) (a : V) :
    netInflow v s a = 2 * (Fintype.card {x : {x // v x = a} // s x.1 = true} : ℤ)
      - Fintype.card {x // v x = a} := by
  have h1 : netInflow v s a = ∑ x : {x // v x = a}, if s x.1 then (1 : ℤ) else -1 := by
    rw [netInflow]
    exact sum_subtype _ (by simp) _
  have h2 : ∀ b : Bool, (if b then (1 : ℤ) else -1) = 2 * (if b = true then 1 else 0) - 1 := by
    decide
  rw [h1, sum_congr rfl fun x _ => h2 (s x.1), sum_sub_distrib, ← mul_sum, sum_boole,
    ← Fintype.card_subtype]
  simp

/-- The map of all ends put together from permutations of the ends at the single vertices. -/
def glueFibres (v : D → V) (σ : ∀ a : V, Perm {x // v x = a}) (x : D) : D :=
  (σ (v x) ⟨x, rfl⟩).1

omit [Fintype D] [DecidableEq D] [DecidableEq V] in
theorem glueFibres_apply {v : D → V} (σ : ∀ a : V, Perm {x // v x = a}) {a : V} {x : D}
    (h : v x = a) : glueFibres v σ x = (σ a ⟨x, h⟩).1 := by
  subst h
  rfl

omit [Fintype D] [DecidableEq D] [DecidableEq V] in
theorem glueFibres_symm {v : D → V} (σ : ∀ a : V, Perm {x // v x = a}) (x : D) :
    glueFibres v (fun a => (σ a).symm) (glueFibres v σ x) = x := by
  rw [glueFibres_apply (v := v) _ (a := v x) (x := glueFibres v σ x) (σ (v x) ⟨x, rfl⟩).2]
  exact congrArg Subtype.val ((σ (v x)).symm_apply_apply ⟨x, rfl⟩)

/-- The permutations which keep the vertex of every end are the families of permutations of the
ends at the single vertices. -/
def fibrePermsEquiv (v : D → V) :
    {τ : Perm D // ∀ x, v (τ x) = v x} ≃ ∀ a : V, Perm {x // v x = a} where
  toFun τ a := τ.1.subtypePerm fun x => by rw [τ.2]
  invFun σ := ⟨⟨glueFibres v σ, glueFibres v fun a => (σ a).symm, glueFibres_symm σ,
    glueFibres_symm fun a => (σ a).symm⟩, fun x => (σ (v x) ⟨x, rfl⟩).2⟩
  left_inv _ := Subtype.ext (Equiv.ext fun _ => rfl)
  right_inv σ := by
    funext a
    exact Equiv.ext fun x => Subtype.ext (glueFibres_apply σ x.2)

omit [Fintype D] [DecidableEq D] [DecidableEq V] in
private theorem isPairing_iff_fibre {v : D → V} (τ : {τ : Perm D // ∀ x, v (τ x) = v x}) :
    IsPairing τ.1 ↔ ∀ a, IsPairing (fibrePermsEquiv v τ a) := by
  refine ⟨fun h a => ⟨fun x => Subtype.ext (h.apply_apply x.1),
    fun x hx => h.apply_ne x.1 (congrArg Subtype.val hx)⟩, fun h => ⟨fun x => ?_, fun x hx => ?_⟩⟩
  · exact congrArg Subtype.val ((h (v x)).apply_apply ⟨x, rfl⟩)
  · exact (h (v x)).apply_ne ⟨x, rfl⟩ (Subtype.ext hx)

/-- The pairings of the ends at the vertices with a given alternating map, vertex by vertex. -/
private def alternatingPairingsByVertex (v : D → V) (s : D → Bool) :
    {τ : Perm D // IsPairing τ ∧ (∀ x, v (τ x) = v x) ∧ IsAlternating τ s}
      ≃ ∀ a : V, {σ : Perm {x // v x = a} //
          IsPairing σ ∧ IsAlternating σ (fun x => s x.1)} :=
  ((Equiv.subtypeEquivRight fun _ => by rw [and_left_comm, ← and_assoc, and_comm]).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun τ : Perm D => ∀ x, v (τ x) = v x)
      fun τ => IsPairing τ ∧ IsAlternating τ s).symm).trans
    ((Equiv.subtypeEquiv (fibrePermsEquiv v)
      (q := fun σ => ∀ a, IsPairing (σ a) ∧ IsAlternating (σ a) (fun x => s x.1))
      fun τ => by
        rw [forall_and, isPairing_iff_fibre]
        exact and_congr_right fun _ => ⟨fun h a x => h x.1, fun h x => h (v x) ⟨x, rfl⟩⟩).trans
      (Equiv.subtypePiEquivPi (p := fun (a : V) (σ : Perm {x // v x = a}) =>
        IsPairing σ ∧ IsAlternating σ fun x => s x.1)))

/-- The pairings of the ends at the vertices, vertex by vertex. -/
private def pairingsByVertex (v : D → V) :
    {τ : Perm D // IsPairing τ ∧ ∀ x, v (τ x) = v x}
      ≃ ∀ a : V, {σ : Perm {x // v x = a} // IsPairing σ} :=
  ((Equiv.subtypeEquivRight fun _ => and_comm).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun τ : Perm D => ∀ x, v (τ x) = v x)
      IsPairing).symm).trans
    ((Equiv.subtypeEquiv (fibrePermsEquiv v) (q := fun σ => ∀ a, IsPairing (σ a))
      isPairing_iff_fibre).trans
      (Equiv.subtypePiEquivPi (p := fun (a : V) (σ : Perm {x // v x = a}) => IsPairing σ)))

variable [Fintype V] (v : D → V) (d : V → ℕ)

open scoped Classical in
/-- The pairings of the ends at the vertices. -/
private noncomputable def localPairings : Finset (Perm D) :=
  univ.filter fun τ => IsPairing τ ∧ ∀ x, v (τ x) = v x

variable {v d}

open scoped Classical in
private theorem card_alternating_localPairings (s : D → Bool)
    (hd : ∀ a, Fintype.card {x // v x = a} = 2 * d a) :
    ((localPairings v).filter fun τ => IsAlternating τ s).card
      = if ∀ a, netInflow v s a = 0 then ∏ a, (d a)! else 0 := by
  have h1 : ((localPairings v).filter fun τ => IsAlternating τ s).card
      = ∏ a : V, Fintype.card ({x : {x // v x = a} // s x.1 = true}
          ≃ {x : {x // v x = a} // ¬s x.1 = true}) := by
    rw [← Fintype.card_of_subtype (p := fun τ : Perm D =>
      IsPairing τ ∧ (∀ x, v (τ x) = v x) ∧ IsAlternating τ s)
      ((localPairings v).filter fun τ => IsAlternating τ s)
      (fun τ => by simp [localPairings, and_assoc]),
      Fintype.card_congr (alternatingPairingsByVertex v s), Fintype.card_pi]
    exact prod_congr rfl fun a _ =>
      Fintype.card_congr (alternatingPairingsEquiv fun x : {x // v x = a} => s x.1)
  have h2 : ∀ a, netInflow v s a = 0 ↔
      Fintype.card {x : {x // v x = a} // s x.1 = true} = d a := fun a => by
    rw [netInflow_eq_card_sub, hd a]
    omega
  have h3 : ∀ a, Fintype.card {x : {x // v x = a} // ¬s x.1 = true}
      = 2 * d a - Fintype.card {x : {x // v x = a} // s x.1 = true} := fun a => by
    rw [Fintype.card_subtype_compl, hd a]
  rw [h1]
  split_ifs with h
  · refine prod_congr rfl fun a _ => ?_
    have ha := (h2 a).1 (h a)
    have hb : Fintype.card {x : {x // v x = a} // ¬s x.1 = true} = d a := by
      rw [h3, ha]; omega
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (ha.trans hb.symm)), ha]
  · obtain ⟨a, ha⟩ := not_forall.1 h
    refine prod_eq_zero (mem_univ a) (Fintype.card_eq_zero_iff.2 ⟨fun e => ?_⟩)
    have he := Fintype.card_congr e
    rw [h3] at he
    have hle := Fintype.card_subtype_le (fun x : {x // v x = a} => s x.1 = true)
    rw [hd a] at hle
    exact ha ((h2 a).2 (by omega))

open scoped Classical in
private theorem card_localPairings (hd : ∀ a, Fintype.card {x // v x = a} = 2 * d a) :
    (localPairings v).card * ∏ a, (2 ^ d a * (d a)!) = ∏ a, (2 * d a)! := by
  have e : (localPairings v).card = ∏ a : V, (pairings {x // v x = a}).card := by
    have h1 : ∀ a, (pairings {x // v x = a}).card
        = Fintype.card {σ : Perm {x // v x = a} // IsPairing σ} := fun a =>
      (Fintype.card_of_subtype _ fun _ => mem_pairings).symm
    rw [prod_congr rfl fun a _ => h1 a, ← Fintype.card_pi,
      ← Fintype.card_of_subtype (p := fun τ : Perm D => IsPairing τ ∧ ∀ x, v (τ x) = v x)
        (localPairings v) (fun τ => by simp [localPairings])]
    exact Fintype.card_congr (pairingsByVertex v)
  rw [e, ← prod_mul_distrib]
  exact prod_congr rfl fun a _ => card_pairings (hd a)

/-- **Lower bound on the number of Eulerian orientations**: if the vertex `a` has `2 d a` ends and
there is an edge at all, then `2 ∏ (2 d a)!/(d a! 2^(d a)) ≤ W ∏ (d a)!`. Both sides count, up
to the factor `2`, the pairs of a pairing of the ends at the vertices and an orientation which is
alternating for it. -/
theorem two_mul_prod_le_card_mul_prod [Nonempty D] {ε : Perm D} (hε : IsPairing ε)
    (hd : ∀ a, Fintype.card {x // v x = a} = 2 * d a) :
    2 * ∏ a, (2 * d a)! ≤ (eulerianOrientations ε v).card * (∏ a, (d a)!)
      * ∏ a, (2 ^ d a * (d a)!) := by
  classical
  rw [← card_localPairings hd, ← mul_assoc]
  refine Nat.mul_le_mul_right _ ?_
  have h1 : ∀ τ ∈ localPairings v,
      2 ≤ ((orientations ε).filter fun s => IsAlternating τ s).card := by
    intro τ hτ
    obtain ⟨s, hsε, hsτ⟩ := exists_alternating hε (mem_filter.1 hτ).2.1
    have hne : s ≠ fun x => !s x := fun h => by
      obtain ⟨x⟩ := ‹Nonempty D›
      exact (Bool.not_eq_self _).mp (congrFun h x).symm
    refine (card_pair hne).symm.le.trans (card_le_card fun t ht => ?_)
    rw [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact mem_filter.2 ⟨mem_orientations.2 hsε, hsτ⟩
    · exact mem_filter.2 ⟨mem_orientations.2 fun x => congrArg not (hsε x),
        fun x => congrArg not (hsτ x)⟩
  have h2 : ∑ τ ∈ localPairings v, ((orientations ε).filter fun s => IsAlternating τ s).card
      = ∑ s ∈ orientations ε, ((localPairings v).filter fun τ => IsAlternating τ s).card := by
    simp only [card_filter]
    rw [sum_comm]
  have h3 : ∑ s ∈ orientations ε, ((localPairings v).filter fun τ => IsAlternating τ s).card
      = (eulerianOrientations ε v).card * ∏ a, (d a)! := by
    rw [sum_congr rfl fun s _ => card_alternating_localPairings s hd, sum_ite, sum_const_zero,
      add_zero, sum_const, smul_eq_mul]
    congr 2
    ext s
    simp [mem_orientations, mem_eulerianOrientations]
  rw [← h3, ← h2, mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum h1

omit [Fintype V] in
/-- **Upper bound for bipartite graphs**: if every edge joins a vertex of `A` to a vertex outside
`A`, an Eulerian orientation is fixed by its values at the ends in `A`, and at each vertex of `A`
half of the ends are ingoing. -/
theorem card_eulerian_le_prod_choose {ε : Perm D} (A : Finset V)
    (hA : ∀ x, v x ∈ A ↔ v (ε x) ∉ A)
    (hd : ∀ a, Fintype.card {x // v x = a} = 2 * d a) :
    (eulerianOrientations ε v).card ≤ ∏ a ∈ A, (2 * d a).choose (d a) := by
  classical
  let T : ∀ a : V, Finset (Finset {x // v x = a}) := fun a => univ.powersetCard (d a)
  have hcard : (A.pi T).card = ∏ a ∈ A, (2 * d a).choose (d a) := by
    rw [card_pi]
    exact prod_congr rfl fun a _ => by rw [card_powersetCard, card_univ, hd a]
  rw [← hcard]
  refine card_le_card_of_injOn
    (fun s a _ => univ.filter fun x : {x // v x = a} => s x.1 = true) (fun s hs => ?_) ?_
  · refine mem_pi.2 fun a _ => mem_powersetCard.2 ⟨subset_univ _, ?_⟩
    have h := (mem_eulerianOrientations.1 hs).2 a
    rw [netInflow_eq_card_sub, hd a] at h
    rw [← Fintype.card_subtype]
    omega
  · intro s hs t ht hst
    have hA' : ∀ x, v x ∈ A → s x = t x := fun x hx => by
      have h := congrFun (congrFun hst (v x)) hx
      have h' := Finset.ext_iff.1 h ⟨x, rfl⟩
      simp only [mem_filter, mem_univ, true_and] at h'
      exact Bool.eq_iff_iff.2 h'
    funext x
    by_cases hx : v x ∈ A
    · exact hA' x hx
    · have hx' : v (ε x) ∈ A := not_not.1 fun h => hx ((hA x).2 h)
      have h := hA' (ε x) hx'
      rw [(mem_eulerianOrientations.1 hs).1, (mem_eulerianOrientations.1 ht).1] at h
      exact Bool.not_inj h

/-- **There are `2^(|D|/2)` orientations**, two for every edge. -/
theorem card_orientations {ε : Perm D} (hε : IsPairing ε) {m : ℕ} (hm : Fintype.card D = 2 * m) :
    (orientations ε).card = 2 ^ m := by
  classical
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin D
  have hne : ∀ x, f x ≠ f (ε x) := fun x h => hε.apply_ne x (f.injective h).symm
  set R : Finset D := univ.filter fun x => f x < f (ε x) with hR
  have hmemR : ∀ x, ε x ∈ R ↔ x ∉ R := fun x => by
    simp only [hR, mem_filter, mem_univ, true_and, hε.apply_apply]
    exact ⟨fun h => h.asymm, fun h => lt_of_le_of_ne (not_lt.1 h) (hne x).symm⟩
  have hRc : R.card = Rᶜ.card := by
    refine card_nbij' ε ε (fun x hx => ?_) (fun x hx => ?_)
      (fun x _ => hε.apply_apply x) (fun x _ => hε.apply_apply x)
    · exact mem_compl.2 fun h => (hmemR x).1 h hx
    · exact (hmemR x).2 (mem_compl.1 hx)
  have hRm : R.card = m := by
    have := card_add_card_compl R
    omega
  have e : (orientations ε).card = (univ : Finset (R → Bool)).card := by
    refine card_bij (fun s _ x => s x.1) (fun _ _ => mem_univ _) (fun s hs t ht h => ?_)
      (fun g _ => ?_)
    · funext x
      by_cases hx : x ∈ R
      · exact congrFun h ⟨x, hx⟩
      · have h' := congrFun h ⟨ε x, (hmemR x).2 hx⟩
        rw [mem_orientations.1 hs, mem_orientations.1 ht] at h'
        exact Bool.not_inj h'
    · let s : D → Bool := fun x =>
        if h : x ∈ R then g ⟨x, h⟩ else !g ⟨ε x, by_contra fun h' => h ((hmemR x).not_left.1 h')⟩
      refine ⟨s, mem_orientations.2 fun x => ?_, funext fun x => dite_eq_left x.2⟩
      by_cases hx : x ∈ R
      · have h' : ε x ∉ R := fun h => (hmemR x).1 h hx
        have e1 : s x = g ⟨x, hx⟩ := dite_eq_left hx
        have e2 : s (ε x) = !g ⟨x, hx⟩ := by
          refine (dite_eq_right h').trans (congrArg (fun z => !g z) (Subtype.ext ?_))
          exact hε.apply_apply x
        rw [e1, e2]
      · have h' : ε x ∈ R := (hmemR x).2 hx
        have e1 : s (ε x) = g ⟨ε x, h'⟩ := dite_eq_left h'
        have e2 : s x = !g ⟨ε x, h'⟩ := dite_eq_right hx
        rw [e1, e2, Bool.not_not]
  rw [e, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hRm]

end Graph

end PhysicsMath.Mathematics
