module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.Perm.Centralizer

/-!
# Counting Eulerian orientations

A finite graph, possibly with several edges between the same vertices and with loops, is given by a
finite set `D` of edge ends, an involution `ε` of `D` without fixed points (the two ends of an edge)
and a map `v : D → V` (the vertex of an end). An orientation is a map `s : D → Bool` with
`s (ε x) = !s x`; `s x = true` means that the edge points into `v x`. It is Eulerian if at every
vertex as many ends are ingoing as outgoing.

A *pairing of the ends at the vertices* is a second involution `τ` without fixed points with
`v ∘ τ = v`. For any two pairings `ε` and `τ` there is a map with `s ∘ ε = !s` and `s ∘ τ = !s`:
the union of two perfect matchings is bipartite. Counting the pairs `(τ, s)` in two ways gives the
lower bound on the number of Eulerian orientations.

## Main results
- `exists_alternating`: two pairings have a common alternating colouring
- `card_pairings`: a set of `2d` elements has `(2d)!/(d! 2^d)` pairings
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

/-- A permutation is a pairing if it is an involution without fixed points. -/
structure IsPairing (τ : Perm D) : Prop where
  apply_apply : ∀ x, τ (τ x) = x
  apply_ne : ∀ x, τ x ≠ x

/-- `s` takes different values at the two elements of every pair of `τ`. -/
def IsAlternating (τ : Perm D) (s : D → Bool) : Prop :=
  ∀ x, s (τ x) = !s x

/-- **Two pairings have a common alternating map**: the union of two perfect matchings is
bipartite. -/
theorem exists_alternating [Finite D] {ε τ : Perm D} (hε : IsPairing ε) (hτ : IsPairing τ) :
    ∃ s : D → Bool, IsAlternating ε s ∧ IsAlternating τ s := by
  set g : Perm D := τ * ε with hg
  -- conjugation by `ε` inverts `g`
  have hconj : ∀ (n : ℤ) (x : D), ε ((g ^ n) x) = (g ^ (-n)) (ε x) := by
    have h1 : SemiconjBy ε g g⁻¹ := by
      refine Equiv.ext fun x => ?_
      change ε (τ (ε x)) = g⁻¹ (ε x)
      apply g.injective
      change τ (ε (ε (τ (ε x)))) = g (g⁻¹ (ε x))
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hε.apply_apply, hτ.apply_apply]
    intro n x
    have h2 := congrArg (fun p : Perm D => p x) (h1.zpow_right n).eq
    rw [inv_zpow'] at h2
    exact h2
  have hadd : ∀ (m n : ℤ) (x : D), (g ^ m) ((g ^ n) x) = (g ^ (m + n)) x := fun m n x => by
    rw [zpow_add]; rfl
  have hsep : ∀ x, ¬g.SameCycle x (ε x) := by
    rintro x ⟨n, hn⟩
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
    · refine hε.apply_ne ((g ^ m) x) ?_
      rw [hconj, ← hn, hadd]
      congr 2
      ring
    · refine hτ.apply_ne (ε ((g ^ m) x)) ?_
      change g ((g ^ m) x) = ε ((g ^ m) x)
      rw [hconj, ← hn, hadd]
      conv_lhs => rw [show g ((g ^ m) x) = (g ^ (1 + m)) x by rw [zpow_one_add]; rfl]
      congr 2
      ring
  let c : D → Quotient (Perm.SameCycle.setoid g) := Quotient.mk _
  have hc : ∀ x y, c x = c y ↔ g.SameCycle x y := fun x y => Quotient.eq
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin (Quotient (Perm.SameCycle.setoid g))
  have hne : ∀ x, f (c x) ≠ f (c (ε x)) := fun x h => hsep x ((hc _ _).1 (f.injective h))
  have hτc : ∀ x, c (τ x) = c (ε x) := fun x => by
    refine (hc _ _).2 (Perm.SameCycle.symm ⟨1, ?_⟩)
    change τ (ε (ε x)) = τ x
    rw [hε.apply_apply]
  have hετc : ∀ x, c (ε (τ x)) = c x := fun x => by
    refine (hc _ _).2 ⟨1, ?_⟩
    change τ (ε (ε (τ x))) = x
    rw [hε.apply_apply, hτ.apply_apply]
  have hflip : ∀ a b : Fin n, a ≠ b → decide (b < a) = !decide (a < b) := fun a b h => by
    rw [← decide_not, decide_eq_decide]
    exact ⟨fun h' => h'.asymm, fun h' => lt_of_le_of_ne (not_lt.1 h') h.symm⟩
  refine ⟨fun x => decide (f (c x) < f (c (ε x))), fun x => ?_, fun x => ?_⟩
  · simp only [hε.apply_apply]
    exact hflip _ _ (hne x)
  · simp only [hτc, hετc]
    exact hflip _ _ (hne x)

/-! ### Counting pairings -/

section Count

variable {F : Type*} [Fintype F] [DecidableEq F]

open scoped Classical in
/-- The pairings of a finite set. -/
noncomputable def pairings (F : Type*) [Fintype F] [DecidableEq F] : Finset (Perm F) :=
  univ.filter IsPairing

theorem mem_pairings {σ : Perm F} : σ ∈ pairings F ↔ IsPairing σ := by
  classical simp [pairings]

theorem isPairing_iff_cycleType {d : ℕ} (hF : Fintype.card F = 2 * d) (σ : Perm F) :
    IsPairing σ ↔ σ.cycleType = Multiset.replicate d 2 := by
  constructor
  · intro h
    have hsq : σ ^ 2 = 1 := Equiv.ext fun x => h.apply_apply x
    have hc := Perm.cycleType_of_pow_prime_eq_one hsq
    have hsupp : σ.supportFinset = univ :=
      eq_univ_iff_forall.2 fun x => Perm.mem_supportFinset_iff.2 (h.apply_ne x)
    have hsum := σ.sum_cycleType
    rw [hsupp, card_univ, hF, hc, Multiset.sum_replicate, smul_eq_mul] at hsum
    rw [hc, show σ.cycleType.card = d by omega]
  · intro h
    have hsupp : σ.supportFinset = univ := by
      apply eq_univ_of_card
      rw [← σ.sum_cycleType, h, Multiset.sum_replicate, smul_eq_mul, hF, mul_comm]
    have hsq : σ ^ 2 = 1 := by
      refine orderOf_dvd_iff_pow_eq_one.1 ?_
      rw [← Perm.lcm_cycleType, h]
      exact Multiset.lcm_dvd.2 fun a ha => (Multiset.eq_of_mem_replicate ha).symm ▸ dvd_rfl
    refine ⟨fun x => ?_, fun x => ?_⟩
    · exact congrArg (fun p : Perm F => p x) hsq
    · exact Perm.mem_supportFinset_iff.1 (hsupp ▸ mem_univ x)

/-- **A set of `2d` elements has `(2d)!/(d! 2^d) = (2d-1)!!` pairings.** -/
theorem card_pairings {d : ℕ} (hF : Fintype.card F = 2 * d) :
    (pairings F).card * (2 ^ d * d !) = (2 * d)! := by
  have e : pairings F = univ.filter fun σ : Perm F => σ.cycleType = Multiset.replicate d 2 := by
    ext σ
    simp [mem_pairings, isPairing_iff_cycleType hF]
  have h := Perm.card_of_cycleType_mul_eq F (Multiset.replicate d 2)
  rw [ite_eq_left ⟨by rw [Multiset.sum_replicate, smul_eq_mul, hF, mul_comm], fun a ha =>
    (Multiset.eq_of_mem_replicate ha).ge⟩] at h
  have hprod : (∏ n ∈ (Multiset.replicate d 2).toFinset,
      ((Multiset.replicate d 2).count n)!) = d ! := by
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    · rw [Multiset.toFinset_replicate, ite_eq_right hd, prod_singleton,
        Multiset.count_replicate_self]
  rw [hprod, Multiset.sum_replicate, Multiset.prod_replicate, smul_eq_mul, hF, mul_comm d 2,
    Nat.sub_self, Nat.factorial_zero, one_mul] at h
  rw [e, h]

/-- The pairings which join elements where `s` is `true` to elements where it is `false` are as
many as the bijections between these two sets. -/
def alternatingPairingsEquiv (s : F → Bool) :
    {σ : Perm F // IsPairing σ ∧ IsAlternating σ s}
      ≃ ({x // s x = true} ≃ {x // ¬s x = true}) where
  toFun σ :=
    { toFun := fun x => ⟨σ.1 x.1, by rw [σ.2.2, x.2]; decide⟩
      invFun := fun y => ⟨σ.1 y.1, by
        rw [σ.2.2, Bool.eq_false_of_not_eq_true y.2]; rfl⟩
      left_inv := fun x => Subtype.ext (σ.2.1.apply_apply x.1)
      right_inv := fun y => Subtype.ext (σ.2.1.apply_apply y.1) }
  invFun e :=
    let f : F → F := fun x =>
      if h : s x = true then (e ⟨x, h⟩).1 else (e.symm ⟨x, h⟩).1
    have hf1 : ∀ x (h : s x = true), f x = (e ⟨x, h⟩).1 := fun _ h => dite_eq_left h
    have hf2 : ∀ x (h : ¬s x = true), f x = (e.symm ⟨x, h⟩).1 := fun _ h => dite_eq_right h
    have halt : ∀ x, s (f x) = !s x := fun x => by
      by_cases h : s x = true
      · rw [hf1 x h, h]
        exact Bool.eq_false_of_not_eq_true (e ⟨x, h⟩).2
      · rw [hf2 x h, Bool.eq_false_of_not_eq_true h]
        exact (e.symm ⟨x, h⟩).2
    have hinv : Function.Involutive f := fun x => by
      by_cases h : s x = true
      · rw [hf1 x h, hf2 _ (e ⟨x, h⟩).2]
        simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
      · rw [hf2 x h, hf1 _ (e.symm ⟨x, h⟩).2]
        simp only [Subtype.coe_eta, Equiv.apply_symm_apply]
    ⟨hinv.toPerm f, ⟨hinv, fun x hx => by
      have h1 : s (f x) = !s x := halt x
      have h2 : f x = x := hx
      rw [h2] at h1
      exact (Bool.not_eq_self _).mp h1.symm⟩, halt⟩
  left_inv σ := by
    refine Subtype.ext (Equiv.ext fun x => ?_)
    by_cases h : s x = true
    · exact dite_eq_left h
    · exact dite_eq_right h
  right_inv e := by
    refine Equiv.ext fun x => Subtype.ext ?_
    exact dite_eq_left x.2

end Count

/-! ### Orientations of a graph -/

section Graph

variable [Fintype D] [DecidableEq D] [DecidableEq V]

/-- The number of ingoing minus the number of outgoing ends at the vertex `a`. -/
def excess (v : D → V) (s : D → Bool) (a : V) : ℤ :=
  ∑ x with v x = a, if s x then 1 else -1

open scoped Classical in
/-- The orientations of the edges. -/
noncomputable def orientations (ε : Perm D) : Finset (D → Bool) :=
  univ.filter (IsAlternating ε)

open scoped Classical in
/-- The Eulerian orientations: those with as many ingoing as outgoing ends at every vertex. -/
noncomputable def eulerianOrientations (ε : Perm D) (v : D → V) : Finset (D → Bool) :=
  univ.filter fun s => IsAlternating ε s ∧ ∀ a, excess v s a = 0

theorem mem_orientations {ε : Perm D} {s : D → Bool} :
    s ∈ orientations ε ↔ IsAlternating ε s := by
  classical simp [orientations]

theorem mem_eulerianOrientations {ε : Perm D} {v : D → V} {s : D → Bool} :
    s ∈ eulerianOrientations ε v ↔ IsAlternating ε s ∧ ∀ a, excess v s a = 0 := by
  classical simp [eulerianOrientations]

omit [DecidableEq D] in
/-- The excess is the number of ingoing ends minus the number of outgoing ends. -/
theorem excess_eq_card_sub (v : D → V) (s : D → Bool) (a : V) :
    excess v s a = 2 * (Fintype.card {x : {x // v x = a} // s x.1 = true} : ℤ)
      - Fintype.card {x // v x = a} := by
  have h1 : excess v s a = ∑ x : {x // v x = a}, if s x.1 then (1 : ℤ) else -1 := by
    rw [excess]
    exact sum_subtype _ (by simp) _
  have h2 : ∀ b : Bool, (if b then (1 : ℤ) else -1) = 2 * (if b = true then 1 else 0) - 1 := by
    decide
  rw [h1, sum_congr rfl fun x _ => h2 (s x.1), sum_sub_distrib, ← mul_sum, sum_boole,
    ← Fintype.card_subtype]
  simp

/-- The pairings of the ends at the vertices, vertex by vertex, with a colouring. -/
def localEquiv (v : D → V) (s : D → Bool) :
    {τ : Perm D // IsPairing τ ∧ (∀ x, v (τ x) = v x) ∧ IsAlternating τ s}
      ≃ ∀ a : V, {σ : Perm {x // v x = a} //
          IsPairing σ ∧ IsAlternating σ (fun x => s x.1)} where
  toFun τ a := ⟨τ.1.subtypePerm fun x => by rw [τ.2.2.1],
    ⟨fun x => Subtype.ext (τ.2.1.apply_apply x.1),
      fun x h => τ.2.1.apply_ne x.1 (congrArg Subtype.val h)⟩,
    fun x => τ.2.2.2 x.1⟩
  invFun σ :=
    let f : D → D := fun x => ((σ (v x)).1 ⟨x, rfl⟩).1
    have hf : ∀ a (x : D) (h : v x = a), f x = ((σ a).1 ⟨x, h⟩).1 := by
      rintro a x rfl; rfl
    have hv : ∀ x, v (f x) = v x := fun x => ((σ (v x)).1 ⟨x, rfl⟩).2
    have hinv : Function.Involutive f := fun x => by
      rw [hf (v x) (f x) (hv x)]
      exact congrArg Subtype.val ((σ (v x)).2.1.apply_apply ⟨x, rfl⟩)
    ⟨hinv.toPerm f, ⟨hinv, fun x h =>
      (σ (v x)).2.1.apply_ne ⟨x, rfl⟩ (Subtype.ext h)⟩, hv,
      fun x => (σ (v x)).2.2 ⟨x, rfl⟩⟩
  left_inv _ := Subtype.ext (Equiv.ext fun _ => rfl)
  right_inv σ := by
    funext a
    refine Subtype.ext (Equiv.ext fun ⟨x, h⟩ => Subtype.ext ?_)
    subst h
    rfl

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
      = if ∀ a, excess v s a = 0 then ∏ a, (d a)! else 0 := by
  have h1 : ((localPairings v).filter fun τ => IsAlternating τ s).card
      = ∏ a : V, Fintype.card ({x : {x // v x = a} // s x.1 = true}
          ≃ {x : {x // v x = a} // ¬s x.1 = true}) := by
    rw [← Fintype.card_of_subtype (p := fun τ : Perm D =>
      IsPairing τ ∧ (∀ x, v (τ x) = v x) ∧ IsAlternating τ s)
      ((localPairings v).filter fun τ => IsAlternating τ s)
      (fun τ => by simp [localPairings, and_assoc]),
      Fintype.card_congr (localEquiv v s), Fintype.card_pi]
    exact prod_congr rfl fun a _ =>
      Fintype.card_congr (alternatingPairingsEquiv fun x : {x // v x = a} => s x.1)
  have h2 : ∀ a, excess v s a = 0 ↔
      Fintype.card {x : {x // v x = a} // s x.1 = true} = d a := fun a => by
    rw [excess_eq_card_sub, hd a]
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
    -- the equivalence with the constant colouring forgotten
    exact Fintype.card_congr
      { toFun := fun τ a => ⟨τ.1.subtypePerm fun x => by rw [τ.2.2],
          fun x => Subtype.ext (τ.2.1.apply_apply x.1),
          fun x h => τ.2.1.apply_ne x.1 (congrArg Subtype.val h)⟩
        invFun := fun σ =>
          let f : D → D := fun x => ((σ (v x)).1 ⟨x, rfl⟩).1
          have hf : ∀ a (x : D) (h : v x = a), f x = ((σ a).1 ⟨x, h⟩).1 := by
            rintro a x rfl; rfl
          have hv : ∀ x, v (f x) = v x := fun x => ((σ (v x)).1 ⟨x, rfl⟩).2
          have hinv : Function.Involutive f := fun x => by
            rw [hf (v x) (f x) (hv x)]
            exact congrArg Subtype.val ((σ (v x)).2.apply_apply ⟨x, rfl⟩)
          ⟨hinv.toPerm f, ⟨hinv, fun x h =>
            (σ (v x)).2.apply_ne ⟨x, rfl⟩ (Subtype.ext h)⟩, hv⟩
        left_inv := fun _ => Subtype.ext (Equiv.ext fun _ => rfl)
        right_inv := fun σ => by
          funext a
          refine Subtype.ext (Equiv.ext fun ⟨x, h⟩ => Subtype.ext ?_)
          subst h
          rfl }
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
    rw [excess_eq_card_sub, hd a] at h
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
