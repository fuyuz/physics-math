module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Centralizer

/-!
# Pairings of a finite set

A pairing (perfect matching) of a set is an involution without fixed points. Two pairings of a
finite set have a common alternating map to `Bool`: the union of two perfect matchings is
bipartite. A set of `2d` elements has `(2d)!/(d! 2^d) = (2d-1)!!` pairings.

## Main results
- `exists_alternating`: two pairings have a common alternating map
- `card_pairings`: the number of pairings
- `alternatingPairingsEquiv`: the pairings which are alternating for a colouring are the bijections
  between its two colours
-/

@[expose] public section

open Finset Equiv
open scoped Nat

namespace PhysicsMath.Mathematics

variable {D : Type*}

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

end PhysicsMath.Mathematics
