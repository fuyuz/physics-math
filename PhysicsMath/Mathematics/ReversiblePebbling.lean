module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Logic.Relation
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring

/-!
# The reversible pebble game on a line

Pebbles lie on the positions `1, 2, …`. A pebble may be put on or taken from the position `x` if
`x = 1` or there is a pebble on `x - 1`. With at most `n` pebbles on the line at any time, starting
from the empty line, no position beyond `2^n - 1` can ever be reached, and `2^n - 1` can.
Pure combinatorics; no physical assumption is used.

## Main results
- `PebbleReach.add_one_le_two_pow`: the upper bound
- `exists_pebbleReach_two_pow_sub_one`: it is attained

## References
- F. Chung, P. Diaconis, R. Graham, *Combinatorics for the East Model*, Adv. Appl. Math.
  **27**, 192 (2001)
- P. Sollich, M. R. Evans, *Glassy Time-Scale Divergence and Anomalous Coarsening in a Kinetically
  Constrained Spin Chain*, Phys. Rev. Lett. **83**, 3238 (1999)
-/

@[expose] public section

open Finset Relation
open scoped symmDiff

namespace PhysicsMath.Mathematics

variable {n m x a : ℕ} {S T U : Finset ℕ}

/-- A move of the pebble game: the pebble at `x ≥ 1` is put or taken, if `x = 1` or there is a
pebble at `x - 1`. -/
def PebbleStep (S T : Finset ℕ) : Prop := ∃ x, 1 ≤ x ∧ (x = 1 ∨ x - 1 ∈ S) ∧ T = S ∆ {x}

/-- A move with at most `n` pebbles before and after. -/
def BoundedPebbleStep (n : ℕ) (S T : Finset ℕ) : Prop := PebbleStep S T ∧ #S ≤ n ∧ #T ≤ n

/-- `T` can be reached from `S` with at most `n` pebbles. -/
def PebbleReach (n : ℕ) : Finset ℕ → Finset ℕ → Prop := ReflTransGen (BoundedPebbleStep n)

private theorem mem_symmDiff_singleton {y : ℕ} : y ∈ S ∆ {x} ↔ ¬(y ∈ S ↔ y = x) := by
  rw [mem_symmDiff, mem_singleton]
  tauto

theorem PebbleStep.symm (h : PebbleStep S T) : PebbleStep T S := by
  obtain ⟨x, hx, h, rfl⟩ := h
  refine ⟨x, hx, h.imp_right fun h => ?_, (symmDiff_symmDiff_cancel_right _ _).symm⟩
  rw [mem_symmDiff_singleton]
  have : x - 1 ≠ x := by omega
  simpa [this] using h

/-- The moves are reversible. -/
theorem PebbleReach.symm (h : PebbleReach n S T) : PebbleReach n T S := by
  have : Std.Symm (BoundedPebbleStep n) := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  exact Std.Symm.symm (r := ReflTransGen (BoundedPebbleStep n)) _ _ h

theorem PebbleReach.trans (h : PebbleReach n S T) (h' : PebbleReach n T U) : PebbleReach n S U :=
  ReflTransGen.trans h h'

theorem PebbleReach.mono (h : PebbleReach n S T) (hnm : n ≤ m) : PebbleReach m S T :=
  ReflTransGen.mono (fun _ _ h => ⟨h.1, h.2.1.trans hnm, h.2.2.trans hnm⟩) _ _ h

/-! ### The upper bound -/

/-- The pebbles up to the position `a`. -/
private def lower (a : ℕ) (S : Finset ℕ) : Finset ℕ := {s ∈ S | s ≤ a}

/-- The pebbles beyond `a`, counted from `a`. -/
private def upper (a : ℕ) (S : Finset ℕ) : Finset ℕ := {s ∈ S | a < s}.image (· - a)

private theorem mem_upper {y : ℕ} : y ∈ upper a S ↔ 0 < y ∧ y + a ∈ S := by
  simp only [upper, mem_image, mem_filter]
  constructor
  · rintro ⟨s, ⟨hs, has⟩, rfl⟩
    exact ⟨by omega, by rwa [Nat.sub_add_cancel has.le]⟩
  · rintro ⟨hy, h⟩
    exact ⟨y + a, ⟨h, by omega⟩, by omega⟩

private theorem card_lower_add_card_upper (a : ℕ) (S : Finset ℕ) :
    #(lower a S) + #(upper a S) = #S := by
  rw [upper, card_image_of_injOn, lower]
  · simpa only [not_le] using card_filter_add_card_filter_not (s := S) (· ≤ a)
  · intro s hs t ht h
    simp only [coe_filter, Set.mem_ofPred_eq] at hs ht h
    omega

/-- A move on the line is either a move of the pebbles up to `a` or one of those beyond `a`, and
each part moves by the same rules. -/
private theorem PebbleStep.split (a : ℕ) (h : PebbleStep S T) :
    PebbleStep (lower a S) (lower a T) ∧ upper a T = upper a S
      ∨ lower a T = lower a S ∧ PebbleStep (upper a S) (upper a T)
        ∧ (upper a S = ∅ → a ≠ 0 → a ∈ lower a T) := by
  obtain ⟨x, hx, hfree, rfl⟩ := h
  by_cases hxa : x ≤ a
  · refine .inl ⟨⟨x, hx, hfree.imp_right fun h => ?_, ?_⟩, ?_⟩
    · exact mem_filter.2 ⟨h, by omega⟩
    · ext y
      simp only [lower, mem_filter, mem_symmDiff_singleton]
      by_cases hy : y = x <;> simp [hy, hxa]
    · ext y
      rw [mem_upper, mem_upper, mem_symmDiff_singleton]
      refine and_congr_right fun hy => ?_
      have : y + a ≠ x := by omega
      simp [this]
  · have hlow : lower a (S ∆ {x}) = lower a S := by
      ext y
      simp only [lower, mem_filter, mem_symmDiff_singleton]
      refine and_congr_left fun hy => ?_
      have : y ≠ x := by omega
      simp [this]
    refine .inr ⟨hlow, ⟨x - a, by omega, ?_, ?_⟩, fun h0 ha => ?_⟩
    · rcases hfree with h1 | h1
      · exact .inl (by omega)
      · by_cases h2 : x = a + 1
        · exact .inl (by omega)
        · refine .inr (mem_upper.2 ⟨by omega, ?_⟩)
          rwa [show x - a - 1 + a = x - 1 by omega]
    · ext y
      rw [mem_upper, mem_symmDiff_singleton, mem_symmDiff_singleton, mem_upper]
      rcases Nat.eq_zero_or_pos y with rfl | hy
      · have : 0 ≠ x - a := by omega
        simp [this]
      · have : y + a = x ↔ y = x - a := by omega
        simp [hy, this]
    · rw [hlow]
      rcases hfree with h1 | h1
      · omega
      · refine mem_filter.2 ⟨?_, le_rfl⟩
        by_cases h2 : x - 1 ≤ a
        · rwa [show a = x - 1 by omega]
        · have : x - 1 - a ∈ upper a S :=
            mem_upper.2 ⟨by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
          simp [h0] at this

/-- **With at most `n` pebbles one cannot go beyond `2^n - 1`.** -/
theorem PebbleReach.add_one_le_two_pow (h : PebbleReach n ∅ S) (hx : x ∈ S) : x + 1 ≤ 2 ^ n := by
  induction n generalizing S x with
  | zero =>
    have h0 : S = ∅ := by
      rcases ReflTransGen.cases_tail h with h | ⟨_, _, h⟩
      · exact h
      · exact card_eq_zero.1 (Nat.le_zero.1 h.2.2)
    simp [h0] at hx
  | succ n ih =>
    set a := 2 ^ n with ha
    have ha0 : a ≠ 0 := (Nat.two_pow_pos n).ne'
    -- while there are pebbles beyond `a`, the pebbles up to `a` come from a state with one at `a`
    have key : upper a S = ∅ ∨ PebbleReach n ∅ (upper a S)
        ∧ ∃ A, a ∈ A ∧ PebbleReach n A (lower a S) := by
      clear hx
      induction h with
      | refl => exact .inl (by simp [upper])
      | @tail S T _ hstep ih' =>
        rcases eq_or_ne (upper a T) ∅ with hT | hT
        · exact .inl hT
        refine .inr ?_
        obtain ⟨hs, hS, hTc⟩ := hstep
        have hcS := card_lower_add_card_upper a S
        have hcT := card_lower_add_card_upper a T
        have hUT := card_pos.2 (ne_empty_iff_nonempty.1 hT)
        have hR : PebbleReach n ∅ (upper a S) := by
          rcases ih' with h0 | h0
          · rw [h0]
            exact .refl
          · exact h0.1
        -- the pebbles up to `a` after the move
        have hA : ∃ A, a ∈ A ∧ PebbleReach n A (lower a T) := by
          rcases ih' with h0 | ⟨_, A, haA, hA⟩
          · rcases hs.split a with ⟨_, h2⟩ | ⟨_, _, h3⟩
            · exact absurd (h2.trans h0) hT
            · exact ⟨_, h3 h0 ha0, .refl⟩
          · refine ⟨A, haA, ?_⟩
            rcases eq_or_ne (upper a S) ∅ with h0 | h0
            · rcases hs.split a with ⟨_, h2⟩ | ⟨h1, _, _⟩
              · exact absurd (h2.trans h0) hT
              · rwa [h1]
            have hUS := card_pos.2 (ne_empty_iff_nonempty.1 h0)
            rcases hs.split a with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hA.tail ⟨h1, by omega, by omega⟩
            · rwa [h1]
        refine ⟨?_, hA⟩
        obtain ⟨A, haA, hA⟩ := hA
        -- they cannot all be gone, so at most `n` pebbles are beyond `a`
        have hL : lower a T ≠ ∅ := fun h0 => by
          rw [h0] at hA
          have := ih hA.symm haA
          omega
        have hLT := card_pos.2 (ne_empty_iff_nonempty.1 hL)
        rcases hs.split a with ⟨_, h2⟩ | ⟨h1, h2, _⟩
        · rwa [h2]
        · rw [h1] at hcT hLT
          exact hR.tail ⟨h2, by omega, by omega⟩
    rw [pow_succ, ← ha]
    by_contra hlt
    have hmem : x - a ∈ upper a S :=
      mem_upper.2 ⟨by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
    rcases key with h0 | ⟨h0, _⟩
    · simp [h0] at hmem
    · have := ih h0 hmem
      omega

/-! ### The bound is attained -/

/-- An extra pebble that the path does not touch can be kept on the line. -/
private theorem PebbleReach.insert_far {c : ℕ} (h : PebbleReach n ∅ S) (hc : 2 ^ n ≤ c) :
    PebbleReach (n + 1) {c} (insert c S) := by
  induction h with
  | refl => exact .refl
  | @tail S T hS hstep ih =>
    have hcS : c ∉ S := fun hmem => by
      have := PebbleReach.add_one_le_two_pow hS hmem
      omega
    have hcT : c ∉ T := fun hmem => by
      have := PebbleReach.add_one_le_two_pow (hS.tail hstep) hmem
      omega
    obtain ⟨⟨x, hx, hfree, rfl⟩, h1, h2⟩ := hstep
    have hxc : x ≠ c := by
      rintro rfl
      exact hcT (mem_symmDiff_singleton.2 (by simp [hcS]))
    refine ih.tail ⟨⟨x, hx, hfree.imp_right fun h => mem_insert_of_mem h, ?_⟩, ?_, ?_⟩
    · ext y
      simp only [mem_insert, mem_symmDiff_singleton]
      by_cases hy : y = c
      · subst hy
        simp [hxc.symm]
      · simp [hy]
    · rw [card_insert_of_notMem hcS]
      omega
    · rw [card_insert_of_notMem hcT]
      omega

/-- A path can be repeated behind a pebble at `a` that stays. -/
private theorem PebbleReach.shift (h : PebbleReach n ∅ S) (ha : 1 ≤ a) :
    PebbleReach (n + 1) {a} (insert a (S.image (· + a))) := by
  have hcard : ∀ S : Finset ℕ, #(insert a (S.image (· + a))) ≤ #S + 1 := fun S =>
    (card_insert_le _ _).trans (by rw [card_image_of_injective _ (add_left_injective a)])
  induction h with
  | refl => exact .refl
  | @tail S T hS hstep ih =>
    obtain ⟨⟨x, hx, hfree, rfl⟩, h1, h2⟩ := hstep
    refine ih.tail ⟨⟨x + a, by omega, .inr ?_, ?_⟩,
      (hcard _).trans (by omega), (hcard _).trans (by omega)⟩
    · rcases hfree with rfl | h
      · rw [Nat.add_sub_cancel_left]
        exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_image.2 ⟨x - 1, h, by omega⟩)
    · rw [image_symmDiff _ _ (add_left_injective a), image_singleton]
      ext y
      simp only [mem_insert, mem_symmDiff_singleton]
      by_cases hy : y = a
      · subst hy
        have : x ≠ 0 := by omega
        simp [this]
      · simp [hy]

/-- With `n + 1` pebbles a single pebble can be brought to `2^n`. -/
private theorem pebbleReach_singleton (n : ℕ) : PebbleReach (n + 1) ∅ {2 ^ n} := by
  induction n with
  | zero =>
    exact ReflTransGen.single ⟨⟨1, le_rfl, .inl rfl, rfl⟩, by simp, by simp⟩
  | succ n ih =>
    have hb : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_two_pow
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    -- `{b}`, then `{b, 2b}`, then take `b` away by the first path backwards
    have h1 := PebbleReach.shift ih hb
    rw [image_singleton, ← h2, pair_comm] at h1
    have h3 := (PebbleReach.insert_far ih h2.le).symm
    rw [← h2] at h3
    exact ((ih.mono (Nat.le_succ _)).trans (h1.mono le_rfl)).trans h3

/-- **The position `2^n - 1` can be reached with `n` pebbles.** -/
theorem exists_pebbleReach_two_pow_sub_one (hn : 1 ≤ n) :
    ∃ S, PebbleReach n ∅ S ∧ 2 ^ n - 1 ∈ S := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨{1}, pebbleReach_singleton 0, by simp⟩
  | succ n hn ih =>
    obtain ⟨S, hS, hmem⟩ := ih
    have ha : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_two_pow
    have h2 : 2 ≤ 2 ^ n := le_self_pow₀ one_le_two (by omega)
    refine ⟨_, (pebbleReach_singleton n).trans (PebbleReach.shift hS ha),
      mem_insert_of_mem (mem_image.2 ⟨_, hmem, ?_⟩)⟩
    rw [pow_succ]
    omega

end PhysicsMath.Mathematics
