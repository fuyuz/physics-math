module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Subsets that hang together with a set of roots, and how many there are

Let `adj` be a relation on a finite set and `F` a set of roots. A set `S` is *anchored* at `F` if
every element of `S` can be reached from an element of `F ∩ S` by steps inside `S`. If every
element has at most `D` neighbours, the anchored sets satisfy `∑_S t^|S| ≤ 2^|F|` for
`t · 2^D ≤ 1`. This is the estimate behind cluster expansions: the number of anchored sets grows at
most exponentially with their size.

## Main definitions
- `Reaches`, `anchoredPart`: the part of a set that is reached from the roots

## Main results
- `anchoredPart_union`: adding elements that do not touch the anchored part does not change it
- `sum_pow_card_anchored_le`: the counting bound
-/

@[expose] public section

open Finset

namespace PhysicsMath.Mathematics

variable {α : Type*} (adj : α → α → Prop)

/-- `a` is reached from a root in `F` by a chain of steps inside `S`. -/
inductive Reaches (F S : Finset α) : α → Prop
  | root {a} : a ∈ F → a ∈ S → Reaches F S a
  | step {a b} : Reaches F S a → b ∈ S → adj a b → Reaches F S b

variable {adj} {F F' S T : Finset α}

theorem Reaches.mem {a : α} (h : Reaches adj F S a) : a ∈ S := by
  cases h <;> assumption

theorem Reaches.mono (hF : F ⊆ F') (hS : S ⊆ T) {a : α} (h : Reaches adj F S a) :
    Reaches adj F' T a := by
  induction h with
  | root h1 h2 => exact .root (hF h1) (hS h2)
  | step _ h2 h3 ih => exact .step ih (hS h2) h3

variable (adj) in
open Classical in
/-- The elements of `S` that are reached from the roots. -/
noncomputable def anchoredPart (F S : Finset α) : Finset α := S.filter (Reaches adj F S)

theorem mem_anchoredPart {a : α} : a ∈ anchoredPart adj F S ↔ Reaches adj F S a := by
  classical
  rw [anchoredPart, mem_filter, and_iff_right_of_imp Reaches.mem]

theorem anchoredPart_subset : anchoredPart adj F S ⊆ S := by
  classical exact filter_subset _ _

theorem Reaches.anchoredPart {a : α} (h : Reaches adj F S a) :
    Reaches adj F (anchoredPart adj F S) a := by
  induction h with
  | root h1 h2 => exact .root h1 (mem_anchoredPart.mpr (.root h1 h2))
  | step h1 h2 h3 ih => exact .step ih (mem_anchoredPart.mpr (.step h1 h2 h3)) h3

theorem anchoredPart_anchoredPart :
    anchoredPart adj F (anchoredPart adj F S) = anchoredPart adj F S :=
  anchoredPart_subset.antisymm fun _ ha =>
    mem_anchoredPart.mpr (mem_anchoredPart.mp ha).anchoredPart

/-- Adding elements that are no roots and not adjacent to the anchored set does not change its
anchored part. -/
theorem anchoredPart_union [DecidableEq α] (hS : anchoredPart adj F S = S)
    (hF : ∀ b ∈ T, b ∉ F) (hadj : ∀ a ∈ S, ∀ b ∈ T, ¬adj a b) :
    anchoredPart adj F (S ∪ T) = S := by
  refine Subset.antisymm (fun a ha => ?_) fun a ha => ?_
  · have h : ∀ x, Reaches adj F (S ∪ T) x → x ∈ S := by
      intro x hx
      induction hx with
      | root h1 h2 =>
        exact (mem_union.mp h2).resolve_right fun h => hF _ h h1
      | step _ h2 h3 ih =>
        exact (mem_union.mp h2).resolve_right fun h => hadj _ ih _ h h3
    exact h a (mem_anchoredPart.mp ha)
  · rw [← hS, mem_anchoredPart] at ha
    exact mem_anchoredPart.mpr (ha.mono subset_rfl subset_union_left)

/-- Removing one element `v`: what is anchored at `F` with `v` is anchored at `F` and the
neighbours of `v` without it. -/
private theorem anchoredPart_erase [DecidableEq α] {N : Finset α} {v : α}
    (hN : ∀ b, adj v b → b ∈ N) (hS : anchoredPart adj F S = S) :
    anchoredPart adj (F ∪ N) (S.erase v) = S.erase v := by
  refine anchoredPart_subset.antisymm fun a ha => mem_anchoredPart.mpr ?_
  have h : ∀ x, Reaches adj F S x → x ≠ v → Reaches adj (F ∪ N) (S.erase v) x := by
    intro x hx
    induction hx with
    | root h1 h2 => exact fun hv => .root (mem_union_left _ h1) (mem_erase.mpr ⟨hv, h2⟩)
    | @step c b _ h2 h3 ih =>
      intro hv
      by_cases hc : c = v
      · exact .root (mem_union_right _ (hN _ (hc ▸ h3))) (mem_erase.mpr ⟨hv, h2⟩)
      · exact .step (ih hc) (mem_erase.mpr ⟨hv, h2⟩) h3
  obtain ⟨hv, haS⟩ := mem_erase.mp ha
  rw [← hS, mem_anchoredPart] at haS
  exact h a haS hv

open Classical in
/-- **The number of anchored sets**: if every element has at most `D` neighbours and
`t · 2^D ≤ 1`, then `∑ t^|S| ≤ 2^|F|`, summed over the subsets `S` of `A` anchored at `F`. -/
theorem sum_pow_card_anchored_le [DecidableEq α] {N : α → Finset α} {D : ℕ}
    (hN : ∀ a b, adj a b → b ∈ N a) (hD : ∀ a, (N a).card ≤ D) {t : ℝ} (ht : 0 ≤ t)
    (htD : t * 2 ^ D ≤ 1) (A F : Finset α) :
    ∑ S ∈ A.powerset.filter (fun S => anchoredPart adj F S = S), t ^ S.card
      ≤ 2 ^ (F ∩ A).card := by
  induction A using Finset.strongInduction generalizing F with
  | _ A ih =>
    by_cases hFA : F ∩ A = ∅
    · have h : A.powerset.filter (fun S => anchoredPart adj F S = S) ⊆ {∅} := by
        intro S hS
        obtain ⟨hSA, hS⟩ := mem_filter.mp hS
        rw [mem_powerset] at hSA
        refine mem_singleton.mpr (eq_empty_of_forall_notMem fun a ha => ?_)
        rw [← hS, mem_anchoredPart] at ha
        have : ∀ x, ¬Reaches adj F S x := fun x hx => by
          induction hx with
          | root h1 h2 => exact eq_empty_iff_forall_notMem.mp hFA _ (mem_inter.mpr ⟨h1, hSA h2⟩)
          | step _ _ _ ih => exact ih
        exact this a ha
      refine (sum_le_sum_of_subset_of_nonneg h fun _ _ _ => pow_nonneg ht _).trans ?_
      simp [hFA]
    obtain ⟨v, hv⟩ := ne_empty_iff_nonempty.mp hFA
    have hvA := (mem_inter.mp hv).2
    set 𝒜 := A.powerset.filter (fun S => anchoredPart adj F S = S) with h𝒜
    have hcard : (F ∩ A.erase v).card + 1 = (F ∩ A).card := by
      rw [inter_erase, card_erase_add_one hv]
    -- The sets without `v`.
    have h0 : ∑ S ∈ 𝒜.filter (fun S => v ∉ S), t ^ S.card ≤ 2 ^ (F ∩ A.erase v).card := by
      refine (sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun _ _ _ => pow_nonneg ht _).trans
        (ih _ (erase_ssubset hvA) F)
      simp only [h𝒜, mem_filter, mem_powerset] at hS ⊢
      exact ⟨subset_erase.mpr ⟨hS.1.1, hS.2⟩, hS.1.2⟩
    -- The sets with `v`.
    have h1 : ∑ S ∈ 𝒜.filter (fun S => v ∈ S), t ^ S.card
        ≤ t * 2 ^ ((F ∩ A.erase v).card + D) := by
      have hinj : Set.InjOn (fun S : Finset α => S.erase v) (𝒜.filter fun S => v ∈ S) := by
        intro S hS T hT h
        rw [coe_filter] at hS hT
        rw [← insert_erase hS.2, ← insert_erase hT.2]
        exact congrArg (insert v) h
      have hterm : ∀ S ∈ 𝒜.filter (fun S => v ∈ S), t ^ S.card = t * t ^ (S.erase v).card :=
        fun S hS => by rw [← pow_succ', card_erase_add_one (mem_filter.mp hS).2]
      rw [sum_congr rfl hterm, ← mul_sum, ← sum_image (f := fun S => t ^ S.card) hinj]
      refine mul_le_mul_of_nonneg_left ?_ ht
      refine (sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun _ _ _ => pow_nonneg ht _).trans
        ((ih _ (erase_ssubset hvA) (F ∪ N v)).trans (pow_le_pow_right₀ one_le_two ?_))
      · obtain ⟨T, hT, rfl⟩ := mem_image.mp hS
        simp only [h𝒜, mem_filter, mem_powerset] at hT ⊢
        exact ⟨erase_subset_erase _ hT.1.1, anchoredPart_erase (hN v) hT.1.2⟩
      · rw [union_inter_distrib_right]
        exact (card_union_le _ _).trans
          (Nat.add_le_add_left ((card_le_card inter_subset_left).trans (hD v)) _)
    rw [← sum_filter_add_sum_filter_not 𝒜 (fun S => v ∈ S), ← hcard, pow_succ]
    refine (add_le_add h1 h0).trans ?_
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_right htD
      (pow_nonneg (zero_le_two (α := ℝ)) (F ∩ A.erase v).card)]

end PhysicsMath.Mathematics
