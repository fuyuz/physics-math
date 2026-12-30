module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The mean over a random subset with independent elements

Each element `a` of a finite set `C` is taken with probability `r a`, independently of the others.
This is the mean of a function of the set taken, as a finite sum. It grows with the probabilities
if the function is increasing (the monotone coupling). Pure mathematics; no physical assumption is
used.

## Main definitions
- `bernoulliMean C r f`

## Main results
- `bernoulliMean_insert`: the recursion over the elements
- `bernoulliMean_mono`: increasing functions have larger means for larger probabilities
- `bernoulliMean_subset`: elements that are never taken can be added
-/

@[expose] public section

open Finset

namespace PhysicsMath.Mathematics

variable {α : Type*} [DecidableEq α] {C U : Finset α} {r r' : α → ℝ} {f g : Finset α → ℝ}

/-- The mean of `f B`, where the random set `B ⊆ C` contains each `a ∈ C` with probability
`r a`, independently. -/
def bernoulliMean (C : Finset α) (r : α → ℝ) (f : Finset α → ℝ) : ℝ :=
  ∑ B ∈ C.powerset, (∏ a ∈ C, if a ∈ B then r a else 1 - r a) * f B

@[simp]
theorem bernoulliMean_empty (r : α → ℝ) (f : Finset α → ℝ) : bernoulliMean ∅ r f = f ∅ := by
  simp [bernoulliMean]

/-- The element `a` is left out with probability `1 - r a` and taken with probability `r a`. -/
theorem bernoulliMean_insert {a : α} (ha : a ∉ C) (r : α → ℝ) (f : Finset α → ℝ) :
    bernoulliMean (insert a C) r f
      = (1 - r a) * bernoulliMean C r f + r a * bernoulliMean C r (fun B => f (insert a B)) := by
  unfold bernoulliMean
  rw [sum_powerset_insert ha, mul_sum, mul_sum]
  congr 1 <;> refine sum_congr rfl fun B hB => ?_
  · have h : a ∉ B := fun c => ha (mem_powerset.1 hB c)
    rw [prod_insert ha, ite_eq_right h, mul_assoc]
  · rw [prod_insert ha, ite_eq_left (mem_insert_self a B), mul_assoc]
    congr 2
    refine prod_congr rfl fun b hb => ?_
    have h : b ≠ a := fun c => ha (c ▸ hb)
    simp only [mem_insert, h, false_or]

theorem bernoulliMean_const (C : Finset α) (r : α → ℝ) (c : ℝ) :
    bernoulliMean C r (fun _ => c) = c := by
  induction C using Finset.induction_on with
  | empty => simp
  | insert a C ha ih =>
    rw [bernoulliMean_insert ha, ih]
    ring

theorem bernoulliMean_add (C : Finset α) (r : α → ℝ) (f g : Finset α → ℝ) :
    bernoulliMean C r (fun B => f B + g B) = bernoulliMean C r f + bernoulliMean C r g := by
  simp only [bernoulliMean, mul_add, sum_add_distrib]

theorem bernoulliMean_const_mul (C : Finset α) (r : α → ℝ) (c : ℝ) (f : Finset α → ℝ) :
    bernoulliMean C r (fun B => c * f B) = c * bernoulliMean C r f := by
  simp only [bernoulliMean, mul_sum]
  exact sum_congr rfl fun B _ => by ring

theorem bernoulliMean_le_of_le (h0 : ∀ a ∈ C, 0 ≤ r a) (h1 : ∀ a ∈ C, r a ≤ 1)
    (h : ∀ B ⊆ C, f B ≤ g B) : bernoulliMean C r f ≤ bernoulliMean C r g := by
  refine sum_le_sum fun B hB => mul_le_mul_of_nonneg_left (h B (mem_powerset.1 hB))
    (prod_nonneg fun a ha => ?_)
  split_ifs
  exacts [h0 a ha, sub_nonneg.2 (h1 a ha)]

/-- **The monotone coupling**: the mean of an increasing function grows with the probabilities. -/
theorem bernoulliMean_mono (hf : Monotone f) (h0 : ∀ a ∈ C, 0 ≤ r a) (h1 : ∀ a ∈ C, r' a ≤ 1)
    (h : ∀ a ∈ C, r a ≤ r' a) : bernoulliMean C r f ≤ bernoulliMean C r' f := by
  induction C using Finset.induction_on generalizing f with
  | empty => simp
  | insert a C ha ih =>
    have h0' : ∀ b ∈ C, 0 ≤ r b := fun b hb => h0 b (mem_insert_of_mem hb)
    have h1' : ∀ b ∈ C, r' b ≤ 1 := fun b hb => h1 b (mem_insert_of_mem hb)
    have h' : ∀ b ∈ C, r b ≤ r' b := fun b hb => h b (mem_insert_of_mem hb)
    have hmem := mem_insert_self a C
    have hfa : Monotone fun B => f (insert a B) := fun _ _ hst => hf (insert_subset_insert a hst)
    rw [bernoulliMean_insert ha, bernoulliMean_insert ha]
    set x := bernoulliMean C r f with hx
    set y := bernoulliMean C r fun B => f (insert a B) with hy
    set x' := bernoulliMean C r' f
    set y' := bernoulliMean C r' fun B => f (insert a B)
    have hxx : x ≤ x' := ih hf h0' h1' h'
    have hyy : y ≤ y' := ih hfa h0' h1' h'
    have hxy : x ≤ y := bernoulliMean_le_of_le h0' (fun b hb => (h' b hb).trans (h1' b hb))
      fun B _ => hf (subset_insert a B)
    have ha0 := (h0 a hmem).trans (h a hmem)
    have ha1 := h1 a hmem
    nlinarith [mul_nonneg (sub_nonneg.2 (h a hmem)) (sub_nonneg.2 hxy),
      mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hxx), mul_nonneg ha0 (sub_nonneg.2 hyy)]

/-- Elements that are never taken can be added to the set. -/
theorem bernoulliMean_subset (h : C ⊆ U) (hr : ∀ a ∈ U, a ∉ C → r a = 0) (f : Finset α → ℝ) :
    bernoulliMean U r f = bernoulliMean C r f := by
  have key : ∀ D : Finset α, Disjoint C D → (∀ a ∈ D, r a = 0) →
      ∀ f, bernoulliMean (C ∪ D) r f = bernoulliMean C r f := by
    intro D
    induction D using Finset.induction_on with
    | empty => simp
    | insert a D ha ih =>
      intro hd h0 f
      rw [disjoint_insert_right] at hd
      rw [union_insert, bernoulliMean_insert (by simp [hd.1, ha]), h0 a (mem_insert_self a D),
        ih hd.2 fun b hb => h0 b (mem_insert_of_mem hb)]
      ring
  have := key (U \ C) disjoint_sdiff (fun a ha => hr a (mem_sdiff.1 ha).1 (mem_sdiff.1 ha).2) f
  rwa [union_sdiff_of_subset h] at this

/-- The mean number of elements taken. -/
theorem bernoulliMean_card (C : Finset α) (r : α → ℝ) :
    bernoulliMean C r (fun B => (B.card : ℝ)) = ∑ a ∈ C, r a := by
  induction C using Finset.induction_on with
  | empty => simp
  | insert a C ha ih =>
    have h : bernoulliMean C r (fun B => ((insert a B).card : ℝ))
        = bernoulliMean C r (fun B => (B.card : ℝ)) + 1 := by
      conv_rhs => rw [← bernoulliMean_const C r 1, ← bernoulliMean_add]
      refine sum_congr rfl fun B hB => ?_
      have hB' : a ∉ B := fun c => ha (mem_powerset.1 hB c)
      simp only [card_insert_of_notMem hB', Nat.cast_add_one]
    rw [bernoulliMean_insert ha, h, ih, sum_insert ha]
    ring

end PhysicsMath.Mathematics
