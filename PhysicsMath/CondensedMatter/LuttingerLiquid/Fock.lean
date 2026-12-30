module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Order.SymmDiff
public import PhysicsMath.CondensedMatter.LuttingerLiquid.FilledSea

/-!
# The Fock space above a filled sea

A representation of the fermions of `FilledSea.lean` with a filled sea: the finite linear
combinations of configurations. A configuration is described by the finite set `S` of levels in
which it differs from the sea (occupied levels `l > 0` and empty levels `l ≤ 0`). Annihilation and
creation operators add or remove a level from `S`, with the sign `(-1)` to the number of occupied
states above the level.

## Physical assumptions
Those of `FilledSea.lean`; this file shows that they can be satisfied.

## Main results
- `isFilledSea_fock`: the operators `fockAnnihilation`, `fockCreation` and the sea `fockSea`
  satisfy `IsFilledSea`

## References
- D. C. Mattis, E. H. Lieb, *Exact Solution of a Many-Fermion System and Its Associated Boson
  Field*, J. Math. Phys. **6**, 304 (1965)
-/

@[expose] public section

open Filter Finset
open scoped symmDiff

namespace PhysicsMath.CondensedMatter.LuttingerLiquid

variable {S : Finset ℤ} {k l : ℤ} {a b : Bool}

/-- The configurations space: finite linear combinations of configurations. -/
abbrev FockSpace : Type := Finset ℤ →₀ ℂ

/-- Whether the level `l` is occupied in the configuration with the flipped levels `S`. -/
def isOccupied (S : Finset ℤ) (l : ℤ) : Bool := xor (decide (l ≤ 0)) (decide (l ∈ S))

/-- The sign `(-1)^(number of occupied states above l)`, up to the contribution of the levels
`(l, 0]`, which is counted as `-l` plus the number of flipped levels in it. -/
noncomputable def fermionSign (S : Finset ℤ) (l : ℤ) : ℂ :=
  (-1) ^ ((-l).toNat + (S.filter (l < ·)).card)

theorem fermionSign_mul_self (S : Finset ℤ) (l : ℤ) : fermionSign S l * fermionSign S l = 1 := by
  rw [fermionSign, ← mul_pow, neg_one_mul, neg_neg, one_pow]

theorem isOccupied_flip (S : Finset ℤ) (k l : ℤ) :
    isOccupied (S ∆ {k}) l = xor (isOccupied S l) (decide (l = k)) := by
  have h : decide (l ∈ S ∆ {k}) = xor (decide (l ∈ S)) (decide (l = k)) := by
    by_cases h1 : l ∈ S <;> by_cases h2 : l = k <;> simp [Finset.mem_symmDiff, h1, h2]
  rw [isOccupied, isOccupied, h, Bool.xor_assoc]

private theorem neg_one_pow_card_symmDiff (A : Finset ℤ) (k : ℤ) :
    (-1 : ℂ) ^ (A ∆ {k}).card = -(-1) ^ A.card := by
  by_cases hk : k ∈ A
  · have h : A ∆ {k} = A.erase k := by
      ext x
      rw [Finset.mem_symmDiff, mem_erase, mem_singleton]
      grind
    rw [h, ← card_erase_add_one hk, pow_succ, mul_neg_one, neg_neg]
  · have h : A ∆ {k} = insert k A := by
      ext x
      rw [Finset.mem_symmDiff, mem_insert, mem_singleton]
      grind
    rw [h, card_insert_of_notMem hk, pow_succ, mul_neg_one]

theorem fermionSign_flip (S : Finset ℤ) (k l : ℤ) :
    fermionSign (S ∆ {k}) l = (if l < k then -1 else 1) * fermionSign S l := by
  split_ifs with h
  · have e : (S ∆ {k}).filter (l < ·) = S.filter (l < ·) ∆ {k} := by
      ext x
      simp only [mem_filter, Finset.mem_symmDiff, mem_singleton]
      grind
    rw [fermionSign, fermionSign, e, pow_add, pow_add, neg_one_pow_card_symmDiff]
    ring
  · have e : (S ∆ {k}).filter (l < ·) = S.filter (l < ·) := by
      ext x
      simp only [mem_filter, Finset.mem_symmDiff, mem_singleton]
      grind
    rw [fermionSign, fermionSign, e, one_mul]

/-- The operator that changes the level `l` of the configurations in which it is occupied
(`a = true`) or empty (`a = false`). -/
noncomputable def fockOperator (a : Bool) (l : ℤ) : Module.End ℂ FockSpace :=
  Finsupp.linearCombination ℂ fun S =>
    if isOccupied S l = a then fermionSign S l • Finsupp.single (S ∆ {l}) 1 else 0

/-- The annihilation operators of the representation. -/
noncomputable def fockAnnihilation (l : ℤ) : Module.End ℂ FockSpace := fockOperator true l

/-- The creation operators of the representation. -/
noncomputable def fockCreation (l : ℤ) : Module.End ℂ FockSpace := fockOperator false l

/-- The filled sea: the configuration without flipped levels. -/
noncomputable def fockSea : FockSpace := Finsupp.single ∅ 1

theorem fockOperator_single (a : Bool) (l : ℤ) (S : Finset ℤ) :
    fockOperator a l (Finsupp.single S 1)
      = if isOccupied S l = a then fermionSign S l • Finsupp.single (S ∆ {l}) 1 else 0 := by
  rw [fockOperator, Finsupp.linearCombination_single, one_smul]

private theorem fockOperator_fockOperator (a b : Bool) (k l : ℤ) (S : Finset ℤ) :
    fockOperator a k (fockOperator b l (Finsupp.single S 1))
      = if isOccupied S l = b ∧ isOccupied (S ∆ {l}) k = a then
          (fermionSign S l * fermionSign (S ∆ {l}) k) • Finsupp.single ((S ∆ {l}) ∆ {k}) 1
        else 0 := by
  rw [fockOperator_single]
  by_cases h1 : isOccupied S l = b
  · rw [ite_eq_left h1, map_smul, fockOperator_single]
    by_cases h2 : isOccupied (S ∆ {l}) k = a
    · rw [ite_eq_left h2, ite_eq_left ⟨h1, h2⟩, smul_smul]
    · rw [ite_eq_right h2, ite_eq_right (fun h => h2 h.2), smul_zero]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1), map_zero]

/-- All anticommutators of the operators of the representation. -/
theorem fockOperator_anticomm (a b : Bool) (k l : ℤ) :
    fockOperator a k * fockOperator b l + fockOperator b l * fockOperator a k
      = if k = l ∧ a ≠ b then 1 else 0 := by
  refine Finsupp.lhom_ext' fun S => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.add_apply,
    mul_apply_eq_comp, fockOperator_fockOperator]
  rcases eq_or_ne k l with rfl | hkl
  · have hflip : (S ∆ {k}) ∆ {k} = S := symmDiff_symmDiff_cancel_right _ _
    have hsign : fermionSign (S ∆ {k}) k = fermionSign S k := by
      rw [fermionSign_flip, ite_eq_right (lt_irrefl k), one_mul]
    simp only [isOccupied_flip, decide_true, Bool.xor_true, hflip, hsign,
      fermionSign_mul_self, one_smul, true_and]
    cases a <;> cases b <;> cases h : isOccupied S k <;> simp
  · have hcomm : (S ∆ {l}) ∆ {k} = (S ∆ {k}) ∆ {l} := symmDiff_right_comm _ _ _
    have hsign : fermionSign S l * fermionSign (S ∆ {l}) k
        + fermionSign S k * fermionSign (S ∆ {k}) l = 0 := by
      rw [fermionSign_flip, fermionSign_flip]
      rcases lt_or_gt_of_ne hkl with h | h
      · rw [ite_eq_left h, ite_eq_right h.asymm]
        ring
      · rw [ite_eq_right h.asymm, ite_eq_left h]
        ring
    rw [ite_eq_right (show ¬(k = l ∧ a ≠ b) from fun h => hkl h.1), LinearMap.zero_apply]
    simp only [isOccupied_flip, decide_eq_false hkl, decide_eq_false hkl.symm, Bool.xor_false,
      hcomm, and_comm (a := isOccupied S k = a)]
    split_ifs
    · rw [← add_smul, hsign, zero_smul]
    · rw [add_zero]

private theorem eventually_fockOperator_eq_zero {F : Filter ℤ} {a : Bool}
    (h : ∀ S : Finset ℤ, ∀ᶠ l in F, isOccupied S l ≠ a) (v : FockSpace) :
    ∀ᶠ l in F, fockOperator a l v = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => exact Eventually.of_forall fun l => map_zero _
  | add v w hv hw =>
    filter_upwards [hv, hw] with l h1 h2
    rw [map_add, h1, h2, add_zero]
  | single S z =>
    filter_upwards [h S] with l hl
    rw [← Finsupp.smul_single_one, map_smul, fockOperator_single, ite_eq_right hl, smul_zero]

/-- **The filled sea exists.** -/
theorem isFilledSea_fock : IsFilledSea fockAnnihilation fockCreation fockSea where
  anticomm_c k l := by
    rw [fockAnnihilation, fockAnnihilation, fockOperator_anticomm,
      ite_eq_right (fun h => h.2 rfl)]
  anticomm_c' k l := by
    rw [fockCreation, fockCreation, fockOperator_anticomm, ite_eq_right (fun h => h.2 rfl)]
  anticomm k l := by
    rw [fockAnnihilation, fockCreation, fockOperator_anticomm]
    simp
  finite_above v := by
    refine eventually_fockOperator_eq_zero (fun S => ?_) v
    obtain ⟨m, hm⟩ := S.bddAbove
    filter_upwards [eventually_gt_atTop (max m 0)] with l hl
    have hS : l ∉ S := fun h => absurd (hm h) (by omega)
    have h0 : ¬ l ≤ 0 := by omega
    simp [isOccupied, hS, h0]
  finite_below v := by
    refine eventually_fockOperator_eq_zero (fun S => ?_) v
    obtain ⟨m, hm⟩ := S.bddBelow
    filter_upwards [eventually_lt_atBot (min m 0)] with l hl
    have hS : l ∉ S := fun h => absurd (hm h) (by omega)
    have h0 : l ≤ 0 := by omega
    simp [isOccupied, hS, h0]
  vacuum_c l hl := by
    have h0 : ¬ l ≤ 0 := by omega
    rw [fockAnnihilation, fockSea, fockOperator_single, ite_eq_right (by simp [isOccupied, h0])]
  vacuum_c' l hl := by
    rw [fockCreation, fockSea, fockOperator_single, ite_eq_right (by simp [isOccupied, hl])]
  cyclic W hΩ hc hc' := by
    have key : ∀ S : Finset ℤ, Finsupp.single S (1 : ℂ) ∈ W := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact hΩ
      | insert x T hx ih =>
        have hflip : T ∆ {x} = insert x T := by
          ext y
          rw [Finset.mem_symmDiff, mem_insert, mem_singleton]
          grind
        have hmem : fockOperator (isOccupied T x) x (Finsupp.single T 1) ∈ W := by
          cases isOccupied T x
          exacts [hc' x _ ih, hc x _ ih]
        rw [fockOperator_single, ite_eq_left rfl, hflip] at hmem
        have := W.smul_mem (fermionSign T x) hmem
        rwa [smul_smul, fermionSign_mul_self, one_smul] at this
    refine eq_top_iff.2 fun v _ => ?_
    induction v using Finsupp.induction_linear with
    | zero => exact W.zero_mem
    | add v w hv hw => exact W.add_mem (hv trivial) (hw trivial)
    | single S z =>
      rw [← Finsupp.smul_single_one]
      exact W.smul_mem z (key S)

end PhysicsMath.CondensedMatter.LuttingerLiquid
