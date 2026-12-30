module

public import PhysicsMath.CondensedMatter.KondoEffect.Impurity

/-!
# The sectors of the impurity problem are connected

Hops connect the states of a sector with the same direction of the impurity spin, and for `J ≠ 0`
the exchange turns the impurity spin.

## Physical assumptions
Those of `KondoEffect/Impurity.lean`.

## Main results
- `reflTransGen_kondoStep`

## References
- D. C. Mattis, *Symmetry of Ground State in a Dilute Magnetic Metal Alloy*, Phys. Rev. Lett. 19,
  1478 (1967)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.KondoEffect

open PhysicsMath.CondensedMatter.HubbardModel PhysicsMath.Mathematics

variable {N a b : ℕ} {t : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ} {v : ModeSet (N + 2) → ℝ}
  {J : ℝ} {η : Fin (N + 2) → ℝ}

/-! ### Sectors: connectivity -/

theorem card_filter_val_bounds {M lo hi : ℕ} (h : hi ≤ M) :
    (univ.filter fun x : Fin M => lo ≤ x.val ∧ x.val < hi).card = hi - lo := by
  have e : (univ.filter fun x : Fin M => lo ≤ x.val ∧ x.val < hi).map Fin.valEmbedding
      = Finset.Ico lo hi := by
    ext z
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hz
      exact ⟨⟨z, by omega⟩, hz, rfl⟩
  rw [← card_map Fin.valEmbedding, e, Nat.card_Ico]

/-- A nonzero matrix element of the Hamiltonian between two states of the sector. -/
def KondoStep (t : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) (v : ModeSet (N + 2) → ℝ) (J : ℝ)
    (a b : ℕ) (S T : ModeSet (N + 2)) : Prop :=
  SpinSector HasImpurity a b S ∧ SpinSector HasImpurity a b T ∧ S ≠ T
    ∧ kondoHamiltonian t v J S T ≠ 0

theorem KondoStep.symm (ht : t.IsSymm) {S T : ModeSet (N + 2)} (h : KondoStep t v J a b S T) :
    KondoStep t v J a b T S := by
  refine ⟨h.2.1, h.1, h.2.2.1.symm, fun h0 => h.2.2.2 ?_⟩
  rw [← (isHermitian_kondoHamiltonian ht v J).apply, h0, star_zero]

theorem spinSector_down {S : ModeSet (N + 2)} (h : SpinSector HasImpurity a b S) :
    (mode (0, 1) ∈ S ↔ mode (0, 0) ∉ S) := by
  have h' := h.2.2
  unfold HasImpurity siteOccupation at h'
  by_cases h0 : mode ((0 : Fin (N + 2)), 0) ∈ S <;>
    by_cases h1 : mode ((0 : Fin (N + 2)), 1) ∈ S <;> simp_all

/-- Two states of the sector with the same impurity spin are connected by hops. -/
theorem reflTransGen_kondoStep_of_spin (ht : IsOpenChain t 1) (hη : ∀ x, η x * η x = 1)
    (hpos : ∀ x y, IsChainBond 1 x y → 0 < t x y * (η x * η y)) {S T : ModeSet (N + 2)}
    (hS : SpinSector HasImpurity a b S) (hT : SpinSector HasImpurity a b T)
    (hd : mode (0, 0) ∈ S ↔ mode (0, 0) ∈ T) : Relation.ReflTransGen (KondoStep t v J a b) S T := by
  have hd' : mode (0, 1) ∈ S ↔ mode (0, 1) ∈ T := by
    rw [spinSector_down hS, spinSector_down hT, hd]
  have h := reflTransGen_hopStep (lo := 1) (S := S) (T := T)
    (fun σ => by
      fin_cases σ
      · exact hS.1.trans hT.1.symm
      · exact hS.2.1.trans hT.2.1.symm)
    (fun σ z hz => by
      have e : z = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      rw [e, mem_spinSet, mem_spinSet]
      fin_cases σ
      exacts [hd, hd'])
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head A B hAB _ ih =>
    have hocc : siteOccupation B 0 = siteOccupation A 0 := by
      simp only [siteOccupation, impurity_of_hop hAB]
    have hB : SpinSector HasImpurity a b B :=
      ⟨(hAB.spinSet 0).1.symm.trans hS.1, (hAB.spinSet 1).1.symm.trans hS.2.1,
        hocc.trans hS.2.2⟩
    have hne : A ≠ B := by
      obtain ⟨x, y, σ, -, -, hx, rfl⟩ := hAB
      exact fun e => hx (e ▸ mem_insert_self _ _)
    have h0 : mode (0, 0) ∈ B ↔ mode (0, 0) ∈ T := (impurity_of_hop hAB 0).symm.trans hd
    have h1 : mode (0, 1) ∈ B ↔ mode (0, 1) ∈ T := (impurity_of_hop hAB 1).symm.trans hd'
    refine (ih hB h0 h1).head ⟨hS, hB, hne, fun h => ?_⟩
    have hflip : flip 0 1 A B + flip 1 0 A B = 0 := by
      by_contra hc
      rcases flip_cases hc with ⟨hc, e⟩ | ⟨hc, e⟩
      · have h' : mode (0, 1) ∉ A := by
          rw [e]
          simp [flipSet]
        exact h' ((impurity_of_hop hAB 1).2 hc.2.2.1)
      · have h' : mode (0, 0) ∉ A := by
          rw [e]
          simp [flipSet]
        exact h' ((impurity_of_hop hAB 0).2 hc.1)
    rw [kondoHamiltonian_apply_of_ne hne, hflip, mul_zero, mul_zero, add_zero] at h
    have := chainSign_kinetic_neg ht hη hpos hAB
    rw [h, mul_zero, zero_mul] at this
    exact lt_irrefl _ this

/-- **The sector is connected** for `J ≠ 0`: the exchange turns the impurity spin. -/
theorem reflTransGen_kondoStep (ht : IsOpenChain t 1) (hJ : J ≠ 0) (hη : ∀ x, η x * η x = 1)
    (hpos : ∀ x y, IsChainBond 1 x y → 0 < t x y * (η x * η y)) {S T : ModeSet (N + 2)}
    (hS : SpinSector HasImpurity a b S) (hT : SpinSector HasImpurity a b T) :
    Relation.ReflTransGen (KondoStep t v J a b) S T := by
  -- first for an impurity that points up in `S` and down in `T`
  have key : ∀ S T : ModeSet (N + 2), SpinSector HasImpurity a b S →
      SpinSector HasImpurity a b T → mode (0, 0) ∈ S → mode (0, 0) ∉ T →
      Relation.ReflTransGen (KondoStep t v J a b) S T := by
    intro S T hS hT hS0 hT0
    have hT1 : mode (0, 1) ∈ T := (spinSector_down hT).2 hT0
    have hS1 : mode (0, 1) ∉ S := fun h => (spinSector_down hS).1 h hS0
    have ha : 1 ≤ a ∧ a ≤ N + 1 := by
      refine ⟨hS.1 ▸ card_pos.2 ⟨0, mem_spinSet.2 hS0⟩, hT.1 ▸ ?_⟩
      have h := card_le_card (show spinSet T 0 ⊆ univ.erase 0 from fun x hx =>
        mem_erase.2 ⟨fun e => hT0 (mem_spinSet.1 (e ▸ hx)), mem_univ _⟩)
      rwa [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h
    have hb : 1 ≤ b ∧ b ≤ N + 1 := by
      refine ⟨hT.2.1 ▸ card_pos.2 ⟨0, mem_spinSet.2 hT1⟩, hS.2.1 ▸ ?_⟩
      have h := card_le_card (show spinSet S 1 ⊆ univ.erase 0 from fun x hx =>
        mem_erase.2 ⟨fun e => hS1 (mem_spinSet.1 (e ▸ hx)), mem_univ _⟩)
      rwa [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h
    -- a state with the impurity up and the first site down
    set A : Finset (Fin (N + 2)) := univ.filter fun x => 2 ≤ x.val ∧ x.val < a + 1 with hA
    set B : Finset (Fin (N + 2)) := univ.filter fun x => 1 ≤ x.val ∧ x.val < b + 1 with hB
    set U : ModeSet (N + 2) := pairSet (insert 0 A) B with hU
    have h0A : (0 : Fin (N + 2)) ∉ A := by simp [hA]
    have h1A : (1 : Fin (N + 2)) ∉ A := by simp [hA]
    have h0B : (0 : Fin (N + 2)) ∉ B := by simp [hB]
    have h1B : (1 : Fin (N + 2)) ∈ B := by
      rw [hB, mem_filter]
      refine ⟨mem_univ _, by rw [Fin.val_one], by rw [Fin.val_one]; omega⟩
    have hU0 : spinSet U 0 = insert 0 A := spinSet_pairSet_zero _ _
    have hU1 : spinSet U 1 = B := spinSet_pairSet_one _ _
    have hflip : CanFlip 1 0 U := by
      simp only [CanFlip, ← mem_spinSet, hU0, hU1]
      refine ⟨mem_insert_self _ _, h0B, h1B, ?_⟩
      rw [mem_insert, not_or]
      exact ⟨zero_ne_one_site.symm, h1A⟩
    have hUsec : SpinSector HasImpurity a b U := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hU0, card_insert_of_notMem h0A, hA, card_filter_val_bounds (by omega)]
        omega
      · rw [hU1, hB, card_filter_val_bounds (by omega), Nat.add_sub_cancel]
      · simp only [HasImpurity, siteOccupation, ← mem_spinSet, hU0, hU1]
        simp [h0B]
    have hcons := hflip.conserves zero_ne_one_site.symm
    have hVsec : SpinSector HasImpurity a b (flipSet 1 0 U) :=
      ⟨hcons.1.trans hUsec.1, hcons.2.1.trans hUsec.2.1, by rw [hcons.2.2]; exact hUsec.2.2⟩
    have hV0 : mode (0, 0) ∉ flipSet 1 0 U := by
      simp [flipSet]
    have hU00 : mode (0, 0) ∈ U := hflip.1
    have hne : flipSet 1 0 U ≠ U := fun e => hV0 (by rw [e]; exact hU00)
    have hedge : KondoStep t v J a b (flipSet 1 0 U) U := by
      refine ⟨hVsec, hUsec, hne, fun h => ?_⟩
      have hkin : kinetic t (flipSet 1 0 U) U = 0 := by
        by_contra hk
        exact hV0 ((impurity_of_hop (hopStep_of_kinetic_ne_zero ht hne hk) 0).2 hU00)
      have h01 : flip 0 1 (flipSet 1 0 U) U = 0 := by
        rw [flip_apply zero_ne_one_site, ite_eq_right fun h' => h'.1.2.2.2 hU00]
      rw [kondoHamiltonian_apply_of_ne hne, hkin, h01, flip_apply zero_ne_one_site.symm,
        ite_eq_left ⟨hflip, rfl⟩, zero_add, zero_add, mul_one, mul_eq_zero] at h
      exact h.elim (fun h => hJ (Complex.ofReal_eq_zero.1 h)) (inv_ne_zero two_ne_zero)
    have h1 := reflTransGen_kondoStep_of_spin (v := v) (J := J) ht hη hpos hS hUsec
      (iff_of_true hS0 hU00)
    have h2 := reflTransGen_kondoStep_of_spin (v := v) (J := J) ht hη hpos hVsec hT
      (iff_of_false hV0 hT0)
    exact (h1.tail (hedge.symm ht.symm)).trans h2
  by_cases hd : mode (0, 0) ∈ S ↔ mode (0, 0) ∈ T
  · exact reflTransGen_kondoStep_of_spin ht hη hpos hS hT hd
  by_cases hS0 : mode (0, 0) ∈ S
  · exact key S T hS hT hS0 fun h => hd (iff_of_true hS0 h)
  have hT0 : mode (0, 0) ∈ T := not_not.1 fun h => hd (iff_of_false hS0 h)
  have h := Relation.reflTransGen_swap.2 (key T S hT hS hT0 hS0)
  exact Relation.ReflTransGen.mono (fun _ _ h => KondoStep.symm ht.symm h) _ _ h

end PhysicsMath.CondensedMatter.KondoEffect
