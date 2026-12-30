module

public import PhysicsMath.CondensedMatter.KondoEffect.Connectivity

/-!
# The comparison state: the impurity bound to the first electron of the chain

The two basis states in which the impurity and the first site of the chain hold one electron of
opposite spin each, and the sites `2, …, m` are doubly occupied, combine to a singlet and to a
triplet. They have the total spin that the ground state of the impurity problem turns out to have,
and overlap with it.

## Physical assumptions
Those of `KondoEffect/Impurity.lean`.

## Main definitions
- `unpairedSet N m`, `unpairedSetSwap N m`

## Main results
- `electronSpinSq_mulVec_unpaired`: the difference is a singlet, the sum a triplet

## References
- D. C. Mattis, *Symmetry of Ground State in a Dilute Magnetic Metal Alloy*, Phys. Rev. Lett. 19,
  1478 (1967)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.KondoEffect

open PhysicsMath.CondensedMatter.HubbardModel PhysicsMath.Mathematics

variable {N m : ℕ}

/-! ### The comparison state -/

/-- The sites `2, …, m`. -/
def pairedSites (N m : ℕ) : Finset (Fin (N + 2)) :=
  univ.filter fun x => 2 ≤ x.val ∧ x.val < m + 1

/-- Impurity up, first site down, the sites `2, …, m` doubly occupied. -/
def unpairedSet (N m : ℕ) : ModeSet (N + 2) :=
  pairSet (insert 0 (pairedSites N m)) (insert 1 (pairedSites N m))

/-- Impurity down, first site up, the sites `2, …, m` doubly occupied. -/
def unpairedSetSwap (N m : ℕ) : ModeSet (N + 2) :=
  pairSet (insert 1 (pairedSites N m)) (insert 0 (pairedSites N m))

private theorem zero_notMem_pairedSites : (0 : Fin (N + 2)) ∉ pairedSites N m := by
  simp [pairedSites]

private theorem one_notMem_pairedSites : (1 : Fin (N + 2)) ∉ pairedSites N m := by
  simp [pairedSites]

theorem canFlip_unpaired : CanFlip 0 1 (unpairedSetSwap N m) := by
  simp [CanFlip, unpairedSetSwap, mode_mem_pairSet, zero_notMem_pairedSites,
    one_notMem_pairedSites]

theorem flipSet_unpaired : flipSet 0 1 (unpairedSetSwap N m) = unpairedSet N m := by
  have h01 : (0 : Fin (N + 2)) ≠ 1 := zero_ne_one_site
  obtain ⟨e0, e1⟩ := spinSet_flipSet 0 1 (unpairedSetSwap N m)
  rw [← pairSet_spinSet (flipSet 0 1 (unpairedSetSwap N m)), e0, e1, unpairedSet]
  congr 1
  · rw [unpairedSetSwap, spinSet_pairSet_zero, erase_insert one_notMem_pairedSites]
  · rw [unpairedSetSwap, spinSet_pairSet_one, erase_insert_of_ne h01.symm,
      erase_insert zero_notMem_pairedSites]

theorem spinSector_unpaired (hm : 1 ≤ m) (hm' : m ≤ N + 1) :
    SpinSector HasImpurity m m (unpairedSet N m)
      ∧ SpinSector HasImpurity m m (unpairedSetSwap N m) := by
  have hc : (pairedSites N m).card = m - 1 := by
    rw [pairedSites, card_filter_val_bounds (by omega)]
    omega
  have h0 : (insert 0 (pairedSites N m)).card = m := by
    rw [card_insert_of_notMem zero_notMem_pairedSites, hc]
    omega
  have h1 : (insert 1 (pairedSites N m)).card = m := by
    rw [card_insert_of_notMem one_notMem_pairedSites, hc]
    omega
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [unpairedSet, spinSet_pairSet_zero, h0]
  · rw [unpairedSet, spinSet_pairSet_one, h1]
  · simp [HasImpurity, siteOccupation, unpairedSet, mode_mem_pairSet, zero_notMem_pairedSites]
  · rw [unpairedSetSwap, spinSet_pairSet_zero, h1]
  · rw [unpairedSetSwap, spinSet_pairSet_one, h0]
  · simp [HasImpurity, siteOccupation, unpairedSetSwap, mode_mem_pairSet, zero_notMem_pairedSites]

/-- Turning the spin of the site `y` from `ρ` to `τ`. -/
private theorem spinSet_turn {y : Fin (N + 2)} {σ τ ρ : Fin 2} (h : τ ≠ ρ)
    (A : ModeSet (N + 2)) :
    spinSet (insert (mode (y, τ)) (A.erase (mode (y, ρ)))) σ
      = if σ = τ then insert y (spinSet A σ)
        else if σ = ρ then (spinSet A σ).erase y else spinSet A σ := by
  ext x
  split_ifs with h1 h2
  · subst h1
    simp [h]
  · subst h2
    simp [h1]
  · simp [h1, h2]

/-- Both sites `0` and `1` hold an up electron: the state that raising the spin of `e₁` or `e₂`
gives. -/
private def raisedSet (N m : ℕ) : ModeSet (N + 2) :=
  pairSet (insert 0 (insert 1 (pairedSites N m))) (pairedSites N m)

private theorem spinSet_raisedSet (N m : ℕ) :
    spinSet (raisedSet N m) 0 = insert 0 (insert 1 (pairedSites N m))
      ∧ spinSet (raisedSet N m) 1 = pairedSites N m :=
  ⟨spinSet_pairSet_zero _ _, spinSet_pairSet_one _ _⟩

/-- Two basis states with the same sites for each spin are equal. -/
private theorem modeSet_ext {A B : ModeSet (N + 2)} (h0 : spinSet A 0 = spinSet B 0)
    (h1 : spinSet A 1 = spinSet B 1) : A = B := by
  rw [← pairSet_spinSet A, ← pairSet_spinSet B, h0, h1]

private theorem spinFlip_mulVec {σ τ : Fin 2} (h : σ ≠ τ) (x : Fin (N + 2))
    (A : ModeSet (N + 2)) :
    ((electron (x, σ))ᴴ * electron (x, τ)) *ᵥ occupationKet A
      = if mode (x, τ) ∈ A ∧ mode (x, σ) ∉ A then
          occupationKet (insert (mode (x, σ)) (A.erase (mode (x, τ)))) else 0 := by
  rw [← siteBilinear_single, siteFlip_mulVec_occupationKet x h]

private theorem spinRaise_mulVec_unpaired :
    spinRaise *ᵥ occupationKet (unpairedSet N m) = occupationKet (raisedSet N m)
      ∧ spinRaise *ᵥ occupationKet (unpairedSetSwap N m) = occupationKet (raisedSet N m) := by
  set D := pairedSites N m with hD
  set U := raisedSet N m with hU
  have h0D : (0 : Fin (N + 2)) ∉ D := zero_notMem_pairedSites
  have h1D : (1 : Fin (N + 2)) ∉ D := one_notMem_pairedSites
  have h01 : (0 : Fin (N + 2)) ≠ 1 := zero_ne_one_site
  have S10 : spinSet (unpairedSet N m) 0 = insert 0 D := spinSet_pairSet_zero _ _
  have S11 : spinSet (unpairedSet N m) 1 = insert 1 D := spinSet_pairSet_one _ _
  have S20 : spinSet (unpairedSetSwap N m) 0 = insert 1 D := spinSet_pairSet_zero _ _
  have S21 : spinSet (unpairedSetSwap N m) 1 = insert 0 D := spinSet_pairSet_one _ _
  obtain ⟨U0, U1⟩ : spinSet U 0 = insert 0 (insert 1 D) ∧ spinSet U 1 = D :=
    spinSet_raisedSet N m
  have one_of : ∀ (x y z : Fin (N + 2)), y ∉ D → y ≠ z →
      (x ∈ insert y D ∧ x ∉ insert z D ↔ x = y) := by
    intro x y z hy hyz
    simp only [mem_insert, not_or]
    constructor
    · rintro ⟨h | h, -, h'⟩
      exacts [h, absurd h h']
    · rintro rfl
      exact ⟨Or.inl rfl, hyz, hy⟩
  have raise : ∀ (A : ModeSet (N + 2)) (y : Fin (N + 2)),
      (∀ x, mode (x, 1) ∈ A ∧ mode (x, 0) ∉ A ↔ x = y) →
      insert (mode (y, 0)) (A.erase (mode (y, 1))) = U →
      spinRaise *ᵥ occupationKet A = occupationKet U := by
    intro A y hy hAU
    rw [spinRaise, spinBilinear_single, sum_mulVec, sum_eq_single y]
    · rw [spinFlip_mulVec zero_ne_one y A, ite_eq_left ((hy y).2 rfl), hAU]
    · intro x _ hx
      rw [spinFlip_mulVec zero_ne_one x A, ite_eq_right (mt (hy x).1 hx)]
    · simp
  have e1 : spinRaise *ᵥ occupationKet (unpairedSet N m) = occupationKet U := by
    refine raise _ 1 (fun x => ?_) (modeSet_ext ?_ ?_)
    · rw [← mem_spinSet, ← mem_spinSet, S11, S10]
      exact one_of x 1 0 h1D h01.symm
    · rw [spinSet_turn zero_ne_one, ite_eq_left rfl, S10, U0, insert_comm]
    · rw [spinSet_turn zero_ne_one, ite_eq_right one_ne_zero, ite_eq_left rfl, S11, U1,
        erase_insert h1D]
  have e2 : spinRaise *ᵥ occupationKet (unpairedSetSwap N m) = occupationKet U := by
    refine raise _ 0 (fun x => ?_) (modeSet_ext ?_ ?_)
    · rw [← mem_spinSet, ← mem_spinSet, S21, S20]
      exact one_of x 0 1 h0D h01
    · rw [spinSet_turn zero_ne_one, ite_eq_left rfl, S20, U0]
    · rw [spinSet_turn zero_ne_one, ite_eq_right one_ne_zero, ite_eq_left rfl, S21, U1,
        erase_insert h0D]
  exact ⟨e1, e2⟩

private theorem spinLower_mulVec_raised :
    spinLower *ᵥ occupationKet (raisedSet N m)
      = occupationKet (unpairedSet N m) + occupationKet (unpairedSetSwap N m) := by
  set D := pairedSites N m with hD
  set U := raisedSet N m with hU
  have h0D : (0 : Fin (N + 2)) ∉ D := zero_notMem_pairedSites
  have h1D : (1 : Fin (N + 2)) ∉ D := one_notMem_pairedSites
  have h01 : (0 : Fin (N + 2)) ≠ 1 := zero_ne_one_site
  have S10 : spinSet (unpairedSet N m) 0 = insert 0 D := spinSet_pairSet_zero _ _
  have S11 : spinSet (unpairedSet N m) 1 = insert 1 D := spinSet_pairSet_one _ _
  have S20 : spinSet (unpairedSetSwap N m) 0 = insert 1 D := spinSet_pairSet_zero _ _
  have S21 : spinSet (unpairedSetSwap N m) 1 = insert 0 D := spinSet_pairSet_one _ _
  obtain ⟨U0, U1⟩ : spinSet U 0 = insert 0 (insert 1 D) ∧ spinSet U 1 = D :=
    spinSet_raisedSet N m
  have l1 : insert (mode (1, 1)) (U.erase (mode (1, 0))) = unpairedSet N m := by
    refine modeSet_ext ?_ ?_
    · rw [spinSet_turn one_ne_zero, ite_eq_right zero_ne_one, ite_eq_left rfl, U0, S10,
        insert_comm, erase_insert]
      rw [mem_insert, not_or]
      exact ⟨h01.symm, h1D⟩
    · rw [spinSet_turn one_ne_zero, ite_eq_left rfl, U1, S11]
  have l0 : insert (mode (0, 1)) (U.erase (mode (0, 0))) = unpairedSetSwap N m := by
    refine modeSet_ext ?_ ?_
    · rw [spinSet_turn one_ne_zero, ite_eq_right zero_ne_one, ite_eq_left rfl, U0, S20,
        erase_insert]
      rw [mem_insert, not_or]
      exact ⟨h01, h0D⟩
    · rw [spinSet_turn one_ne_zero, ite_eq_left rfl, U1, S21]
  have hcond : ∀ x, mode (x, 0) ∈ U ∧ mode (x, 1) ∉ U ↔ x = 0 ∨ x = 1 := fun x => by
    rw [← mem_spinSet, ← mem_spinSet, U0, U1, mem_insert, mem_insert]
    constructor
    · rintro ⟨h | h | h, h'⟩
      exacts [Or.inl h, Or.inr h, absurd h h']
    · rintro (rfl | rfl)
      exacts [⟨Or.inl rfl, h0D⟩, ⟨Or.inr (Or.inl rfl), h1D⟩]
  rw [spinLower, spinBilinear_single, sum_mulVec,
    ← sum_subset (subset_univ {1, 0}), sum_pair h01.symm,
    spinFlip_mulVec one_ne_zero 1 U, spinFlip_mulVec one_ne_zero 0 U,
    ite_eq_left ((hcond 1).2 (Or.inr rfl)), ite_eq_left ((hcond 0).2 (Or.inl rfl)), l1, l0]
  intro x _ hx
  rw [mem_insert, mem_singleton] at hx
  rw [spinFlip_mulVec one_ne_zero x U, ite_eq_right fun h => hx ((hcond x).1 h).symm]

/-- The state `e₁ - c e₂` is a singlet for `c = 1` and a triplet for `c = -1`. -/
theorem electronSpinSq_mulVec_unpaired (hm : 1 ≤ m) (hm' : m ≤ N + 1) {c j : ℂ}
    (h : c = 1 ∧ j = 0 ∨ c = -1 ∧ j = 1) :
    electronSpinSq (N + 2) *ᵥ
        (occupationKet (unpairedSet N m) - c • occupationKet (unpairedSetSwap N m))
      = (j * (j + 1)) •
        (occupationKet (unpairedSet N m) - c • occupationKet (unpairedSetSwap N m)) := by
  have hz : electronSpin 2 *ᵥ
      (occupationKet (unpairedSet N m) - c • occupationKet (unpairedSetSwap N m))
      = (0 : ℂ) • (occupationKet (unpairedSet N m) - c • occupationKet (unpairedSetSwap N m)) := by
    have hz0 : ∀ S : ModeSet (N + 2), (spinSet S 0).card = (spinSet S 1).card →
        electronSpin 2 *ᵥ occupationKet S = 0 := by
      intro S hS
      funext T
      rw [electronSpin_two_mulVec_apply, Pi.zero_apply]
      rcases eq_or_ne T S with rfl | hT
      · rw [hS, sub_self, mul_zero, zero_mul]
      · rw [occupationKet, Pi.single_eq_of_ne hT, mul_zero]
    have hsec := spinSector_unpaired hm hm'
    rw [mulVec_sub, mulVec_smul, hz0 _ (hsec.1.1.trans hsec.1.2.1.symm),
      hz0 _ (hsec.2.1.trans hsec.2.2.1.symm), smul_zero, sub_zero, zero_smul]
  have hr : spinRaise *ᵥ
      (occupationKet (unpairedSet N m) - c • occupationKet (unpairedSetSwap N m))
      = (1 - c) • occupationKet (raisedSet N m) := by
    rw [mulVec_sub, mulVec_smul, spinRaise_mulVec_unpaired.1, spinRaise_mulVec_unpaired.2,
      sub_smul, one_smul]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [sub_self, zero_smul] at hr
    exact electronSpinSq_mulVec_of_raise hr hz
  have esq : electronSpinSq (N + 2)
      = spinLower * spinRaise + electronSpin 2 * electronSpin 2 + electronSpin 2 :=
    electronSpinSq_eq_lower_mul_raise
  rw [esq, add_mulVec, add_mulVec, ← mulVec_mulVec, hr, mulVec_smul, spinLower_mulVec_raised,
    ← mulVec_mulVec, hz,
    zero_smul, mulVec_zero, add_zero, add_zero, neg_one_smul, sub_neg_eq_add]
  module

end PhysicsMath.CondensedMatter.KondoEffect
