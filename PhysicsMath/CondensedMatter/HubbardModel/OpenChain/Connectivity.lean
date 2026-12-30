module

public import PhysicsMath.CondensedMatter.HubbardModel.OpenChain.Hopping

/-!
# Hops connect the basis states of a sector

Every basis state of an open chain reaches by hops to neighbouring sites the state in which the
electrons of each spin sit at the first sites, so hops connect all basis states with the same
numbers of electrons of each spin.

## Physical assumptions
Those of `HubbardModel/Basic.lean`.

## Main results
- `reflTransGen_hopStep`

## References
- E. H. Lieb, D. C. Mattis, *Theory of Ferromagnetism and the Ordering of Electronic Energy
  Levels*, Phys. Rev. 125, 164 (1962)
-/

@[expose] public section

open Matrix Finset

namespace PhysicsMath.CondensedMatter.HubbardModel

variable {N lo : ℕ}

/-- Every electron of the chain has its left neighbour occupied by the same spin. -/
private def IsCompressed (lo : ℕ) (S : ModeSet N) : Prop :=
  ∀ (x y : Fin N) (σ : Fin 2), lo ≤ x.val → y.val = x.val + 1 → mode (y, σ) ∈ S →
    mode (x, σ) ∈ S

private theorem exists_compressed (S : ModeSet N) :
    ∃ C, Relation.ReflTransGen (HopStep lo) S C ∧ IsCompressed lo C := by
  induction h : ∑ j ∈ S, (finProdFinEquiv.symm j).1.val using Nat.strong_induction_on
    generalizing S with
  | _ k ih =>
    by_cases hc : IsCompressed lo S
    · exact ⟨S, .refl, hc⟩
    simp only [IsCompressed, not_forall] at hc
    obtain ⟨x, y, σ, hx, hxy, hy, hxS⟩ := hc
    have hb : IsChainBond lo x y := ⟨hx, by omega, Or.inl hxy⟩
    have hstep : HopStep lo (hopSet x y σ S) S := ⟨x, y, σ, hb, hy, hxS, rfl⟩
    have hx' : mode (x, σ) ∉ S.erase (mode (y, σ)) := fun h' => hxS (mem_of_mem_erase h')
    have hmode : ∀ z : Fin N, (finProdFinEquiv.symm (mode (z, σ))).1 = z := fun z => by
      rw [mode, Equiv.symm_apply_apply]
    have hlt : ∑ j ∈ hopSet x y σ S, (finProdFinEquiv.symm j).1.val < k := by
      rw [← h, hopSet, sum_insert hx', ← add_sum_erase S _ hy, hmode, hmode]
      omega
    obtain ⟨C, hC, hCc⟩ := ih _ hlt (hopSet x y σ S) rfl
    exact ⟨C, hC.head hstep.symm, hCc⟩

/-- A compressed state has the electrons of the chain at its first sites. -/
private theorem IsCompressed.mem_of_le {S : ModeSet N} (h : IsCompressed lo S) {σ : Fin 2}
    {x y : Fin N} (hx : lo ≤ x.val) (hxy : x.val ≤ y.val) (hy : y ∈ spinSet S σ) :
    x ∈ spinSet S σ := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hxy
  induction k generalizing y with
  | zero => rwa [show x = y from Fin.ext (by omega)]
  | succ k ih =>
    have hz : x.val + k < N := by omega
    refine ih (y := ⟨x.val + k, hz⟩) (Nat.le_add_right _ _) ?_ rfl
    exact mem_spinSet.2 (h _ y σ (by dsimp only; omega) (by dsimp only; omega) (mem_spinSet.1 hy))

private theorem IsCompressed.eq {S T : ModeSet N} (hS : IsCompressed lo S)
    (hT : IsCompressed lo T) (hcard : ∀ σ, (spinSet S σ).card = (spinSet T σ).card)
    (hlo : ∀ σ, ∀ z : Fin N, z.val < lo → (z ∈ spinSet S σ ↔ z ∈ spinSet T σ)) : S = T := by
  have h : ∀ σ, spinSet S σ = spinSet T σ := by
    intro σ
    refine eq_of_subset_of_card_le (fun a ha => ?_) (hcard σ).ge
    by_contra haT
    have hsub : ¬spinSet T σ ⊆ spinSet S σ := fun h => by
      exact haT (eq_of_subset_of_card_le h (hcard σ).le ▸ ha)
    obtain ⟨b, hbT, hbS⟩ := not_subset.1 hsub
    have hla : lo ≤ a.val := not_lt.1 fun h => haT ((hlo σ a h).1 ha)
    have hlb : lo ≤ b.val := not_lt.1 fun h => hbS ((hlo σ b h).2 hbT)
    rcases le_total a.val b.val with hab | hab
    · exact haT (hT.mem_of_le hla hab hbT)
    · exact hbS (hS.mem_of_le hlb hab ha)
  rw [← pairSet_spinSet S, ← pairSet_spinSet T, h, h]

/-- **Hops connect the basis states** with the same numbers of electrons of each spin and the same
occupations of the sites below `lo`. -/
theorem reflTransGen_hopStep {S T : ModeSet N}
    (hcard : ∀ σ, (spinSet S σ).card = (spinSet T σ).card)
    (hlo : ∀ σ, ∀ z : Fin N, z.val < lo → (z ∈ spinSet S σ ↔ z ∈ spinSet T σ)) :
    Relation.ReflTransGen (HopStep lo) S T := by
  have inv : ∀ {A B : ModeSet N}, Relation.ReflTransGen (HopStep lo) A B → ∀ σ,
      (spinSet A σ).card = (spinSet B σ).card
        ∧ ∀ z : Fin N, z.val < lo → (z ∈ spinSet A σ ↔ z ∈ spinSet B σ) := by
    intro A B h σ
    induction h with
    | refl => exact ⟨rfl, fun _ _ => Iff.rfl⟩
    | tail _ hbc ih =>
      exact ⟨ih.1.trans (hbc.spinSet σ).1, fun z hz => (ih.2 z hz).trans ((hbc.spinSet σ).2 z hz)⟩
  obtain ⟨C, hC, hCc⟩ := exists_compressed (lo := lo) S
  obtain ⟨D, hD, hDc⟩ := exists_compressed (lo := lo) T
  have hCD : C = D := by
    refine hCc.eq hDc (fun σ => ?_) fun σ z hz => ?_
    · rw [← (inv hC σ).1, ← (inv hD σ).1, hcard]
    · rw [← (inv hC σ).2 z hz, ← (inv hD σ).2 z hz, hlo σ z hz]
  have rev : Relation.ReflTransGen (HopStep lo) D T := by
    have h := Relation.reflTransGen_swap.2 hD
    exact Relation.ReflTransGen.mono (fun _ _ h => HopStep.symm h) _ _ h
  exact hC.trans (hCD ▸ rev)

end PhysicsMath.CondensedMatter.HubbardModel
