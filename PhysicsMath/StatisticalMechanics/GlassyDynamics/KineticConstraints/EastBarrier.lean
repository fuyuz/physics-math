module

public import PhysicsMath.Mathematics.ReversiblePebbling
public import PhysicsMath.StatisticalMechanics.GlassyDynamics.KineticConstraints.East

/-!
# The energy barrier of the East model grows with the distance

Starting from the filled chain, with at most `n` sites empty at any time, no site beyond the
`(2^n - 1)`-th can ever be emptied, and that one can (Sollich and Evans; Chung, Diaconis and
Graham). Each empty site costs the energy `1`, so to move at the distance `d` the system has to
climb an energy barrier that grows like `log₂ d`. The combinatorics is in
`Mathematics/ReversiblePebbling.lean`.

## Physical assumptions (inputs that describe the system)
The constraint of the East model (`East.lean`).

## Main results
- `add_two_le_two_pow_of_reach`: with `n` empty sites one stays below the site number `2^n`
- `exists_reach_two_pow_sub_one`: the site number `2^n - 1` is reached

## References
- P. Sollich, M. R. Evans, *Glassy Time-Scale Divergence and Anomalous Coarsening in a Kinetically
  Constrained Spin Chain*, Phys. Rev. Lett. **83**, 3238 (1999)
- F. Chung, P. Diaconis, R. Graham, *Combinatorics for the East Model*, Adv. Appl. Math.
  **27**, 192 (2001)
-/

@[expose] public section

open Finset Relation
open scoped symmDiff

namespace PhysicsMath.StatisticalMechanics.GlassyDynamics

open Mathematics

variable {L M n : ℕ} {S S' : Finset (Fin L)}

/-- A jump of the East chain with at most `n` empty sites before and after. -/
def BoundedEastStep (n : ℕ) (S S' : Finset (Fin L)) : Prop := EastStep S S' ∧ #S ≤ n ∧ #S' ≤ n

/-- The site numbers of the empty sites among the first `M` sites. -/
def blockSites (M : ℕ) (S : Finset (Fin L)) : Finset ℕ := {s ∈ S.image (·.val + 1) | s ≤ M}

theorem mem_blockSites {s : ℕ} : s ∈ blockSites M S ↔ (∃ x ∈ S, x.val + 1 = s) ∧ s ≤ M := by
  rw [blockSites, mem_filter, mem_image]

theorem card_blockSites (M : ℕ) (S : Finset (Fin L)) :
    #(blockSites M S) = #{x ∈ S | x.val + 1 ≤ M} := by
  rw [blockSites, filter_image,
    card_image_of_injective _ fun a b h => Fin.ext (Nat.add_right_cancel h)]

/-- The first `M` sites move by their own rules: a jump of the chain changes nothing there, or it
is a move of the pebble game. -/
theorem blockSites_flipSite {x : Fin L} (hx : IsFree S x) :
    (M < x.val + 1 ∧ blockSites M (flipSite S x) = blockSites M S)
      ∨ (x.val + 1 ≤ M ∧ PebbleStep (blockSites M S) (blockSites M (flipSite S x))
          ∧ blockSites M (flipSite S x) = blockSites M S ∆ {x.val + 1}) := by
  have hmem : ∀ s, s ∈ blockSites M (flipSite S x)
      ↔ ¬(s ∈ blockSites M S ↔ s = x.val + 1 ∧ s ≤ M) := by
    intro s
    simp only [mem_blockSites, mem_flipSite]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hs⟩ h
      by_cases hyx : y = x
      · subst hyx
        exact hy (iff_of_true (h.2 ⟨rfl, hs⟩ |>.1 |> fun ⟨z, hz, e⟩ => by
          rwa [show z = y from Fin.ext (by omega)] at hz) rfl)
      · have hyS : y ∈ S := by
          by_contra hyS
          exact hy (iff_of_false hyS hyx)
        exact hyx (Fin.ext (by have := (h.1 ⟨⟨y, hyS, rfl⟩, hs⟩).1; omega))
    · intro h
      by_cases hs : s = x.val + 1 ∧ s ≤ M
      · refine ⟨⟨x, fun e => h (iff_of_true ⟨⟨x, e.2 rfl, hs.1.symm⟩, hs.2⟩ hs), hs.1.symm⟩,
          hs.2⟩
      · have : (∃ y ∈ S, y.val + 1 = s) ∧ s ≤ M := by
          by_contra hc
          exact h (iff_of_false hc hs)
        obtain ⟨⟨y, hy, rfl⟩, hsM⟩ := this
        exact ⟨⟨y, fun e => hs ⟨by rw [e.1 hy], hsM⟩, rfl⟩, hsM⟩
  rcases lt_or_ge M (x.val + 1) with h | h
  · refine .inl ⟨h, ?_⟩
    ext s
    have : ¬(s = x.val + 1 ∧ s ≤ M) := by omega
    rw [hmem, iff_false_right this, not_not]
  · have heq : blockSites M (flipSite S x) = blockSites M S ∆ {x.val + 1} := by
      ext s
      have : s = x.val + 1 ∧ s ≤ M ↔ s = x.val + 1 := by omega
      rw [hmem, this, mem_symmDiff, mem_singleton]
      tauto
    refine .inr ⟨h, ⟨x.val + 1, by omega, ?_, heq⟩, heq⟩
    rcases hx with h0 | ⟨y, hy, hyx⟩
    · exact .inl (by omega)
    · exact .inr (mem_blockSites.2 ⟨⟨y, hy, by omega⟩, by omega⟩)

private theorem pebbleReach_of_reach (h : ReflTransGen (BoundedEastStep (L := L) n) ∅ S) :
    PebbleReach n ∅ (blockSites L S) := by
  have hcard : ∀ T : Finset (Fin L), #(blockSites L T) ≤ #T := fun T => by
    rw [card_blockSites]
    exact card_filter_le _ _
  induction h with
  | refl => exact .refl
  | @tail S T _ hstep ih =>
    obtain ⟨⟨x, hx, rfl⟩, h1, h2⟩ := hstep
    rcases blockSites_flipSite (M := L) hx with ⟨h, _⟩ | ⟨_, h, _⟩
    · omega
    · exact ih.tail ⟨h, (hcard _).trans h1, (hcard _).trans h2⟩

/-- **The energy barrier**: with at most `n` empty sites at any time, starting from the filled
chain, only sites with a number below `2^n` are ever emptied. -/
theorem add_two_le_two_pow_of_reach (h : ReflTransGen (BoundedEastStep (L := L) n) ∅ S)
    {x : Fin L} (hx : x ∈ S) : x.val + 2 ≤ 2 ^ n :=
  PebbleReach.add_one_le_two_pow (pebbleReach_of_reach h)
    (mem_blockSites.2 ⟨⟨x, hx, rfl⟩, x.isLt⟩)

/-- **The barrier is attained**: with `n` empty sites the site number `2^n - 1` can be emptied. -/
theorem exists_reach_two_pow_sub_one (hn : 1 ≤ n) (hL : 2 ^ n - 1 ≤ L) :
    ∃ S : Finset (Fin L), ReflTransGen (BoundedEastStep n) ∅ S
      ∧ ∃ x ∈ S, x.val + 1 = 2 ^ n - 1 := by
  let pre : Finset ℕ → Finset (Fin L) := fun A => {x | x.val + 1 ∈ A}
  have hcard : ∀ A, #(pre A) ≤ #A := fun A => by
    refine card_le_card_of_injOn (·.val + 1) (fun x hx => ?_)
      fun a _ b _ h => Fin.ext (Nat.add_right_cancel h)
    exact (mem_filter.1 hx).2
  have lift : ∀ A, PebbleReach n ∅ A → ReflTransGen (BoundedEastStep n) ∅ (pre A) := by
    intro A h
    induction h with
    | refl => simpa [pre] using ReflTransGen.refl
    | @tail A B hA hstep ih =>
      have hrange : ∀ s ∈ B, s ≤ L := fun s hs => by
        have := PebbleReach.add_one_le_two_pow (ReflTransGen.tail hA hstep) hs
        omega
      have hrange' : ∀ s ∈ A, s ≤ L := fun s hs => by
        have := PebbleReach.add_one_le_two_pow hA hs
        omega
      obtain ⟨⟨s, hs, hfree, rfl⟩, h1, h2⟩ := hstep
      have hsL : s ≤ L := by
        by_cases h : s ∈ A
        · exact hrange' s h
        · exact hrange s (mem_symmDiff.2 (.inr ⟨mem_singleton_self s, h⟩))
      set x : Fin L := ⟨s - 1, by omega⟩ with hx
      have hxs : x.val + 1 = s := by simp only [hx]; omega
      refine ih.tail ⟨⟨x, ?_, ?_⟩, (hcard _).trans h1, (hcard _).trans h2⟩
      · rcases hfree with h | h
        · exact .inl (by omega)
        · have hs1 := hrange' _ h
          rcases Nat.eq_zero_or_pos (s - 1) with h0 | h0
          · exact .inl (by omega)
          · refine .inr ⟨⟨s - 2, by omega⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, by simp [hx]; omega⟩
            rwa [show s - 2 + 1 = s - 1 by omega]
      · ext y
        have : y.val + 1 = s ↔ y = x := by
          rw [Fin.ext_iff]
          omega
        simp only [pre, mem_filter, mem_univ, true_and, mem_flipSite, mem_symmDiff,
          mem_singleton, this]
        tauto
  obtain ⟨A, hA, hmem⟩ := exists_pebbleReach_two_pow_sub_one hn
  have h2 : 2 ≤ 2 ^ n := le_self_pow₀ one_le_two (by omega)
  refine ⟨pre A, lift A hA, ⟨2 ^ n - 2, by omega⟩, mem_filter.2 ⟨mem_univ _, ?_⟩,
    by simp; omega⟩
  rwa [show 2 ^ n - 2 + 1 = 2 ^ n - 1 by omega]

end PhysicsMath.StatisticalMechanics.GlassyDynamics
