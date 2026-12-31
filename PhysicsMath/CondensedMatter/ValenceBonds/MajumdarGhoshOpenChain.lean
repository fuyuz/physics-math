module

public import Mathlib.Order.PiLex
public import PhysicsMath.CondensedMatter.ValenceBonds.MajumdarGhosh

/-!
# The open Majumdar–Ghosh chain

The windows of three spins of the chain without the three windows that cross its end. A window
fixes the amplitude of a configuration with the letters `000`, `111`, `100` or `110` by the
amplitudes of lexicographically smaller ones. Only five configurations contain none of these, so
the open chain has at most five ground states.

## Physical assumptions
Those of `MajumdarGhosh`.

## Main definitions
- `openWord p q`

## Main results
- `eq_zero_of_irreducible`
- `irreducible_eq_openWord`

## References
- C. K. Majumdar, D. K. Ghosh, *On next-nearest-neighbor interaction in linear chain. I*,
  J. Math. Phys. **10**, 1388 (1969), doi 10.1063/1.1664978
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.ValenceBonds

open Matrix Finset Complex Equiv PhysicsMath.QuantumMechanics.ManyBody
  PhysicsMath.CondensedMatter.QuantumSpins

variable {M : ℕ} [NeZero M]

omit [NeZero M] in
private theorem site_ne {m n : ℕ} (hm : m < 2 * M) (hn : n < 2 * M) (h : m ≠ n) :
    (m : ZMod (2 * M)) ≠ n := fun e => by
  have := congrArg ZMod.val e
  rw [ZMod.val_natCast_of_lt hm, ZMod.val_natCast_of_lt hn] at this
  exact h this

/-! ### Words that no window of the open chain can reduce -/

/-- A window of the open chain lowers a configuration that contains `000`, `111`, `100` or
`110`, so a ground state of the open chain that vanishes on the other configurations is zero. -/
theorem eq_zero_of_irreducible (hM : 2 ≤ M) {φ : (ZMod (2 * M) → Fin 2) → ℂ}
    (hφ : ∀ n : ℕ, n + 2 < 2 * M → blockSwap M (n : ZMod (2 * M)) *ᵥ φ = 0)
    (h0 : ∀ σ : ZMod (2 * M) → Fin 2, (∀ n : ℕ, n + 2 < 2 * M →
      ¬(σ n = σ (n + 1) ∧ σ (n + 1) = σ (n + 2)) ∧ ¬(σ n = 1 ∧ σ (n + 2) = 0)) → φ σ = 0) :
    φ = 0 := by
  set key : (ZMod (2 * M) → Fin 2) → Lex (Fin (2 * M) → Fin 2) :=
    fun σ => toLex fun n => σ (n.val : ZMod (2 * M)) with hkey
  funext σ
  induction hk : key σ using WellFoundedLT.induction generalizing σ with
  | _ x ih =>
  subst hk
  by_cases hirr : ∀ n : ℕ, n + 2 < 2 * M →
      ¬(σ n = σ (n + 1) ∧ σ (n + 1) = σ (n + 2)) ∧ ¬(σ n = 1 ∧ σ (n + 2) = 0)
  · exact h0 σ hirr
  push Not at hirr
  obtain ⟨n, hn, hred⟩ := hirr
  obtain ⟨hab, hbc, hac⟩ := block_ne hM (n : ZMod (2 * M))
  have hwin := congrFun (hφ n hn) σ
  rw [blockSwap, tripleSwap_mulVec_eq_rotations hab hbc hac, Pi.zero_apply] at hwin
  set a : ZMod (2 * M) := (n : ZMod (2 * M)) with ha
  set p : Perm (ZMod (2 * M)) := swap (a + 1) (a + 2) * swap a (a + 1) with hp
  set q : Perm (ZMod (2 * M)) := swap a (a + 2) * swap a (a + 1) with hq
  change φ σ + φ (σ ∘ p) + φ (σ ∘ q) = 0 at hwin
  have pa : p a = a + 2 := by rw [hp, Perm.mul_apply, swap_apply_left, swap_apply_left]
  have pb : p (a + 1) = a := by
    rw [hp, Perm.mul_apply, swap_apply_right, swap_apply_of_ne_of_ne hab hac]
  have pc : p (a + 2) = a + 1 := by
    rw [hp, Perm.mul_apply, swap_apply_of_ne_of_ne hac.symm hbc.symm, swap_apply_right]
  have qa : q a = a + 1 := by
    rw [hq, Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hab.symm hbc]
  have qb : q (a + 1) = a + 2 := by rw [hq, Perm.mul_apply, swap_apply_right, swap_apply_left]
  have qc : q (a + 2) = a := by
    rw [hq, Perm.mul_apply, swap_apply_of_ne_of_ne hac.symm hbc.symm, swap_apply_right]
  have c1 : ((n + 1 : ℕ) : ZMod (2 * M)) = a + 1 := by rw [Nat.cast_add, Nat.cast_one]
  have c2 : ((n + 2 : ℕ) : ZMod (2 * M)) = a + 2 := by rw [Nat.cast_add, Nat.cast_ofNat]
  -- the sites before the window are not moved
  have fix : ∀ j : ℕ, j < n → p j = j ∧ q j = j := fun j hj => by
    have h1 : (j : ZMod (2 * M)) ≠ a := site_ne (by omega) (by omega) (by omega)
    have h2 : (j : ZMod (2 * M)) ≠ a + 1 := c1 ▸ site_ne (by omega) (by omega) (by omega)
    have h3 : (j : ZMod (2 * M)) ≠ a + 2 := c2 ▸ site_ne (by omega) (by omega) (by omega)
    rw [hp, hq, Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2,
      swap_apply_of_ne_of_ne h2 h3, swap_apply_of_ne_of_ne h1 h3]
    exact ⟨rfl, rfl⟩
  have lower : ∀ (f : Perm (ZMod (2 * M))) (i : ℕ), i < 2 * M
      → (∀ j : ℕ, j < i → σ (f j) = σ j) → σ (f i) < σ i → φ (σ ∘ f) = 0 :=
    fun f i hi h1 h2 => ih _ (show key (σ ∘ f) < key σ from
      ⟨⟨i, hi⟩, fun j hj => h1 j.val hj, h2⟩) _ rfl
  have same : ∀ f : Perm (ZMod (2 * M)), σ (f a) = σ a → σ (f (a + 1)) = σ (a + 1)
      → σ (f (a + 2)) = σ (a + 2) → (∀ z, z ≠ a → z ≠ a + 1 → z ≠ a + 2 → f z = z)
      → σ ∘ f = σ := fun f h1 h2 h3 h4 => by
    funext z
    rcases eq_or_ne z a with rfl | z1
    · exact h1
    rcases eq_or_ne z (a + 1) with rfl | z2
    · exact h2
    rcases eq_or_ne z (a + 2) with rfl | z3
    · exact h3
    exact congrArg σ (h4 z z1 z2 z3)
  have pfix : ∀ z, z ≠ a → z ≠ a + 1 → z ≠ a + 2 → p z = z ∧ q z = z := fun z h1 h2 h3 => by
    rw [hp, hq, Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2,
      swap_apply_of_ne_of_ne h2 h3, swap_apply_of_ne_of_ne h1 h3]
    exact ⟨rfl, rfl⟩
  have letters : (σ a = σ (a + 1) ∧ σ (a + 1) = σ (a + 2))
      ∨ (σ a = 1 ∧ σ (a + 2) = 0) := by
    by_cases h : σ a = σ (a + 1) ∧ σ (a + 1) = σ (a + 2)
    · exact Or.inl h
    · exact Or.inr (hred fun x y => h ⟨x, y⟩)
  rcases letters with ⟨e1, e2⟩ | ⟨e1, e3⟩
  · have hp' : σ ∘ p = σ := same p (by rw [pa, e1, e2]) (by rw [pb, e1]) (by rw [pc, e2])
      fun z h1 h2 h3 => (pfix z h1 h2 h3).1
    have hq' : σ ∘ q = σ := same q (by rw [qa, e1]) (by rw [qb, e2]) (by rw [qc, e1, e2])
      fun z h1 h2 h3 => (pfix z h1 h2 h3).2
    rw [hp', hq'] at hwin
    exact (mul_eq_zero.1 (show (3 : ℂ) * φ σ = 0 by linear_combination hwin)).resolve_left
      three_ne_zero
  have two : ∀ t : Fin 2, t ≠ 0 → t = 1 := by decide
  have hp0 : φ (σ ∘ p) = 0 := lower p n (by omega) (fun j hj => by rw [(fix j hj).1])
    (by rw [← ha, pa, e1, e3]; decide)
  have hq0 : φ (σ ∘ q) = 0 := by
    by_cases e2 : σ (a + 1) = 0
    · exact lower q n (by omega) (fun j hj => by rw [(fix j hj).2])
        (by rw [← ha, qa, e1, e2]; decide)
    · refine lower q (n + 1) (by omega) (fun j hj => ?_) ?_
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
        · rw [(fix j h).2]
        · rw [← ha, qa, two _ e2, e1]
      · rw [c1, qb, two _ e2, e3]
        decide
  rw [hp0, hq0, add_zero, add_zero] at hwin
  exact hwin

/-- The configuration whose even sites are `1` from the `p`-th one on, and whose odd sites are
`1` from the `q`-th one on. -/
def openWord (p q : ℕ) (j : ZMod (2 * M)) : Fin 2 :=
  if (if j.val % 2 = 0 then p else q) ≤ j.val / 2 then 1 else 0

omit [NeZero M] in
theorem openWord_apply (p q : ℕ) {k t : ℕ} (hk : k < M) (ht : t < 2) :
    openWord p q ((2 * k + t : ℕ) : ZMod (2 * M)) =
      if (if t = 0 then p else q) ≤ k then 1 else 0 := by
  have h1 : (2 * k + t) % 2 = t := by omega
  have h2 : (2 * k + t) / 2 = k := by omega
  rw [openWord, ZMod.val_natCast_of_lt (by omega), h1, h2]

/-- Only five configurations cannot be reduced. -/
theorem irreducible_eq_openWord (hM : 2 ≤ M) (σ : ZMod (2 * M) → Fin 2)
    (h : ∀ n : ℕ, n + 2 < 2 * M →
      ¬(σ n = σ (n + 1) ∧ σ (n + 1) = σ (n + 2)) ∧ ¬(σ n = 1 ∧ σ (n + 2) = 0)) :
    σ = openWord 0 M ∨ σ = openWord 1 M ∨ σ = openWord 0 (M - 1)
      ∨ σ = openWord 1 (M - 1) ∨ σ = openWord M 0 := by
  have two : ∀ t : Fin 2, t ≠ 0 ↔ t = 1 := by decide
  have mono : ∀ n : ℕ, n + 2 < 2 * M → σ n = 1 → σ ((n + 2 : ℕ) : ZMod (2 * M)) = 1 :=
    fun n hn h1 => by
      rw [Nat.cast_add, Nat.cast_ofNat]
      exact (two _).1 fun h2 => (h n hn).2 ⟨h1, h2⟩
  -- the first `1` among the sites of one parity
  have first : ∀ e : ℕ, e < 2 → ∃ p ≤ M, ∀ k < M,
      (σ ((2 * k + e : ℕ) : ZMod (2 * M)) = 1 ↔ p ≤ k) := by
    intro e he
    have hex : ∃ k, k = M ∨ σ ((2 * k + e : ℕ) : ZMod (2 * M)) = 1 := ⟨M, Or.inl rfl⟩
    refine ⟨Nat.find hex, Nat.find_min' hex (Or.inl rfl), fun k hk => ⟨fun h1 =>
      Nat.find_min' hex (Or.inr h1), fun hle => ?_⟩⟩
    have hp : σ ((2 * Nat.find hex + e : ℕ) : ZMod (2 * M)) = 1 :=
      (Nat.find_spec hex).resolve_left (by omega)
    have up : ∀ j, Nat.find hex ≤ j → j < M → σ ((2 * j + e : ℕ) : ZMod (2 * M)) = 1 := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => hp
      | succ j _ ih =>
        intro hj'
        have := mono (2 * j + e) (by omega) (ih (by omega))
        rwa [show 2 * (j + 1) + e = 2 * j + e + 2 by ring]
    exact up k hle hk
  obtain ⟨p, hpM, hp⟩ := first 0 two_pos
  obtain ⟨q, hqM, hq⟩ := first 1 one_lt_two
  have hσ : σ = openWord p q := by
    funext j
    obtain ⟨⟨k, t⟩, hj⟩ := (bondSite_bijective (0 : ZMod (2 * M))).2 j
    rw [bondSite, add_zero] at hj
    rw [← hj, openWord_apply p q k.isLt t.isLt]
    have key : σ ((2 * k.val + t.val : ℕ) : ZMod (2 * M)) = 1
        ↔ (if t.val = 0 then p else q) ≤ k.val := by
      fin_cases t
      · exact hp k k.isLt
      · exact hq k k.isLt
    split_ifs at key ⊢ with h1 h2 h2 <;>
      first
        | exact key.2 h2
        | exact not_not.1 (mt (two _).1 (mt key.1 h2))
  -- no `11` before the last two sites, and no `000` at the beginning
  have no11 : ∀ n : ℕ, n + 2 < 2 * M → σ n = 1 → σ ((n + 1 : ℕ) : ZMod (2 * M)) ≠ 1 :=
    fun n hn h1 h2 => by
      have h3 := mono n hn h1
      rw [Nat.cast_add, Nat.cast_one] at h2
      rw [Nat.cast_add, Nat.cast_ofNat] at h3
      exact (h n hn).1 ⟨h1.trans h2.symm, h2.trans h3.symm⟩
  have A : ¬(p ≤ M - 2 ∧ q ≤ M - 2) := fun ⟨a, b⟩ =>
    no11 (2 * (M - 2)) (by omega) ((hp _ (by omega)).2 a) ((hq _ (by omega)).2 b)
  have B : ¬(q ≤ M - 2 ∧ p ≤ M - 1) := fun ⟨a, b⟩ => by
    refine no11 (2 * (M - 2) + 1) (by omega) ((hq _ (by omega)).2 a) ?_
    rw [show 2 * (M - 2) + 1 + 1 = 2 * (M - 1) + 0 by omega]
    exact (hp _ (by omega)).2 b
  have zero : ∀ e k, e < 2 → k < M → (e = 0 → k < p) → (e = 1 → k < q)
      → σ ((2 * k + e : ℕ) : ZMod (2 * M)) = 0 := fun e k he hk h0 h1 => by
    refine not_not.1 (mt (two _).1 fun h => ?_)
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
    · exact absurd ((hp k hk).1 h) (not_le.2 (h0 rfl))
    · exact absurd ((hq k hk).1 h) (not_le.2 (h1 rfl))
  have C : ¬(1 < p ∧ 0 < q) := fun ⟨a, b⟩ => by
    refine (h 0 (by omega)).1 ?_
    have z0 := zero 0 0 two_pos (by omega) (by omega) (by omega)
    have z1 := zero 1 0 one_lt_two (by omega) (by omega) (by omega)
    have z2 := zero 0 1 two_pos (by omega) (by omega) (by omega)
    simp only [mul_zero, add_zero, zero_add, mul_one, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat] at z0 z1 z2
    simp only [Nat.cast_zero, zero_add, z0, z1, z2, and_self]
  have D : ¬(1 < p ∧ 1 < q) := fun ⟨a, b⟩ => by
    refine (h 1 (by omega)).1 ?_
    have z1 := zero 1 0 one_lt_two (by omega) (by omega) (by omega)
    have z2 := zero 0 1 two_pos (by omega) (by omega) (by omega)
    have z3 := zero 1 1 one_lt_two (by omega) (by omega) (by omega)
    simp only [mul_zero, add_zero, zero_add, mul_one, Nat.cast_one, Nat.cast_ofNat,
      Nat.cast_add] at z1 z2 z3
    simp only [Nat.cast_one, one_add_one_eq_two,
      show (1 : ZMod (2 * M)) + 2 = 2 + 1 by ring, z1, z2, z3, and_self]
  have cases : p = 0 ∧ q = M ∨ p = 1 ∧ q = M ∨ p = 0 ∧ q = M - 1 ∨ p = 1 ∧ q = M - 1
      ∨ p = M ∧ q = 0 := by omega
  rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl hσ
  · exact Or.inr (Or.inl hσ)
  · exact Or.inr (Or.inr (Or.inl hσ))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hσ)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hσ)))

end PhysicsMath.CondensedMatter.ValenceBonds
