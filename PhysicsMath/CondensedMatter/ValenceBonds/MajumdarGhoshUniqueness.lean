module

public import Mathlib.Order.PiLex
public import PhysicsMath.CondensedMatter.ValenceBonds.MajumdarGhosh

/-!
# The Majumdar–Ghosh chain has two ground states

On a ring of `N = 2M ≥ 4` spins the ground states of the Majumdar–Ghosh Hamiltonian are the
combinations of the two valence bond states.

The proof first drops the three windows of three spins that cross the end of the chain. A window
of the open chain fixes the amplitude of a configuration with the letters `000`, `111`, `100` or
`110` by the amplitudes of lexicographically smaller ones. Only five configurations contain none of
these, so the open chain has at most five ground states; the window `(N-1, 0, 1)` leaves two.

## Physical assumptions
Those of `MajumdarGhosh`.

## Main results
- `blockSwap_mulVec_eq_zero_iff_mem_span`
- `majumdarGhosh_mulVec_eq_ground_iff_mem_span`
- `finrank_span_valenceBondState`

## References
- C. K. Majumdar, D. K. Ghosh, *On next-nearest-neighbor interaction in linear chain. I*,
  J. Math. Phys. **10**, 1388 (1969)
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
private theorem eq_zero_of_irreducible (hM : 2 ≤ M) {φ : (ZMod (2 * M) → Fin 2) → ℂ}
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
private def word (p q : ℕ) (j : ZMod (2 * M)) : Fin 2 :=
  if (if j.val % 2 = 0 then p else q) ≤ j.val / 2 then 1 else 0

omit [NeZero M] in
private theorem word_apply (p q : ℕ) {k t : ℕ} (hk : k < M) (ht : t < 2) :
    word p q ((2 * k + t : ℕ) : ZMod (2 * M)) = if (if t = 0 then p else q) ≤ k then 1 else 0 := by
  have h1 : (2 * k + t) % 2 = t := by omega
  have h2 : (2 * k + t) / 2 = k := by omega
  rw [word, ZMod.val_natCast_of_lt (by omega), h1, h2]

/-- Only five configurations cannot be reduced. -/
private theorem irreducible_eq_word (hM : 2 ≤ M) (σ : ZMod (2 * M) → Fin 2)
    (h : ∀ n : ℕ, n + 2 < 2 * M →
      ¬(σ n = σ (n + 1) ∧ σ (n + 1) = σ (n + 2)) ∧ ¬(σ n = 1 ∧ σ (n + 2) = 0)) :
    σ = word 0 M ∨ σ = word 1 M ∨ σ = word 0 (M - 1) ∨ σ = word 1 (M - 1) ∨ σ = word M 0 := by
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
  have hσ : σ = word p q := by
    funext j
    obtain ⟨⟨k, t⟩, hj⟩ := (bondSite_bijective (0 : ZMod (2 * M))).2 j
    rw [bondSite, add_zero] at hj
    rw [← hj, word_apply p q k.isLt t.isLt]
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

/-! ### The five ground states of the open chain -/

/-- The bond `(N-1, 0)` of the second covering. -/
private def lastBond (M : ℕ) [NeZero M] : Fin M := ⟨M - 1, Nat.sub_one_lt (NeZero.ne M)⟩

private theorem bondSite_lastBond_one : bondSite (1 : ZMod (2 * M)) (lastBond M, 1) = 0 := by
  have h : 2 * (M - 1) + 1 + 1 = 2 * M := by have := NeZero.pos M; omega
  have h' := congrArg (Nat.cast : ℕ → ZMod (2 * M)) h
  rw [ZMod.natCast_self, Nat.cast_add, Nat.cast_one] at h'
  exact h'

private theorem bondSite_lastBond_zero : bondSite (1 : ZMod (2 * M)) (lastBond M, 0) = -1 := by
  have h := bondSite_one (1 : ZMod (2 * M)) (lastBond M)
  rw [bondSite_lastBond_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Singlets on the bonds `(2k+1, 2k+2)` of the open chain, and the free spins `0` and `N-1`
in the states `a` and `b`. -/
private noncomputable def openState (a b : Fin 2) (σ : ZMod (2 * M) → Fin 2) : ℂ :=
  (if σ 0 = a ∧ σ (-1) = b then 1 else 0)
    * ∏ k ∈ univ.erase (lastBond M),
      singletAmplitude (σ (bondSite 1 (k, 0))) (σ (bondSite 1 (k, 1)))

private theorem ends_ne {k : Fin M} (hk : k ≠ lastBond M) (t : Fin 2) :
    bondSite (1 : ZMod (2 * M)) (k, t) ≠ 0 ∧ bondSite (1 : ZMod (2 * M)) (k, t) ≠ -1 := by
  constructor <;> intro e
  · rw [← bondSite_lastBond_one] at e
    exact hk (Prod.ext_iff.1 ((bondSite_bijective _).1 e)).1
  · rw [← bondSite_lastBond_zero] at e
    exact hk (Prod.ext_iff.1 ((bondSite_bijective _).1 e)).1

private theorem spinSwap_mulVec_openState (a b : Fin 2) {k : Fin M} (hk : k ≠ lastBond M) :
    spinSwap (bondSite (1 : ZMod (2 * M)) (k, 0)) (bondSite 1 (k, 1)) *ᵥ openState a b
      = -openState a b := by
  funext σ
  have hk' : k ∈ univ.erase (lastBond M) := mem_erase.2 ⟨hk, mem_univ _⟩
  have h0 := ends_ne hk 0
  have h1 := ends_ne hk 1
  have e0 : swap (bondSite (1 : ZMod (2 * M)) (k, 0)) (bondSite 1 (k, 1)) 0 = 0 :=
    swap_apply_of_ne_of_ne h0.1.symm h1.1.symm
  have e1 : swap (bondSite (1 : ZMod (2 * M)) (k, 0)) (bondSite 1 (k, 1)) (-1) = -1 :=
    swap_apply_of_ne_of_ne h0.2.symm h1.2.symm
  rw [spinSwap_mulVec_apply, Pi.neg_apply, openState, openState, ← mul_neg,
    ← mul_prod_erase _ _ hk', ← mul_prod_erase _ _ hk', ← neg_mul]
  refine congrArg₂ (· * ·) (if_congr (iff_of_eq (congrArg₂ (fun x y => x = a ∧ y = b)
    (congrArg σ e0) (congrArg σ e1))) rfl rfl) (congrArg₂ (· * ·) ?_ (prod_congr rfl fun l hl => ?_))
  · rw [Function.comp_apply, Function.comp_apply, swap_apply_left, swap_apply_right,
      singletAmplitude_swap]
  · have h : ∀ t t' : Fin 2,
        bondSite (1 : ZMod (2 * M)) (l, t) ≠ bondSite 1 (k, t') := fun t t' e =>
      (mem_erase.1 hl).1 (Prod.ext_iff.1 ((bondSite_bijective _).1 e)).1
    rw [Function.comp_apply, Function.comp_apply, swap_apply_of_ne_of_ne (h _ _) (h _ _),
      swap_apply_of_ne_of_ne (h _ _) (h _ _)]

/-- The open states are ground states of the open chain. -/
private theorem blockSwap_mulVec_openState (hM : 2 ≤ M) (a b : Fin 2) {n : ℕ}
    (hn : n + 2 < 2 * M) : blockSwap M (n : ZMod (2 * M)) *ᵥ openState a b = 0 := by
  obtain ⟨hab, hbc, hac⟩ := block_ne hM (n : ZMod (2 * M))
  have hk : n / 2 < M := by omega
  have hlast : (⟨n / 2, hk⟩ : Fin M) ≠ lastBond M := fun e => by
    have : n / 2 = M - 1 := congrArg Fin.val e
    omega
  have h := spinSwap_mulVec_openState a b hlast
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · -- the bond is the right one of the window
    have hk2 : 2 * k / 2 = k := by omega
    have e0 : bondSite (1 : ZMod (2 * M)) (⟨2 * k / 2, hk⟩, 0) = ((2 * k : ℕ) : ZMod (2 * M)) + 1 := by
      simp only [bondSite, hk2, Fin.val_zero, add_zero]
    have e1 : bondSite (1 : ZMod (2 * M)) (⟨2 * k / 2, hk⟩, 1) = ((2 * k : ℕ) : ZMod (2 * M)) + 2 := by
      rw [bondSite_one, e0, add_assoc, one_add_one_eq_two]
    rw [e0, e1] at h
    have hR : blockSwap M (2 * k : ℕ) = tripleSwap (((2 * k : ℕ) : ZMod (2 * M)) + 1)
        (((2 * k : ℕ) : ZMod (2 * M)) + 2) ((2 * k : ℕ) : ZMod (2 * M)) := by
      rw [blockSwap, tripleSwap, tripleSwap,
        spinSwap_comm (((2 * k : ℕ) : ZMod (2 * M)) + 2),
        spinSwap_comm (((2 * k : ℕ) : ZMod (2 * M)) + 1) ((2 * k : ℕ) : ZMod (2 * M))]
      abel
    rw [hR]
    exact tripleSwap_mulVec_eq_zero_of_antisymm hbc hac.symm hab.symm h
  · have hk2 : (2 * k + 1) / 2 = k := by omega
    have e0 : bondSite (1 : ZMod (2 * M)) (⟨(2 * k + 1) / 2, hk⟩, 0)
        = ((2 * k + 1 : ℕ) : ZMod (2 * M)) := by
      simp only [bondSite, hk2, Fin.val_zero, add_zero, Nat.cast_add, Nat.cast_one]
    have e1 : bondSite (1 : ZMod (2 * M)) (⟨(2 * k + 1) / 2, hk⟩, 1)
        = ((2 * k + 1 : ℕ) : ZMod (2 * M)) + 1 := by rw [bondSite_one, e0]
    rw [e0, e1] at h
    exact tripleSwap_mulVec_eq_zero_of_antisymm hab hbc hac h

/-! ### Uniqueness -/

/-- The second valence bond state is a combination of two open states. -/
private theorem openState_sub_openState :
    openState (M := M) 1 0 - openState 0 1 = (√2 : ℂ) • valenceBondState M 1 := by
  funext σ
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, valenceBondState,
    ← mul_prod_erase univ _ (mem_univ (lastBond M)), bondSite_lastBond_zero,
    bondSite_lastBond_one, openState, openState, ← sub_mul, ← mul_assoc]
  congr 1
  have h2 : (√2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have h : ∀ x y : Fin 2, ((if x = 1 ∧ y = 0 then 1 else 0) - (if x = 0 ∧ y = 1 then 1 else 0)
      : ℂ) = (√2 : ℂ) * singletAmplitude y x := fun x y => by
    fin_cases x <;> fin_cases y <;> simp [singletAmplitude, h2]
  exact h _ _

/-- The configuration with the spins `x` at `0`, `y` at `N-1`, `u` at the other odd sites and
`v` at the other even sites. -/
private def testConfig (x y u v : Fin 2) (j : ZMod (2 * M)) : Fin 2 :=
  if j = 0 then x else if j = -1 then y
    else if ZMod.castHom (dvd_mul_right 2 M) (ZMod 2) j = 1 then u else v

/-- On a configuration that agrees with `testConfig` outside `N-1`, `0`, `1`. -/
private theorem openState_near_testConfig (hM : 2 ≤ M) (a b x y u v : Fin 2)
    (τ : ZMod (2 * M) → Fin 2)
    (h : ∀ z, z ≠ -1 → z ≠ 0 → z ≠ 1 → τ z = testConfig x y u v z) :
    openState a b τ = (if τ 0 = a ∧ τ (-1) = b then 1 else 0)
      * (singletAmplitude (τ 1) v * singletAmplitude u v ^ (M - 2)) := by
  have hz : (⟨0, NeZero.pos M⟩ : Fin M) ≠ lastBond M := fun e => by
    have : 0 = M - 1 := congrArg Fin.val e
    omega
  have hmem : (⟨0, NeZero.pos M⟩ : Fin M) ∈ univ.erase (lastBond M) :=
    mem_erase.2 ⟨hz, mem_univ _⟩
  -- the sites of the other bonds
  have val : ∀ k : Fin M, k ≠ lastBond M → ∀ t : Fin 2, (k.val ≠ 0 ∨ t ≠ 0) →
      τ (bondSite 1 (k, t)) = if t = 0 then u else v := by
    intro k hk t ht
    have h1 : bondSite (1 : ZMod (2 * M)) (k, t) ≠ 1 := fun e => by
      have e' : bondSite (1 : ZMod (2 * M)) (k, t) = bondSite 1 (⟨0, NeZero.pos M⟩, 0) := by
        rw [e]
        simp [bondSite]
      obtain ⟨c1, c2⟩ := Prod.ext_iff.1 ((bondSite_bijective _).1 e')
      exact ht.elim (fun c => c (congrArg Fin.val c1)) fun c => c c2
    have hends := ends_ne hk t
    have hpar : ZMod.castHom (dvd_mul_right 2 M) (ZMod 2) (bondSite (1 : ZMod (2 * M)) (k, t))
        = (t.val : ZMod 2) + 1 := by
      have h2 : (2 : ZMod 2) = 0 := rfl
      simp only [bondSite, map_add, map_mul, map_ofNat, map_natCast, map_one, Nat.cast_add,
        Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul, zero_add]
    rw [h _ hends.2 hends.1 h1, testConfig, ite_eq_right hends.1, ite_eq_right hends.2, hpar]
    have ht2 : t = 0 ∨ t = 1 := by omega
    rcases ht2 with rfl | rfl <;> rfl
  have h10 : bondSite (1 : ZMod (2 * M)) (⟨0, NeZero.pos M⟩, 0) = 1 := by simp [bondSite]
  rw [openState, ← mul_prod_erase _ _ hmem, h10, val _ hz 1 (Or.inr one_ne_zero),
    ite_eq_right one_ne_zero]
  congr 2
  rw [prod_congr rfl (g := fun _ => singletAmplitude u v) fun k hk => ?_, prod_const,
    card_erase_of_mem hmem, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    Nat.sub_sub]
  obtain ⟨hk0, hk1⟩ := mem_erase.1 hk
  have hk' := (mem_erase.1 hk1).1
  have hv : k.val ≠ 0 := fun e => hk0 (Fin.ext e)
  rw [val k hk' 0 (Or.inl hv), val k hk' 1 (Or.inl hv), ite_eq_left rfl, ite_eq_right one_ne_zero]

/-- The window `(N-1, 0, 1)` removes three of the four open states. -/
private theorem coeff_of_blockSwap_last (hM : 2 ≤ M) (c : Fin 2 → Fin 2 → ℂ)
    (h : blockSwap M (-1) *ᵥ (∑ a, ∑ b, c a b • openState a b) = 0) :
    c 0 0 = 0 ∧ c 1 1 = 0 ∧ c 0 1 = -c 1 0 := by
  set χ : (ZMod (2 * M) → Fin 2) → ℂ := ∑ a, ∑ b, c a b • openState a b with hχ
  have e0 : (-1 : ZMod (2 * M)) + 1 = 0 := neg_add_cancel _
  have e1 : (-1 : ZMod (2 * M)) + 2 = 1 := by ring
  obtain ⟨hab, hbc, hac⟩ := block_ne hM (-1 : ZMod (2 * M))
  rw [e0] at hab hbc
  rw [e1] at hbc hac
  have win : ∀ σ : ZMod (2 * M) → Fin 2, χ (σ ∘ swap (-1) 0) + χ (σ ∘ swap 0 1)
      + χ (σ ∘ swap (-1) 1) = 0 := fun σ => by
    have := congrFun h σ
    rwa [blockSwap, e0, e1, tripleSwap_mulVec_apply] at this
  -- the value of `χ` near a test configuration
  have value : ∀ (x y u v : Fin 2) (f : Perm (ZMod (2 * M))),
      (∀ z, z ≠ -1 → z ≠ 0 → z ≠ 1 → f z = z) →
      χ (testConfig x y u v ∘ f) = c (testConfig x y u v (f 0)) (testConfig x y u v (f (-1)))
        * (singletAmplitude (testConfig x y u v (f 1)) v * singletAmplitude u v ^ (M - 2)) := by
    intro x y u v f hf
    have hv := fun a b => openState_near_testConfig hM a b x y u v (testConfig x y u v ∘ f)
      fun z h1 h2 h3 => by rw [Function.comp_apply, hf z h1 h2 h3]
    simp only [hχ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hv, Function.comp_apply,
      ite_and, mul_ite, ite_mul, one_mul, zero_mul, mul_zero, sum_ite_irrel, sum_const_zero,
      sum_ite_eq, mem_univ, ite_true]
  have fix : ∀ z : ZMod (2 * M), z ≠ -1 → z ≠ 0 → z ≠ 1 →
      swap (-1 : ZMod (2 * M)) 0 z = z ∧ swap (0 : ZMod (2 * M)) 1 z = z
        ∧ swap (-1 : ZMod (2 * M)) 1 z = z := fun z h1 h2 h3 =>
    ⟨swap_apply_of_ne_of_ne h1 h2, swap_apply_of_ne_of_ne h2 h3, swap_apply_of_ne_of_ne h1 h3⟩
  have at0 : ∀ x y u v : Fin 2, testConfig (M := M) x y u v 0 = x := fun x y u v => by
    rw [testConfig, ite_eq_left rfl]
  have atm : ∀ x y u v : Fin 2, testConfig (M := M) x y u v (-1) = y := fun x y u v => by
    rw [testConfig, ite_eq_right hab, ite_eq_left rfl]
  have at1 : ∀ x y u v : Fin 2, testConfig (M := M) x y u v 1 = u := fun x y u v => by
    rw [testConfig, ite_eq_right hbc.symm, ite_eq_right hac.symm, ite_eq_left (map_one _)]
  have m0 : swap (-1 : ZMod (2 * M)) 0 (-1) = 0 := swap_apply_left _ _
  have m1 : swap (-1 : ZMod (2 * M)) 0 0 = -1 := swap_apply_right _ _
  have m2 : swap (-1 : ZMod (2 * M)) 0 1 = 1 := swap_apply_of_ne_of_ne hac.symm hbc.symm
  have n0 : swap (0 : ZMod (2 * M)) 1 (-1) = -1 := swap_apply_of_ne_of_ne hab hac
  have n1 : swap (0 : ZMod (2 * M)) 1 0 = 1 := swap_apply_left _ _
  have n2 : swap (0 : ZMod (2 * M)) 1 1 = 0 := swap_apply_right _ _
  have k0 : swap (-1 : ZMod (2 * M)) 1 (-1) = 1 := swap_apply_left _ _
  have k1 : swap (-1 : ZMod (2 * M)) 1 0 = 0 := swap_apply_of_ne_of_ne hab.symm hbc
  have k2 : swap (-1 : ZMod (2 * M)) 1 1 = -1 := swap_apply_right _ _
  have key : ∀ x y u v : Fin 2,
      c y x * (singletAmplitude u v * singletAmplitude u v ^ (M - 2))
      + c u y * (singletAmplitude x v * singletAmplitude u v ^ (M - 2))
      + c x u * (singletAmplitude y v * singletAmplitude u v ^ (M - 2)) = 0 := fun x y u v => by
    have := win (testConfig x y u v)
    rw [value x y u v _ fun z h1 h2 h3 => (fix z h1 h2 h3).1,
      value x y u v _ fun z h1 h2 h3 => (fix z h1 h2 h3).2.1,
      value x y u v _ fun z h1 h2 h3 => (fix z h1 h2 h3).2.2] at this
    simpa only [m0, m1, m2, n0, n1, n2, k0, k1, k2, at0, atm, at1] using this
  have ne : ∀ u v : Fin 2, u ≠ v → singletAmplitude u v ≠ 0 := fun u v => by
    fin_cases u <;> fin_cases v <;> simp [singletAmplitude]
  have z : ∀ t : Fin 2, singletAmplitude t t = 0 := fun t => by
    fin_cases t <;> simp [singletAmplitude]
  have h01 := ne 0 1 zero_ne_one
  have h10 := ne 1 0 one_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · have := key 0 0 0 1
    have h3 : c 0 0 * (3 * (singletAmplitude 0 1 * singletAmplitude 0 1 ^ (M - 2))) = 0 := by
      linear_combination this
    exact (mul_eq_zero.1 h3).resolve_right
      (mul_ne_zero three_ne_zero (mul_ne_zero h01 (pow_ne_zero _ h01)))
  · have := key 1 1 1 0
    have h3 : c 1 1 * (3 * (singletAmplitude 1 0 * singletAmplitude 1 0 ^ (M - 2))) = 0 := by
      linear_combination this
    exact (mul_eq_zero.1 h3).resolve_right
      (mul_ne_zero three_ne_zero (mul_ne_zero h10 (pow_ne_zero _ h10)))
  · have := key 0 1 0 1
    rw [z 1, zero_mul, mul_zero, add_zero] at this
    have h3 : (c 0 1 + c 1 0)
        * (singletAmplitude 0 1 * singletAmplitude 0 1 ^ (M - 2)) = 0 := by
      linear_combination this
    exact eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.1 h3).resolve_right (mul_ne_zero h01 (pow_ne_zero _ h01))).symm.symm

/-- The values of the states on the five irreducible words. -/
private theorem values_on_words (hM : 2 ≤ M) :
    (∀ p q, (p = 0 ∧ q = M ∨ p = M ∧ q = 0) → valenceBondState M 0 (word p q) ≠ 0)
      ∧ (∀ p q, (p = 0 ∨ p = 1) → (q = M - 1) ∨ (p = 1 ∧ q = M) →
          valenceBondState M 0 (word p q) = 0)
      ∧ ∀ p q, (p = 0 ∧ q = M ∨ p = 1 ∧ q = M ∨ p = 0 ∧ q = M - 1 ∨ p = 1 ∧ q = M - 1
          ∨ p = M ∧ q = 0) → ∀ a b : Fin 2,
          (openState a b (word (M := M) p q) ≠ 0
            ↔ (if p = 0 then 1 else 0) = a ∧ (if q ≤ M - 1 then 1 else 0) = b) := by
  have ne : ∀ u v : Fin 2, u ≠ v → singletAmplitude u v ≠ 0 := fun u v => by
    fin_cases u <;> fin_cases v <;> simp [singletAmplitude]
  have z : ∀ t : Fin 2, singletAmplitude t t = 0 := fun t => by
    fin_cases t <;> simp [singletAmplitude]
  have at0 : ∀ (p q : ℕ) (k : Fin M),
      word p q (bondSite (0 : ZMod (2 * M)) (k, 0)) = if p ≤ k.val then 1 else 0 := fun p q k => by
    rw [bondSite, add_zero]
    exact word_apply p q k.isLt two_pos
  have at1 : ∀ (p q : ℕ) (k : Fin M),
      word p q (bondSite (0 : ZMod (2 * M)) (k, 1)) = if q ≤ k.val then 1 else 0 := fun p q k => by
    rw [bondSite, add_zero]
    exact word_apply p q k.isLt one_lt_two
  refine ⟨fun p q h => prod_ne_zero_iff.2 fun k _ => ne _ _ ?_, fun p q hp h => ?_,
    fun p q h a b => ?_⟩
  · have hk := k.isLt
    rw [at0, at1]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [ite_eq_left (Nat.zero_le _), ite_eq_right (not_le.2 hk)]
      exact one_ne_zero
    · rw [ite_eq_right (not_le.2 hk), ite_eq_left (Nat.zero_le _)]
      exact zero_ne_one
  · -- one bond carries two equal spins
    have key : ∃ k : Fin M, (p ≤ k.val ↔ q ≤ k.val) := by
      rcases h with rfl | ⟨rfl, rfl⟩
      · rcases hp with rfl | rfl
        · exact ⟨lastBond M, by simp [lastBond]⟩
        · exact ⟨⟨0, by omega⟩, iff_of_false (by simp) (show ¬M - 1 ≤ 0 by omega)⟩
      · exact ⟨⟨0, by omega⟩, iff_of_false (by simp) (show ¬q ≤ 0 by omega)⟩
    obtain ⟨k, hk⟩ := key
    refine prod_eq_zero (mem_univ k) ?_
    rw [at0, at1]
    simp only [hk]
    exact z _
  · have hbulk : ∏ k ∈ univ.erase (lastBond M), singletAmplitude
        (word p q (bondSite 1 (k, 0))) (word p q (bondSite (1 : ZMod (2 * M)) (k, 1))) ≠ 0 := by
      refine prod_ne_zero_iff.2 fun k hk => ne _ _ ?_
      have hk' : k.val < M - 1 := lt_of_le_of_ne (Nat.le_sub_one_of_lt k.isLt) fun e =>
        (mem_erase.1 hk).1 (Fin.ext e)
      have e0 : bondSite (1 : ZMod (2 * M)) (k, 0) = ((2 * k.val + 1 : ℕ) : ZMod (2 * M)) := by
        simp [bondSite]
      have e1 : bondSite (1 : ZMod (2 * M)) (k, 1)
          = ((2 * (k.val + 1) + 0 : ℕ) : ZMod (2 * M)) := by
        rw [bondSite_one, e0]
        push_cast
        ring
      rw [e0, e1, word_apply p q k.isLt one_lt_two, word_apply p q (by omega) two_pos,
        ite_eq_right one_ne_zero, ite_eq_left rfl]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; exact zero_ne_one
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; exact zero_ne_one
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; exact zero_ne_one
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; exact zero_ne_one
      · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; exact one_ne_zero
    have w0 : word p q (0 : ZMod (2 * M)) = if p = 0 then 1 else 0 := by
      simp [word]
    have wm : word p q (-1 : ZMod (2 * M)) = if q ≤ M - 1 then 1 else 0 := by
      have e : (-1 : ZMod (2 * M)) = ((2 * (M - 1) + 1 : ℕ) : ZMod (2 * M)) := by
        rw [← bondSite_lastBond_zero]
        simp [bondSite, lastBond]
      rw [e, word_apply p q (by omega) one_lt_two, ite_eq_right one_ne_zero]
    rw [openState, mul_ne_zero_iff, and_iff_left hbulk, w0, wm]
    exact ⟨fun h => by
      by_contra hc
      exact h (ite_eq_right hc), fun h => by
      rw [ite_eq_left h]
      exact one_ne_zero⟩

/-- **A vector without total spin `3/2` in any three neighbours is a combination of the two
valence bond states.** -/
theorem blockSwap_mulVec_eq_zero_iff_mem_span (hM : 2 ≤ M)
    (ψ : (ZMod (2 * M) → Fin 2) → ℂ) :
    (∀ i, blockSwap M i *ᵥ ψ = 0)
      ↔ ψ ∈ Submodule.span ℂ {valenceBondState M 0, valenceBondState M 1} := by
  have ground : ∀ s i, blockSwap M i *ᵥ valenceBondState M s = 0 := fun s i =>
    (majumdarGhosh_mulVec_eq_ground_iff hM one_pos _).1
      (majumdarGhosh_mulVec_valenceBondState hM one_pos s) i
  constructor
  swap
  · intro h i
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 h
    rw [mulVec_add, mulVec_smul, mulVec_smul, ground, ground, smul_zero, smul_zero, add_zero]
  intro hψ
  obtain ⟨hA, hA0, hB⟩ := values_on_words hM
  set A := valenceBondState M 0 with hAdef
  -- the values of the open states on the words
  have on : ∀ p q, (p = 0 ∧ q = M ∨ p = 1 ∧ q = M ∨ p = 0 ∧ q = M - 1 ∨ p = 1 ∧ q = M - 1
      ∨ p = M ∧ q = 0) → ∀ a b : Fin 2, (if p = 0 then 1 else 0) = a →
      (if q ≤ M - 1 then 1 else 0) = b → openState a b (word (M := M) p q) ≠ 0 :=
    fun p q h a b h1 h2 => (hB p q h a b).2 ⟨h1, h2⟩
  have off : ∀ p q, (p = 0 ∧ q = M ∨ p = 1 ∧ q = M ∨ p = 0 ∧ q = M - 1 ∨ p = 1 ∧ q = M - 1
      ∨ p = M ∧ q = 0) → ∀ a b : Fin 2,
      ¬((if p = 0 then 1 else 0) = a ∧ (if q ≤ M - 1 then 1 else 0) = b)
      → openState a b (word (M := M) p q) = 0 :=
    fun p q h a b hc => by_contra fun h0 => hc ((hB p q h a b).1 h0)
  have M0 : M ≠ 0 := by omega
  have M1 : M ≠ 1 := by omega
  have le1 : ¬M ≤ M - 1 := by omega
  -- the five words
  have u1 : (0 = 0 ∧ M = M ∨ 0 = 1 ∧ M = M ∨ 0 = 0 ∧ M = M - 1 ∨ 0 = 1 ∧ M = M - 1
      ∨ 0 = M ∧ M = 0) := by omega
  have w2 : (1 = 0 ∧ M = M ∨ 1 = 1 ∧ M = M ∨ 1 = 0 ∧ M = M - 1 ∨ 1 = 1 ∧ M = M - 1
      ∨ 1 = M ∧ M = 0) := by omega
  have w1 : (0 = 0 ∧ M - 1 = M ∨ 0 = 1 ∧ M - 1 = M ∨ 0 = 0 ∧ M - 1 = M - 1
      ∨ 0 = 1 ∧ M - 1 = M - 1 ∨ 0 = M ∧ M - 1 = 0) := by omega
  have w3 : (1 = 0 ∧ M - 1 = M ∨ 1 = 1 ∧ M - 1 = M ∨ 1 = 0 ∧ M - 1 = M - 1
      ∨ 1 = 1 ∧ M - 1 = M - 1 ∨ 1 = M ∧ M - 1 = 0) := by omega
  have u2 : (M = 0 ∧ 0 = M ∨ M = 1 ∧ 0 = M ∨ M = 0 ∧ 0 = M - 1 ∨ M = 1 ∧ 0 = M - 1
      ∨ M = M ∧ 0 = 0) := by omega
  -- choose the coefficients one after the other
  set δ := ψ (word 0 (M - 1)) / openState 1 1 (word (M := M) 0 (M - 1)) with hδ
  set ε := ψ (word 1 M) / openState 0 0 (word (M := M) 1 M) with hε
  set γ := ψ (word 1 (M - 1)) / openState 0 1 (word (M := M) 1 (M - 1)) with hγ
  set α := (ψ (word M 0) - γ * openState 0 1 (word (M := M) M 0)) / A (word M 0) with hα
  set β := (ψ (word 0 M) - α * A (word 0 M)) / openState 1 0 (word (M := M) 0 M) with hβ
  set c : Fin 2 → Fin 2 → ℂ := !![ε, γ; β, δ] with hc
  set χ : (ZMod (2 * M) → Fin 2) → ℂ := ∑ a, ∑ b, c a b • openState a b with hχ
  have hχv : ∀ σ, χ σ = ε * openState 0 0 σ + γ * openState 0 1 σ + β * openState 1 0 σ
      + δ * openState 1 1 σ := fun σ => by
    simp only [hχ, hc, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    ring
  have hopen : ∀ n : ℕ, n + 2 < 2 * M → blockSwap M (n : ZMod (2 * M)) *ᵥ χ = 0 := fun n hn => by
    simp only [hχ, mulVec_sum, mulVec_smul, blockSwap_mulVec_openState hM _ _ hn, smul_zero,
      sum_const_zero]
  have hzero : ψ - α • A - χ = 0 := by
    refine eq_zero_of_irreducible hM (fun n hn => ?_) fun σ hσ => ?_
    · rw [mulVec_sub, mulVec_sub, mulVec_smul, hψ, hAdef, ground, hopen n hn, smul_zero,
        sub_zero, sub_zero]
    rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hχv, sub_sub, sub_eq_zero]
    rcases irreducible_eq_word hM σ hσ with rfl | rfl | rfl | rfl | rfl
    · have n1 := on 0 M u1 1 0 (by simp) (by simp [le1])
      rw [off 0 M u1 0 0 (by simp), off 0 M u1 0 1 (by simp), off 0 M u1 1 1 (by simp [le1]),
        hβ, div_mul_cancel₀ _ n1]
      ring
    · have n1 := on 1 M w2 0 0 (by simp) (by simp [le1])
      rw [off 1 M w2 0 1 (by simp [le1]), off 1 M w2 1 0 (by simp), off 1 M w2 1 1 (by simp),
        hA0 1 M (Or.inr rfl) (Or.inr ⟨rfl, rfl⟩), hε, div_mul_cancel₀ _ n1]
      ring
    · have n1 := on 0 (M - 1) w1 1 1 (by simp) (by simp)
      rw [off 0 (M - 1) w1 0 0 (by simp), off 0 (M - 1) w1 0 1 (by simp),
        off 0 (M - 1) w1 1 0 (by simp), hA0 0 (M - 1) (Or.inl rfl) (Or.inl rfl), hδ,
        div_mul_cancel₀ _ n1]
      ring
    · have n1 := on 1 (M - 1) w3 0 1 (by simp) (by simp)
      rw [off 1 (M - 1) w3 0 0 (by simp), off 1 (M - 1) w3 1 0 (by simp),
        off 1 (M - 1) w3 1 1 (by simp), hA0 1 (M - 1) (Or.inr rfl) (Or.inl rfl), hγ,
        div_mul_cancel₀ _ n1]
      ring
    · have n1 : A (word M 0) ≠ 0 := hA M 0 (Or.inr ⟨rfl, rfl⟩)
      rw [off M 0 u2 0 0 (by simp [M0]), off M 0 u2 1 0 (by simp [M0]),
        off M 0 u2 1 1 (by simp [M0]), hα, div_mul_cancel₀ _ n1]
      ring
  have hψχ : ψ = α • A + χ := by rwa [sub_sub, sub_eq_zero] at hzero
  -- the last window
  have hlast : blockSwap M (-1) *ᵥ χ = 0 := by
    have h := hψ (-1)
    rwa [hψχ, mulVec_add, mulVec_smul, hAdef, ground, smul_zero, zero_add] at h
  obtain ⟨c00, c11, c01⟩ := coeff_of_blockSwap_last hM c hlast
  simp only [hc, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    at c00 c11 c01
  have hχB : χ = (β * (√2 : ℂ)) • valenceBondState M 1 := by
    rw [mul_smul, ← openState_sub_openState]
    funext σ
    rw [hχv, c00, c11, c01, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  exact Submodule.mem_span_pair.2 ⟨α, β * (√2 : ℂ), (hψχ.trans (by rw [hχB])).symm⟩

/-- **The only ground states of the Majumdar–Ghosh chain** are the combinations of the two
valence bond states. -/
theorem majumdarGhosh_mulVec_eq_ground_iff_mem_span (hM : 2 ≤ M) {J : ℝ} (hJ : 0 < J)
    (ψ : (ZMod (2 * M) → Fin 2) → ℂ) :
    majumdarGhoshHamiltonian M J *ᵥ ψ = ((-(3 * J * M / 4) : ℝ) : ℂ) • ψ
      ↔ ψ ∈ Submodule.span ℂ {valenceBondState M 0, valenceBondState M 1} :=
  (majumdarGhosh_mulVec_eq_ground_iff hM hJ ψ).trans (blockSwap_mulVec_eq_zero_iff_mem_span hM ψ)

/-- **The ground space has the dimension two.** -/
theorem finrank_span_valenceBondState (hM : 2 ≤ M) :
    Module.finrank ℂ (Submodule.span ℂ {valenceBondState M 0, valenceBondState M 1}) = 2 := by
  have h := finrank_span_eq_card (linearIndependent_valenceBondState (M := M) hM)
  rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Fintype.card_fin] at h

end PhysicsMath.CondensedMatter.ValenceBonds
