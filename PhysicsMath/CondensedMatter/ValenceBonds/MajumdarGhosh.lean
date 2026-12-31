module

public import Mathlib.Data.ZMod.Basic
public import PhysicsMath.CondensedMatter.ValenceBonds.Exchange

/-!
# The Majumdar–Ghosh chain

A ring of an even number `N = 2M ≥ 4` of spins `½` with
`H = J ∑_i (S_i·S_(i+1) + ½ S_i·S_(i+2))`, `J > 0`. Since
`H = (J/4) ∑_i R_i - (3/8) J N`, where `R_i ≥ 0` is three times the projector on total spin `3/2`
of the spins `i`, `i+1`, `i+2`, no energy lies below `-(3/8) J N`. The two products of singlets on
the bonds `(2k, 2k+1)` and `(2k+1, 2k+2)` have this energy. They are linearly independent, their
overlap is `(-1)^M 2^(1-M)`, and in each of them `⟨S_i·S_j⟩` is `-3/4` on a bond and zero
for all other pairs: there is no magnetic order.

## Physical assumptions
The Hamiltonian is a model: it is an input that describes the system. The singlet states are
ground states of it, not of the Heisenberg chain.

## Main definitions
- `majumdarGhoshHamiltonian M J`
- `valenceBondState M s`: singlets on the bonds `(2k+s, 2k+1+s)`

## Main results
- `majumdarGhoshHamiltonian_eq`
- `le_majumdarGhosh_energy`, `majumdarGhosh_mulVec_eq_ground_iff`
- `majumdarGhosh_mulVec_valenceBondState`
- `dotProduct_valenceBondState_self`, `dotProduct_valenceBondState_zero_one`,
  `linearIndependent_valenceBondState`
- `expectation_spinDot_bond`, `expectation_spinDot_of_not_bond`

## Not covered
Excitations and the gap, open chains, whether a real material is described by the model. That
there are no other ground states is proved in `MajumdarGhoshUniqueness`.

## References
- C. K. Majumdar, D. K. Ghosh, *On next-nearest-neighbor interaction in linear chain. I*,
  J. Math. Phys. **10**, 1388 (1969), doi 10.1063/1.1664978
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.ValenceBonds

open Matrix Finset Complex Equiv PhysicsMath.QuantumMechanics.ManyBody
  PhysicsMath.CondensedMatter.QuantumSpins
open scoped ComplexConjugate ComplexOrder

variable {M : ℕ} [NeZero M]

/-- **The Majumdar–Ghosh Hamiltonian** on a ring of `2M` spins. -/
noncomputable def majumdarGhoshHamiltonian (M : ℕ) [NeZero M] (J : ℝ) :
    SpinOp (ZMod (2 * M)) 1 :=
  (J : ℂ) • ∑ i : ZMod (2 * M), (spinDot 1 i (i + 1) + (2⁻¹ : ℂ) • spinDot 1 i (i + 2))

/-- The three exchanges of the spins `i`, `i+1`, `i+2`. -/
def blockSwap (M : ℕ) [NeZero M] (i : ZMod (2 * M)) : SpinOp (ZMod (2 * M)) 1 :=
  tripleSwap i (i + 1) (i + 2)

omit [NeZero M] in
theorem block_ne (hM : 2 ≤ M) (i : ZMod (2 * M)) : i ≠ i + 1 ∧ i + 1 ≠ i + 2 ∧ i ≠ i + 2 := by
  have h : ∀ n : ℕ, 0 < n → n < 2 * M → (n : ZMod (2 * M)) ≠ 0 := fun n h0 hn h => by
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd h0 h) (by omega)
  have h1 : (1 : ZMod (2 * M)) ≠ 0 := by simpa using h 1 one_pos (by omega)
  have h2 : (2 : ZMod (2 * M)) ≠ 0 := by simpa using h 2 two_pos (by omega)
  refine ⟨fun e => h1 ?_, fun e => h1 ?_, fun e => h2 ?_⟩
  · linear_combination -e
  · linear_combination -e
  · linear_combination -e

/-- **`H = (J/4) ∑ R_i - (3/8) J N`** with `N = 2M`. -/
theorem majumdarGhoshHamiltonian_eq (hM : 2 ≤ M) (J : ℝ) :
    majumdarGhoshHamiltonian M J
      = ((J / 4 : ℝ) : ℂ) • ∑ i, blockSwap M i - ((3 * J * M / 4 : ℝ) : ℂ) • 1 := by
  have h : ∀ i : ZMod (2 * M),
      spinDot 1 i (i + 1) + (2⁻¹ : ℂ) • spinDot 1 i (i + 2)
        = (2⁻¹ : ℂ) • spinSwap i (i + 1) + (4⁻¹ : ℂ) • spinSwap i (i + 2)
          - (8⁻¹ * 3 : ℂ) • 1 := fun i => by
    rw [spinDot_one_eq_spinSwap (block_ne hM i).1, spinDot_one_eq_spinSwap (block_ne hM i).2.2]
    module
  have hshift : ∑ i : ZMod (2 * M), spinSwap (i + 1) (i + 2)
      = ∑ i : ZMod (2 * M), spinSwap i (i + 1) := by
    refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun i => ?_
    rw [coe_addRight, add_assoc, one_add_one_eq_two]
  have hR : ∑ i, blockSwap M i = (2 : ℂ) • ∑ i : ZMod (2 * M), spinSwap i (i + 1)
      + ∑ i : ZMod (2 * M), spinSwap i (i + 2) := by
    simp only [blockSwap, tripleSwap, sum_add_distrib, hshift, two_smul]
  have hsum : ∑ _i : ZMod (2 * M), (8⁻¹ * 3 : ℂ) • (1 : SpinOp (ZMod (2 * M)) 1)
      = ((2 * M : ℕ) : ℂ) • (8⁻¹ * 3 : ℂ) • 1 := by
    rw [sum_const, card_univ, ZMod.card, Nat.cast_smul_eq_nsmul]
  simp only [majumdarGhoshHamiltonian, h, sum_sub_distrib, sum_add_distrib, ← smul_sum, hsum, hR]
  push_cast
  module

private theorem star_dotProduct_sum_blockSwap (hM : 2 ≤ M)
    (ψ : (ZMod (2 * M) → Fin 2) → ℂ) :
    star ψ ⬝ᵥ (∑ i, blockSwap M i) *ᵥ ψ
      = 3⁻¹ * ∑ i, star (blockSwap M i *ᵥ ψ) ⬝ᵥ (blockSwap M i *ᵥ ψ) := by
  rw [sum_mulVec, dotProduct_sum, mul_sum]
  exact sum_congr rfl fun i _ => star_dotProduct_tripleSwap (block_ne hM i).1
    (block_ne hM i).2.1 (block_ne hM i).2.2 ψ

private theorem energy_eq (hM : 2 ≤ M) (J : ℝ) (ψ : (ZMod (2 * M) → Fin 2) → ℂ) :
    star ψ ⬝ᵥ majumdarGhoshHamiltonian M J *ᵥ ψ
      = ((J / 4 : ℝ) : ℂ) * (star ψ ⬝ᵥ (∑ i, blockSwap M i) *ᵥ ψ)
        - ((3 * J * M / 4 : ℝ) : ℂ) * (star ψ ⬝ᵥ ψ) := by
  rw [majumdarGhoshHamiltonian_eq hM, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

/-- **No energy lies below `-(3/8) J N`**, `N = 2M`. -/
theorem le_majumdarGhosh_energy (hM : 2 ≤ M) {J : ℝ} (hJ : 0 ≤ J) {E : ℝ}
    {ψ : (ZMod (2 * M) → Fin 2) → ℂ} (h0 : ψ ≠ 0)
    (hψ : majumdarGhoshHamiltonian M J *ᵥ ψ = (E : ℂ) • ψ) : -(3 * J * M / 4) ≤ E := by
  have hpos : (0 : ℂ) < star ψ ⬝ᵥ ψ :=
    lt_of_le_of_ne (dotProduct_star_self_nonneg ψ)
      (Ne.symm (mt dotProduct_star_self_eq_zero.1 h0))
  have hR : (0 : ℂ) ≤ star ψ ⬝ᵥ (∑ i, blockSwap M i) *ᵥ ψ := by
    rw [star_dotProduct_sum_blockSwap hM]
    exact mul_nonneg (by positivity) (sum_nonneg fun i _ => dotProduct_star_self_nonneg _)
  have h := energy_eq hM J ψ
  rw [hψ, dotProduct_smul, smul_eq_mul, eq_sub_iff_add_eq, ← add_mul, ← ofReal_add] at h
  have h' : (0 : ℂ) ≤ ((E + 3 * J * M / 4 : ℝ) : ℂ) * (star ψ ⬝ᵥ ψ) := by
    rw [h]
    exact mul_nonneg (by exact_mod_cast div_nonneg hJ (by norm_num)) hR
  have h1 := (Complex.nonneg_iff.1 h').1
  rw [re_ofReal_mul] at h1
  have := nonneg_of_mul_nonneg_left h1 (Complex.pos_iff.1 hpos).1
  linarith

/-- **The ground states** are the vectors without a part of total spin `3/2` in any three
neighbours. -/
theorem majumdarGhosh_mulVec_eq_ground_iff (hM : 2 ≤ M) {J : ℝ} (hJ : 0 < J)
    (ψ : (ZMod (2 * M) → Fin 2) → ℂ) :
    majumdarGhoshHamiltonian M J *ᵥ ψ = ((-(3 * J * M / 4) : ℝ) : ℂ) • ψ
      ↔ ∀ i, blockSwap M i *ᵥ ψ = 0 := by
  have hH : majumdarGhoshHamiltonian M J *ᵥ ψ
      = ((J / 4 : ℝ) : ℂ) • ((∑ i, blockSwap M i) *ᵥ ψ)
        + ((-(3 * J * M / 4) : ℝ) : ℂ) • ψ := by
    rw [majumdarGhoshHamiltonian_eq hM, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
      ofReal_neg, neg_smul, sub_eq_add_neg]
  have hJ4 : ((J / 4 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  rw [hH, add_eq_right, smul_eq_zero, or_iff_right hJ4]
  constructor
  · intro h i
    have h1 := star_dotProduct_sum_blockSwap hM ψ
    rw [h, dotProduct_zero, eq_comm, mul_eq_zero, or_iff_right (by norm_num : (3⁻¹ : ℂ) ≠ 0),
      sum_eq_zero_iff_of_nonneg fun i _ => dotProduct_star_self_nonneg _] at h1
    exact dotProduct_star_self_eq_zero.1 (h1 i (mem_univ i))
  · intro h
    rw [sum_mulVec]
    exact sum_eq_zero fun i _ => h i

/-! ### The two valence bond states -/

/-- The amplitude `(δ_(p↑) δ_(q↓) - δ_(p↓) δ_(q↑)) / √2` of a singlet. -/
noncomputable def singletAmplitude (p q : Fin 2) : ℂ :=
  ((√2)⁻¹ : ℝ) * (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) p q

theorem singletAmplitude_swap (p q : Fin 2) :
    singletAmplitude q p = -singletAmplitude p q := by
  fin_cases p <;> fin_cases q <;> simp [singletAmplitude]

private theorem sqrt_two_inv_mul_self : ((√2 : ℂ))⁻¹ * ((√2 : ℂ))⁻¹ = 2⁻¹ := by
  rw [← mul_inv, ← ofReal_mul, Real.mul_self_sqrt zero_le_two, ofReal_ofNat]

private theorem conj_singlet_mul_self (p q : Fin 2) :
    conj (singletAmplitude p q) * singletAmplitude p q = if p = q then 0 else 2⁻¹ := by
  fin_cases p <;> fin_cases q <;> simp [singletAmplitude, sqrt_two_inv_mul_self]

/-- The site `2k + t + s`: the end `t` of the bond `k` of the covering `s`. -/
def bondSite (s : ZMod (2 * M)) (x : Fin M × Fin 2) : ZMod (2 * M) :=
  ((2 * x.1.val + x.2.val : ℕ) : ZMod (2 * M)) + s

theorem bondSite_bijective (s : ZMod (2 * M)) : Function.Bijective (bondSite s) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => ?_, ?_⟩
  · have hlt : ∀ x : Fin M × Fin 2, 2 * x.1.val + x.2.val < 2 * M := fun x => by
      have := x.1.isLt
      have := x.2.isLt
      omega
    have h' := congrArg ZMod.val (add_right_cancel h)
    rw [ZMod.val_natCast_of_lt (hlt x), ZMod.val_natCast_of_lt (hlt y)] at h'
    have := x.2.isLt
    have := y.2.isLt
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card, mul_comm]

omit [NeZero M] in
theorem bondSite_one (s : ZMod (2 * M)) (k : Fin M) :
    bondSite s (k, 1) = bondSite s (k, 0) + 1 := by
  simp only [bondSite, Fin.val_one, Fin.val_zero, add_zero, Nat.cast_add, Nat.cast_one]
  ring

/-- **The valence bond state** of the covering `s`: a singlet on every bond
`(2k+s, 2k+1+s)`. -/
noncomputable def valenceBondState (M : ℕ) [NeZero M] (s : ZMod (2 * M))
    (σ : ZMod (2 * M) → Fin 2) : ℂ :=
  ∏ k : Fin M, singletAmplitude (σ (bondSite s (k, 0))) (σ (bondSite s (k, 1)))

/-- The state changes sign under the exchange of the two spins of a bond. -/
theorem spinSwap_mulVec_valenceBondState (s : ZMod (2 * M)) (k : Fin M) :
    spinSwap (bondSite s (k, 0)) (bondSite s (k, 1)) *ᵥ valenceBondState M s
      = -valenceBondState M s := by
  funext σ
  rw [spinSwap_mulVec_apply, Pi.neg_apply, valenceBondState, valenceBondState,
    ← mul_prod_erase univ _ (mem_univ k), ← mul_prod_erase univ _ (mem_univ k), ← neg_mul]
  refine congrArg₂ _ ?_ (prod_congr rfl fun l hl => ?_)
  · rw [Function.comp_apply, Function.comp_apply, swap_apply_left, swap_apply_right,
      singletAmplitude_swap]
  · have h : ∀ t t' : Fin 2, bondSite s (l, t) ≠ bondSite s (k, t') := fun t t' e =>
      (mem_erase.1 hl).1 (Prod.ext_iff.1 ((bondSite_bijective s).1 e)).1
    rw [Function.comp_apply, Function.comp_apply, swap_apply_of_ne_of_ne (h _ _) (h _ _),
      swap_apply_of_ne_of_ne (h _ _) (h _ _)]

/-- A vector that changes sign under the exchange of two neighbours among three spins has no part
of total spin `3/2`. -/
theorem tripleSwap_mulVec_eq_zero_of_antisymm {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {a b c : Λ}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) {ψ : (Λ → Fin 2) → ℂ}
    (h : spinSwap a b *ᵥ ψ = -ψ) : tripleSwap a b c *ᵥ ψ = 0 := by
  have h1 : tripleSwap a b c *ᵥ ψ = -(tripleSwap a b c *ᵥ ψ) := by
    conv_lhs => rw [← tripleSwap_mul_spinSwap hab hbc hac, ← mulVec_mulVec, h, mulVec_neg]
  funext σ
  exact self_eq_neg.1 (congrFun h1 σ)

private theorem blockSwap_mulVec_valenceBondState (hM : 2 ≤ M) (s i : ZMod (2 * M)) :
    blockSwap M i *ᵥ valenceBondState M s = 0 := by
  obtain ⟨hab, hbc, hac⟩ := block_ne hM i
  obtain ⟨⟨k, t⟩, hk⟩ := (bondSite_bijective s).2 i
  fin_cases t
  · change bondSite s (k, 0) = i at hk
    refine tripleSwap_mulVec_eq_zero_of_antisymm hab hbc hac ?_
    rw [← hk, ← bondSite_one]
    exact spinSwap_mulVec_valenceBondState s k
  · change bondSite s (k, 1) = i at hk
    obtain ⟨⟨l, t⟩, hl⟩ := (bondSite_bijective s).2 (i + 1)
    have ht : t = 0 := by
      by_contra ht
      obtain rfl : t = 1 := by omega
      rw [bondSite_one] at hl
      have e : bondSite s (l, 0) = bondSite s (k, 1) := by rw [hk, add_right_cancel hl]
      exact zero_ne_one (Prod.ext_iff.1 ((bondSite_bijective s).1 e)).2
    subst ht
    have hR : blockSwap M i = tripleSwap (i + 1) (i + 2) i := by
      rw [blockSwap, tripleSwap, tripleSwap, spinSwap_comm (i + 2) i, spinSwap_comm (i + 1) i]
      abel
    rw [hR]
    refine tripleSwap_mulVec_eq_zero_of_antisymm hbc hac.symm hab.symm ?_
    have e : bondSite s (l, 1) = i + 2 := by
      rw [bondSite_one, hl, add_assoc, one_add_one_eq_two]
    rw [← hl, ← e, hl]
    rw [← hl]
    exact spinSwap_mulVec_valenceBondState s l

/-- **The valence bond states have the energy `-(3/8) J N`** for every `J`; for `J ≥ 0` they are
ground states (`le_majumdarGhosh_energy`). -/
theorem majumdarGhosh_mulVec_valenceBondState (hM : 2 ≤ M) (J : ℝ) (s : ZMod (2 * M)) :
    majumdarGhoshHamiltonian M J *ᵥ valenceBondState M s
      = ((-(3 * J * M / 4) : ℝ) : ℂ) • valenceBondState M s := by
  rw [majumdarGhoshHamiltonian_eq hM, sub_mulVec, smul_mulVec, smul_mulVec, sum_mulVec,
    sum_eq_zero fun i _ => blockSwap_mulVec_valenceBondState hM s i, smul_zero, zero_sub,
    one_mulVec, Complex.ofReal_neg, neg_smul]

/-- The values of a configuration at the ends of the bonds. -/
private noncomputable def bondValues (s : ZMod (2 * M)) :
    (ZMod (2 * M) → Fin 2) ≃ (Fin M → Fin 2 × Fin 2) :=
  ((Equiv.ofBijective _ (bondSite_bijective s)).arrowCongr (Equiv.refl _)).symm.trans
    ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => finTwoArrowEquiv _))

/-- The valence bond states are normalized. -/
theorem dotProduct_valenceBondState_self (s : ZMod (2 * M)) :
    star (valenceBondState M s) ⬝ᵥ valenceBondState M s = 1 := by
  have h : ∑ p : Fin 2 × Fin 2, conj (singletAmplitude p.1 p.2) * singletAmplitude p.1 p.2
      = 1 := by
    simp only [conj_singlet_mul_self, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  calc star (valenceBondState M s) ⬝ᵥ valenceBondState M s
      = ∑ σ, ∏ k : Fin M, (fun p : Fin 2 × Fin 2 =>
          conj (singletAmplitude p.1 p.2) * singletAmplitude p.1 p.2) (bondValues s σ k) := by
        refine sum_congr rfl fun σ _ => ?_
        rw [Pi.star_apply, valenceBondState, star_def, map_prod, ← prod_mul_distrib]
        rfl
    _ = ∑ τ : Fin M → Fin 2 × Fin 2, ∏ k, conj (singletAmplitude (τ k).1 (τ k).2)
          * singletAmplitude (τ k).1 (τ k).2 := (bondValues s).sum_comp fun τ => ∏ k,
            conj (singletAmplitude (τ k).1 (τ k).2) * singletAmplitude (τ k).1 (τ k).2
    _ = 1 := by
        rw [← Fintype.prod_sum fun (_ : Fin M) (p : Fin 2 × Fin 2) =>
          conj (singletAmplitude p.1 p.2) * singletAmplitude p.1 p.2]
        simp only [h, prod_const_one]

/-- The parity of a site. -/
private def parity (j : ZMod (2 * M)) : Fin 2 := ZMod.castHom (dvd_mul_right 2 M) (ZMod 2) j

omit [NeZero M] in
private theorem parity_add (x y : ZMod (2 * M)) : parity (x + y) = parity x + parity y :=
  map_add (ZMod.castHom (dvd_mul_right 2 M) (ZMod 2)) x y

omit [NeZero M] in
private theorem parity_zero : parity (0 : ZMod (2 * M)) = 0 :=
  map_zero (ZMod.castHom (dvd_mul_right 2 M) (ZMod 2))

omit [NeZero M] in
private theorem parity_one : parity (1 : ZMod (2 * M)) = 1 :=
  map_one (ZMod.castHom (dvd_mul_right 2 M) (ZMod 2))

open Fin.NatCast in
omit [NeZero M] in
private theorem parity_bondSite (s : ZMod (2 * M)) (k : Fin M) (t : Fin 2) :
    parity (bondSite s (k, t)) = t + parity s := by
  have h : ∀ n : ℕ, parity (n : ZMod (2 * M)) = (n : Fin 2) := fun n => by
    induction n with
    | zero => rw [Nat.cast_zero, Nat.cast_zero, parity_zero]
    | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, parity_add, parity_one, ih]
  rw [bondSite, parity_add, h]
  have h3 : ((2 * k.val : ℕ) : Fin 2) = 0 := by
    apply Fin.ext
    simp [Fin.val_natCast]
  rw [Nat.cast_add, h3, zero_add, Fin.cast_val_eq_self]

/-- The alternating configuration that starts with `a`. -/
private def alternating (a : Fin 2) (j : ZMod (2 * M)) : Fin 2 := a + parity j

/-- A configuration on which both states do not vanish is alternating. -/
private theorem eq_alternating {σ : ZMod (2 * M) → Fin 2} (h0 : valenceBondState M 0 σ ≠ 0)
    (h1 : valenceBondState M 1 σ ≠ 0) : σ = alternating (σ 0) := by
  have hstep : ∀ j, σ (j + 1) = σ j + 1 := by
    have key : ∀ s : ZMod (2 * M), valenceBondState M s σ ≠ 0 → ∀ k : Fin M,
        σ (bondSite s (k, 0) + 1) = σ (bondSite s (k, 0)) + 1 := fun s h k => by
      have hk := prod_ne_zero_iff.1 h k (mem_univ k)
      rw [bondSite_one] at hk
      have h2 : ∀ p q : Fin 2, singletAmplitude p q ≠ 0 → q = p + 1 := fun p q => by
        fin_cases p <;> fin_cases q <;> simp [singletAmplitude]
      exact h2 _ _ hk
    intro j
    obtain ⟨⟨k, t⟩, hk⟩ := (bondSite_bijective (0 : ZMod (2 * M))).2 j
    fin_cases t
    · change bondSite 0 (k, 0) = j at hk
      rw [← hk]
      exact key 0 h0 k
    · change bondSite 0 (k, 1) = j at hk
      have e : bondSite 1 (k, 0) = j := by
        rw [← hk, bondSite_one]
        simp only [bondSite, add_zero]
      rw [← e]
      exact key 1 h1 k
  funext j
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective j
  induction n with
  | zero => rw [Nat.cast_zero, alternating, parity_zero, add_zero]
  | succ n ih =>
    rw [Nat.cast_succ, hstep, ih]
    simp only [alternating, parity_add, parity_one, add_assoc]

/-- **The overlap of the two states** is `(-1)^M 2^(1-M) = 2 (-1/2)^M`. -/
theorem dotProduct_valenceBondState_zero_one :
    star (valenceBondState M 0) ⬝ᵥ valenceBondState M 1 = 2 * (-2⁻¹) ^ M := by
  have halt : ∀ a : Fin 2, conj (valenceBondState M 0 (alternating a))
      * valenceBondState M 1 (alternating a) = (-2⁻¹) ^ M := fun a => by
    have h : ∀ p : Fin 2, conj (singletAmplitude p (p + 1)) * singletAmplitude (p + 1) (p + 1 + 1)
        = -2⁻¹ := fun p => by
      have e : p + 1 + 1 = p := by revert p; decide
      have ne : p ≠ p + 1 := by revert p; decide
      rw [e, singletAmplitude_swap p (p + 1), mul_neg, conj_singlet_mul_self, ite_eq_right ne]
    have h00 : ∀ k : Fin M,
        alternating a (bondSite (0 : ZMod (2 * M)) (k, 0)) = a := fun k => by
      rw [alternating, parity_bondSite, parity_zero, add_zero, add_zero]
    have h01 : ∀ k : Fin M,
        alternating a (bondSite (0 : ZMod (2 * M)) (k, 1)) = a + 1 := fun k => by
      rw [alternating, parity_bondSite, parity_zero, add_zero]
    have h10 : ∀ k : Fin M,
        alternating a (bondSite (1 : ZMod (2 * M)) (k, 0)) = a + 1 := fun k => by
      rw [alternating, parity_bondSite, parity_one, zero_add]
    have h11 : ∀ k : Fin M,
        alternating a (bondSite (1 : ZMod (2 * M)) (k, 1)) = a + 1 + 1 := fun k => by
      rw [alternating, parity_bondSite, parity_one, add_assoc]
    have hterm : ∀ k : Fin M,
        conj (singletAmplitude (alternating a (bondSite (0 : ZMod (2 * M)) (k, 0)))
            (alternating a (bondSite (0 : ZMod (2 * M)) (k, 1))))
          * singletAmplitude (alternating a (bondSite (1 : ZMod (2 * M)) (k, 0)))
            (alternating a (bondSite (1 : ZMod (2 * M)) (k, 1))) = -2⁻¹ := fun k => by
      rw [h00, h01, h10, h11]
      exact h a
    rw [valenceBondState, valenceBondState, map_prod, ← prod_mul_distrib,
      prod_congr rfl fun k _ => hterm k, prod_const, card_univ, Fintype.card_fin]
  have hinj : Function.Injective (alternating (M := M)) := fun a b e => by
    have h0 := congrFun e 0
    rwa [alternating, alternating, parity_zero, add_zero, add_zero] at h0
  calc star (valenceBondState M 0) ⬝ᵥ valenceBondState M 1
      = ∑ σ ∈ univ.image (alternating (M := M)),
          conj (valenceBondState M 0 σ) * valenceBondState M 1 σ := by
        refine (sum_subset (subset_univ _) fun σ _ hσ => ?_).symm
        by_contra h
        obtain ⟨h0, h1⟩ := mul_ne_zero_iff.1 h
        exact hσ (mem_image.2 ⟨σ 0, mem_univ _,
          (eq_alternating (star_ne_zero.1 h0) h1).symm⟩)
    _ = 2 * (-2⁻¹) ^ M := by
        rw [sum_image fun a _ b _ h => hinj h]
        simp only [halt, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

/-- **The two states are linearly independent** for `N ≥ 4`. -/
theorem linearIndependent_valenceBondState (hM : 2 ≤ M) :
    LinearIndependent ℂ ![valenceBondState M 0, valenceBondState M 1] := by
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  set o : ℂ := 2 * (-2⁻¹) ^ M with ho
  have h01 := dotProduct_valenceBondState_zero_one (M := M)
  have h10 : star (valenceBondState M 1) ⬝ᵥ valenceBondState M 0 = conj o := by
    rw [ho, ← h01, ← star_def, ← star_dotProduct]
  have e0 := congrArg (star (valenceBondState M 0) ⬝ᵥ ·) h
  have e1 := congrArg (star (valenceBondState M 1) ⬝ᵥ ·) h
  simp only [dotProduct_add, dotProduct_smul, dotProduct_zero, smul_eq_mul,
    dotProduct_valenceBondState_self, h01, h10, mul_one, ← ho] at e0 e1
  have hlt : ‖o‖ < 1 := by
    have hpow : (2⁻¹ : ℝ) ^ M ≤ 2⁻¹ ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hM
    rw [ho, norm_mul, norm_pow, norm_neg, norm_inv, RCLike.norm_ofNat]
    linarith
  have hne : 1 - o * conj o ≠ 0 := by
    rw [mul_conj, normSq_eq_norm_sq, ← ofReal_one, ← ofReal_sub, ofReal_ne_zero]
    have := pow_lt_one₀ (norm_nonneg o) hlt two_ne_zero
    linarith
  have ha : a * (1 - o * conj o) = 0 := by linear_combination e0 - o * e1
  have ha0 := (mul_eq_zero.1 ha).resolve_right hne
  exact ⟨ha0, by rwa [ha0, zero_mul, zero_add] at e1⟩

/-! ### The correlations -/

/-- **On a bond `⟨S_i · S_j⟩ = -3/4`.** -/
theorem expectation_spinDot_bond (s : ZMod (2 * M)) (k : Fin M) :
    star (valenceBondState M s) ⬝ᵥ
        spinDot 1 (bondSite s (k, 0)) (bondSite s (k, 1)) *ᵥ valenceBondState M s
      = -(3 / 4) := by
  have h : bondSite s (k, 0) ≠ bondSite s (k, 1) := fun e =>
    zero_ne_one (Prod.ext_iff.1 ((bondSite_bijective s).1 e)).2
  rw [spinDot_one_eq_spinSwap h, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
    spinSwap_mulVec_valenceBondState, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    dotProduct_neg, dotProduct_valenceBondState_self]
  norm_num

/-- **All other spins are uncorrelated**: `⟨S_i · S_j⟩ = 0` if `i` and `j` belong to different
bonds. -/
theorem expectation_spinDot_of_not_bond (s : ZMod (2 * M)) {k l : Fin M}
    (hkl : k ≠ l) (t u : Fin 2) :
    star (valenceBondState M s) ⬝ᵥ
        spinDot 1 (bondSite s (k, t)) (bondSite s (l, u)) *ᵥ valenceBondState M s = 0 := by
  set ψ := valenceBondState M s with hψ
  set i := bondSite s (k, t) with hi
  set j := bondSite s (l, u) with hj
  set i' := bondSite s (k, t + 1) with hi'
  have hne : ∀ {x y : Fin M × Fin 2}, x ≠ y → bondSite s x ≠ bondSite s y :=
    fun h e => h ((bondSite_bijective s).1 e)
  have ht : t ≠ t + 1 := (by decide : ∀ x : Fin 2, x ≠ x + 1) t
  have hii' : i ≠ i' := hne fun e => ht (Prod.ext_iff.1 e).2
  have hij : i ≠ j := hne fun e => hkl (Prod.ext_iff.1 e).1
  have hi'j : i' ≠ j := hne fun e => hkl (Prod.ext_iff.1 e).1
  have hanti : spinSwap i i' *ᵥ ψ = -ψ := by
    have h := spinSwap_mulVec_valenceBondState s k
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl
    · exact h
    · rw [hi, hi', spinSwap_comm]
      exact h
  -- `P_ij + P_i'j = 1` on the state
  have hsum : spinSwap i' j *ᵥ ψ + spinSwap i j *ᵥ ψ = ψ := by
    have h := tripleSwap_mulVec_eq_zero_of_antisymm hii' hi'j hij hanti
    rw [tripleSwap, add_mulVec, add_mulVec, hanti, add_assoc, neg_add_eq_zero] at h
    exact h.symm
  -- both expectation values are equal
  have hconj : spinSwap i' j *ᵥ ψ = -(spinSwap i i' *ᵥ (spinSwap i j *ᵥ ψ)) := by
    have h : spinSwap i' j *ᵥ ψ
        = spinSwap i i' *ᵥ (spinSwap i j *ᵥ (spinSwap i i' *ᵥ ψ)) := by
      funext σ
      simp only [spinSwap_mulVec_apply]
      refine congrArg ψ (funext fun z => congrArg σ ?_)
      have e : swap i i' * swap i j * swap i i' = swap i' j := by
        rw [swap_comm i j]
        exact swap_mul_swap_mul_swap hij.symm hi'j.symm
      exact (Perm.congr_fun e z).symm
    rw [h, hanti, mulVec_neg, mulVec_neg]
  have heq : star ψ ⬝ᵥ spinSwap i' j *ᵥ ψ = star ψ ⬝ᵥ spinSwap i j *ᵥ ψ := by
    have hadj : ∀ φ : (ZMod (2 * M) → Fin 2) → ℂ,
        star ψ ⬝ᵥ spinSwap i i' *ᵥ φ = -(star ψ ⬝ᵥ φ) := fun φ => by
      have h : star ψ ᵥ* spinSwap i i' = -star ψ := by
        rw [← (isHermitian_spinSwap i i').eq, ← star_mulVec, hanti, star_neg]
      rw [dotProduct_mulVec, h, neg_dotProduct]
    rw [hconj, dotProduct_neg, hadj, neg_neg]
  have h1 := congrArg (star ψ ⬝ᵥ ·) hsum
  simp only [dotProduct_add, heq] at h1
  rw [hψ, dotProduct_valenceBondState_self, ← hψ, ← two_mul] at h1
  rw [spinDot_one_eq_spinSwap hij, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, hψ, dotProduct_valenceBondState_self,
    ← hψ, smul_eq_mul, smul_eq_mul]
  linear_combination (4⁻¹ : ℂ) * h1

end PhysicsMath.CondensedMatter.ValenceBonds
