module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import PhysicsMath.Mathematics.FermionBilinear

/-!
# Fermion operators and Majorana operators on finitely many sites

The Fock space of spinless fermions on `N` sites has the basis states `|S⟩` of the sets
`S : Finset (Fin N)` of occupied sites; operators are matrices in this basis, and a state vector
is a function `f : Finset (Fin N) → ℂ`. The annihilation operator `c j` empties the site `j` with
the **Jordan–Wigner sign** `(-1)^(number of occupied sites before j)`.

## Physical assumptions
None: this file constructs operators that satisfy the canonical anticommutation relations. That
electrons are described by such operators (Fermi statistics) is the input of the models that use
them.

## Main definitions
- `annihilate j`: the operator `c j`; the creation operator is its conjugate transpose
- `majorana x`: the Majorana operators `a j = c j + (c j)ᴴ` (`x = Sum.inl j`) and
  `b j = i ((c j)ᴴ - c j)` (`x = Sum.inr j`)
- `parity N`: the fermion parity `(-1)^(number of particles)`

## Main results
- `isHermitian_majorana`, `majorana_anticomm`: `γ x γ y + γ y γ x = 2 δ_xy`
- `annihilate_anticomm`, `annihilate_anticomm_create`: the canonical anticommutation relations
  `{c i, c j} = 0`, `{c i, (c j)ᴴ} = δ_ij`; together `isAnticommuting_annihilate`
- `annihilate_mulVec_single`, `conjTranspose_annihilate_mulVec_single`: the operators on basis
  states
- `conjTranspose_annihilate_mul_annihilate`: `c†_j c_j` is the occupation number of `j`
- `majorana_mul_parity`: Majorana operators change the parity

## References
- P. Jordan, E. Wigner, *Über das Paulische Äquivalenzverbot*, Z. Phys. **47**, 631 (1928)
- A. Kitaev, *Unpaired Majorana fermions in quantum wires*, Phys.-Usp. **44**, 131 (2001), §2
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.TopologicalChains

open Matrix Complex

variable {N : ℕ}

/-- The Jordan–Wigner sign `(-1)^(number of occupied sites before j)`. -/
def jwSign (j : Fin N) (S : Finset (Fin N)) : ℂ := (-1) ^ (S.filter (· < j)).card

/-- The set of occupied sites with the occupation of the site `j` changed. -/
def flipSite (j : Fin N) (S : Finset (Fin N)) : Finset (Fin N) :=
  if j ∈ S then S.erase j else insert j S

theorem mem_flipSite (i j : Fin N) (S : Finset (Fin N)) :
    i ∈ flipSite j S ↔ if i = j then j ∉ S else i ∈ S := by
  unfold flipSite
  by_cases hj : j ∈ S <;> by_cases hij : i = j <;> simp [hj, hij]

@[simp] theorem flipSite_flipSite (j : Fin N) (S : Finset (Fin N)) :
    flipSite j (flipSite j S) = S := by
  ext i
  simp only [mem_flipSite]
  split_ifs with h <;> simp_all

theorem flipSite_comm (i j : Fin N) (S : Finset (Fin N)) :
    flipSite i (flipSite j S) = flipSite j (flipSite i S) := by
  ext k
  simp only [mem_flipSite]
  by_cases hij : i = j
  · rw [hij]
  · by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all [eq_comm]

theorem jwSign_mul_self (j : Fin N) (S : Finset (Fin N)) : jwSign j S * jwSign j S = 1 := by
  rw [jwSign, ← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- Changing the occupation of the site `i` reverses the sign of a later site and of no other. -/
theorem jwSign_flipSite (i j : Fin N) (S : Finset (Fin N)) :
    jwSign j (flipSite i S) = (if i < j then -1 else 1) * jwSign j S := by
  unfold jwSign flipSite
  split_ifs with hi hij hij
  · have hm : i ∈ S.filter (· < j) := Finset.mem_filter.mpr ⟨hi, hij⟩
    rw [Finset.filter_erase, ← Finset.card_erase_add_one hm, pow_succ]
    ring
  · rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp [hij]), one_mul]
  · rw [Finset.filter_insert, ite_eq_left hij, Finset.card_insert_of_notMem (by simp [hi]),
      pow_succ]
    ring
  · rw [Finset.filter_insert, ite_eq_right hij, one_mul]

theorem jwSign_ne_zero (j : Fin N) (S : Finset (Fin N)) : jwSign j S ≠ 0 :=
  left_ne_zero_of_mul_eq_one (jwSign_mul_self j S)

@[simp] theorem star_jwSign (j : Fin N) (S : Finset (Fin N)) : star (jwSign j S) = jwSign j S := by
  simp [jwSign]

/-- The sign of a site does not depend on its own occupation. -/
theorem jwSign_flipSite_self (j : Fin N) (S : Finset (Fin N)) :
    jwSign j (flipSite j S) = jwSign j S := by
  rw [jwSign_flipSite, ite_eq_right (lt_irrefl j), one_mul]

theorem jwSign_insert_self (j : Fin N) (S : Finset (Fin N)) :
    jwSign j (insert j S) = jwSign j S := by
  rw [jwSign, jwSign, Finset.filter_insert, ite_eq_right (lt_irrefl j)]

theorem jwSign_erase_self (j : Fin N) (S : Finset (Fin N)) :
    jwSign j (S.erase j) = jwSign j S := by
  rw [jwSign, jwSign, Finset.filter_erase, Finset.erase_eq_of_notMem]
  simp

/-- The **annihilation operator** `c j`. -/
def annihilate (j : Fin N) : Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ :=
  Matrix.of fun S T => if j ∉ S ∧ T = insert j S then jwSign j S else 0

theorem annihilate_mulVec (j : Fin N) (f : Finset (Fin N) → ℂ) (S : Finset (Fin N)) :
    (annihilate j *ᵥ f) S = if j ∈ S then 0 else jwSign j S * f (flipSite j S) := by
  by_cases hj : j ∈ S <;> simp [annihilate, mulVec, dotProduct, flipSite, hj, ite_mul]

theorem conjTranspose_annihilate_mulVec (j : Fin N) (f : Finset (Fin N) → ℂ)
    (S : Finset (Fin N)) :
    ((annihilate j)ᴴ *ᵥ f) S = if j ∈ S then jwSign j S * f (flipSite j S) else 0 := by
  have hentry : ∀ T, (annihilate j)ᴴ S T
      = if T = S.erase j then (if j ∈ S then jwSign j S else 0) else 0 := by
    intro T
    have hiff : (j ∉ T ∧ S = insert j T) ↔ (T = S.erase j ∧ j ∈ S) := by
      constructor
      · rintro ⟨hT, rfl⟩
        exact ⟨(Finset.erase_insert hT).symm, Finset.mem_insert_self _ _⟩
      · rintro ⟨rfl, hS⟩
        exact ⟨Finset.notMem_erase _ _, (Finset.insert_erase hS).symm⟩
    rw [conjTranspose_apply, annihilate, of_apply, apply_ite star, star_zero, star_jwSign]
    by_cases h : j ∉ T ∧ S = insert j T
    · obtain ⟨h1, h2⟩ := hiff.mp h
      rw [ite_eq_left h, ite_eq_left h1, ite_eq_left h2]
      rw [h.2, jwSign_insert_self]
    · rw [ite_eq_right h]
      split_ifs with h1 h2
      · exact absurd (hiff.mpr ⟨h1, h2⟩) h
      · rfl
      · rfl
  simp only [mulVec, dotProduct, hentry, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  split_ifs with hj
  · rw [flipSite, ite_eq_left hj]
  · rfl

/-- The annihilation operator empties an occupied site of a basis state and annihilates the state
if the site is empty. -/
theorem annihilate_mulVec_single (j : Fin N) (S : Finset (Fin N)) :
    annihilate j *ᵥ Pi.single S 1
      = if j ∈ S then jwSign j S • Pi.single (S.erase j) 1 else 0 := by
  funext T
  rw [mulVec_single_one, col_apply, annihilate, of_apply]
  by_cases hS : j ∈ S
  · have h : (j ∉ T ∧ S = insert j T) ↔ T = S.erase j :=
      ⟨fun h => by rw [h.2, Finset.erase_insert h.1],
        fun h => h ▸ ⟨Finset.notMem_erase _ _, (Finset.insert_erase hS).symm⟩⟩
    rw [ite_eq_left hS, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp only [h]
    split_ifs with hT
    · rw [hT, jwSign_erase_self]
    · rfl
  · rw [ite_eq_right hS, Pi.zero_apply, ite_eq_right]
    exact fun h => hS (h.2 ▸ Finset.mem_insert_self _ _)

/-- The creation operator fills an empty site of a basis state and annihilates the state if the
site is occupied. -/
theorem conjTranspose_annihilate_mulVec_single (j : Fin N) (S : Finset (Fin N)) :
    (annihilate j)ᴴ *ᵥ Pi.single S 1
      = if j ∈ S then 0 else jwSign j S • Pi.single (insert j S) 1 := by
  funext T
  rw [mulVec_single_one, col_apply, conjTranspose_apply, annihilate, of_apply, apply_ite star,
    star_zero, star_jwSign]
  by_cases hS : j ∈ S
  · rw [ite_eq_left hS, Pi.zero_apply, ite_eq_right]
    exact fun h => h.1 hS
  · rw [ite_eq_right hS, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp only [hS, not_false_eq_true, true_and]

/-- The entries of the annihilation operator are real. -/
theorem transpose_annihilate (j : Fin N) : (annihilate j)ᵀ = (annihilate j)ᴴ := by
  ext S T
  simp only [transpose_apply, conjTranspose_apply, annihilate, of_apply, apply_ite star,
    star_zero, star_jwSign]

/-- The **number operator** `c†_j c_j` of a site is diagonal in the occupation basis. -/
theorem conjTranspose_annihilate_mul_annihilate (j : Fin N) :
    (annihilate j)ᴴ * annihilate j = diagonal fun S => if j ∈ S then 1 else 0 := by
  refine ext_iff_mulVec.2 fun f => funext fun S => ?_
  rw [← mulVec_mulVec, conjTranspose_annihilate_mulVec, mulVec_diagonal]
  split_ifs with h
  · have h' : j ∉ flipSite j S := by simp [mem_flipSite, h]
    rw [annihilate_mulVec, ite_eq_right h', jwSign_flipSite_self, flipSite_flipSite, ← mul_assoc,
      jwSign_mul_self]
  · rw [zero_mul]

/-- The **Majorana operators**: `a j = c j + (c j)ᴴ` for `x = Sum.inl j` and
`b j = i ((c j)ᴴ - c j)` for `x = Sum.inr j`. -/
noncomputable def majorana : Fin N ⊕ Fin N → Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ
  | Sum.inl j => annihilate j + (annihilate j)ᴴ
  | Sum.inr j => I • ((annihilate j)ᴴ - annihilate j)

/-- The site of a Majorana operator. -/
def majoranaSite : Fin N ⊕ Fin N → Fin N := Sum.elim id id

/-- The phase with which a Majorana operator acts on a basis state. -/
noncomputable def majoranaPhase : Fin N ⊕ Fin N → Finset (Fin N) → ℂ
  | Sum.inl j, S => jwSign j S
  | Sum.inr j, S => jwSign j S * (if j ∈ S then I else -I)

/-- A Majorana operator changes the occupation of its site and multiplies by a phase. -/
theorem majorana_mulVec (x : Fin N ⊕ Fin N) (f : Finset (Fin N) → ℂ) (S : Finset (Fin N)) :
    (majorana x *ᵥ f) S = majoranaPhase x S * f (flipSite (majoranaSite x) S) := by
  rcases x with j | j
  · simp only [majorana, majoranaPhase, majoranaSite, Sum.elim_inl, id, add_mulVec, Pi.add_apply,
      annihilate_mulVec, conjTranspose_annihilate_mulVec]
    split_ifs <;> ring
  · simp only [majorana, majoranaPhase, majoranaSite, Sum.elim_inr, id, smul_mulVec,
      sub_mulVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, annihilate_mulVec,
      conjTranspose_annihilate_mulVec]
    split_ifs <;> ring

/-- The Majorana operators are Hermitian. -/
theorem isHermitian_majorana (x : Fin N ⊕ Fin N) : Matrix.IsHermitian (majorana x) := by
  rcases x with j | j
  · exact isHermitian_add_transpose_self _
  · unfold Matrix.IsHermitian majorana
    rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, Complex.star_def,
      conj_I, neg_smul, ← smul_neg, neg_sub]

private theorem phase_anticomm (x y : Fin N ⊕ Fin N) (S : Finset (Fin N)) :
    majoranaPhase x S * majoranaPhase y (flipSite (majoranaSite x) S)
      + majoranaPhase y S * majoranaPhase x (flipSite (majoranaSite y) S)
      = if x = y then 2 else 0 := by
  have hself : ∀ j : Fin N, jwSign j (flipSite j S) = jwSign j S := fun j =>
    jwSign_flipSite_self j S
  have hmem : ∀ j : Fin N, (j ∈ flipSite j S) = (j ∉ S) := fun j => by
    simp [mem_flipSite]
  have hne : ∀ i j : Fin N, i ≠ j → (j ∈ flipSite i S) = (j ∈ S) := fun i j h => by
    simp [mem_flipSite, h.symm]
  have hsign : ∀ i j : Fin N, i ≠ j →
      (if i < j then (-1 : ℂ) else 1) + (if j < i then -1 else 1) = 0 := by
    intro i j h
    rcases lt_or_gt_of_ne h with h | h
    · rw [ite_eq_left h, ite_eq_right h.not_gt, neg_add_cancel]
    · rw [ite_eq_right h.not_gt, ite_eq_left h, add_neg_cancel]
  rcases x with i | i <;> rcases y with j | j <;>
    simp only [majoranaPhase, majoranaSite, Sum.elim_inl, Sum.elim_inr, id, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq, ite_false]
  · by_cases h : i = j
    · subst h
      rw [ite_eq_left rfl, hself]
      linear_combination 2 * jwSign_mul_self i S
    · rw [ite_eq_right h, jwSign_flipSite, jwSign_flipSite]
      linear_combination jwSign i S * jwSign j S * hsign i j h
  · by_cases h : i = j
    · subst h
      simp only [hself, hmem]
      split_ifs <;> ring
    · simp only [jwSign_flipSite i j, jwSign_flipSite j i, hne _ _ h]
      linear_combination jwSign i S * jwSign j S * (if j ∈ S then I else -I) * hsign i j h
  · by_cases h : i = j
    · subst h
      simp only [hself, hmem]
      split_ifs <;> ring
    · simp only [jwSign_flipSite i j, jwSign_flipSite j i, hne _ _ (Ne.symm h)]
      linear_combination jwSign i S * jwSign j S * (if i ∈ S then I else -I) * hsign i j h
  · by_cases h : i = j
    · subst h
      rw [ite_eq_left rfl]
      simp only [hself, hmem]
      split_ifs <;> linear_combination 2 * jwSign_mul_self i S
          - 2 * jwSign i S * jwSign i S * I_mul_I
    · rw [ite_eq_right h]
      simp only [jwSign_flipSite i j, jwSign_flipSite j i, hne _ _ h, hne _ _ (Ne.symm h)]
      linear_combination jwSign i S * jwSign j S * (if i ∈ S then I else -I)
        * (if j ∈ S then I else -I) * hsign i j h

/-- **The Majorana anticommutation relations** `γ x γ y + γ y γ x = 2 δ_xy`. -/
theorem majorana_anticomm (x y : Fin N ⊕ Fin N) :
    majorana x * majorana y + majorana y * majorana x = if x = y then 2 else 0 := by
  refine Matrix.toLin'.injective (LinearMap.ext fun f => funext fun S => ?_)
  have h := phase_anticomm x y S
  simp only [toLin'_apply', mulVecLin_apply, add_mulVec, Pi.add_apply, ← mulVec_mulVec,
    majorana_mulVec]
  have hrhs : ((if x = y then 2 else 0 : Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ) *ᵥ f) S
      = (if x = y then 2 else 0) * f S := by
    split_ifs
    · rw [ofNat_mulVec]; rfl
    · simp
  rw [hrhs, ← h]
  by_cases hxy : majoranaSite x = majoranaSite y
  · rw [hxy, flipSite_flipSite]
    ring
  · have hne : x ≠ y := fun e => hxy (congrArg majoranaSite e)
    rw [ite_eq_right hne] at h
    rw [h, zero_mul, flipSite_comm (majoranaSite y)]
    linear_combination f (flipSite (majoranaSite x) (flipSite (majoranaSite y) S)) * h

/-- A Majorana operator squares to one. -/
theorem majorana_mul_self (x : Fin N ⊕ Fin N) : majorana x * majorana x = 1 := by
  have h := majorana_anticomm x x
  rw [ite_eq_left rfl, ← two_smul ℂ] at h
  have h2 : (2 : Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ) = (2 : ℂ) • 1 := by
    rw [two_smul, one_add_one_eq_two]
  rw [h2] at h
  exact smul_right_injective _ two_ne_zero h

/-- The annihilation and creation operators in terms of the Majorana operators. -/
theorem annihilate_eq_majorana (j : Fin N) :
    annihilate j = (1 / 2 : ℂ) • (majorana (Sum.inl j) + I • majorana (Sum.inr j)) := by
  rw [majorana, majorana, smul_smul, I_mul_I]
  module

theorem conjTranspose_annihilate_eq_majorana (j : Fin N) :
    (annihilate j)ᴴ = (1 / 2 : ℂ) • (majorana (Sum.inl j) - I • majorana (Sum.inr j)) := by
  rw [majorana, majorana, smul_smul, I_mul_I]
  module

/-- **Canonical anticommutation relation** `{c i, c j} = 0`. -/
theorem annihilate_anticomm (i j : Fin N) :
    annihilate i * annihilate j + annihilate j * annihilate i = 0 := by
  have key : annihilate i * annihilate j + annihilate j * annihilate i
      = (1 / 4 : ℂ) • (majorana (Sum.inl i) * majorana (Sum.inl j)
          + majorana (Sum.inl j) * majorana (Sum.inl i))
        + (I / 4) • (majorana (Sum.inl i) * majorana (Sum.inr j)
          + majorana (Sum.inr j) * majorana (Sum.inl i))
        + (I / 4) • (majorana (Sum.inl j) * majorana (Sum.inr i)
          + majorana (Sum.inr i) * majorana (Sum.inl j))
        + (I * I / 4) • (majorana (Sum.inr i) * majorana (Sum.inr j)
          + majorana (Sum.inr j) * majorana (Sum.inr i)) := by
    rw [annihilate_eq_majorana i, annihilate_eq_majorana j]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, add_mul, mul_add, smul_add]
    module
  rw [key]
  simp only [majorana_anticomm, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_false, smul_zero,
    add_zero, I_mul_I]
  by_cases h : i = j
  · rw [ite_eq_left h]
    module
  · rw [ite_eq_right h, smul_zero, smul_zero, add_zero]

/-- **Canonical anticommutation relation** `{c i, (c j)ᴴ} = δ_ij`. -/
theorem annihilate_anticomm_create (i j : Fin N) :
    annihilate i * (annihilate j)ᴴ + (annihilate j)ᴴ * annihilate i = if i = j then 1 else 0 := by
  have key : annihilate i * (annihilate j)ᴴ + (annihilate j)ᴴ * annihilate i
      = (1 / 4 : ℂ) • (majorana (Sum.inl i) * majorana (Sum.inl j)
          + majorana (Sum.inl j) * majorana (Sum.inl i))
        + (-I / 4) • (majorana (Sum.inl i) * majorana (Sum.inr j)
          + majorana (Sum.inr j) * majorana (Sum.inl i))
        + (I / 4) • (majorana (Sum.inl j) * majorana (Sum.inr i)
          + majorana (Sum.inr i) * majorana (Sum.inl j))
        + (-(I * I) / 4) • (majorana (Sum.inr i) * majorana (Sum.inr j)
          + majorana (Sum.inr j) * majorana (Sum.inr i)) := by
    rw [annihilate_eq_majorana i, conjTranspose_annihilate_eq_majorana j]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, add_mul, mul_add, sub_mul, mul_sub,
      smul_add, smul_sub]
    module
  rw [key]
  simp only [majorana_anticomm, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_false, smul_zero,
    add_zero, I_mul_I]
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h]
    have h2 : (2 : Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ) = (2 : ℂ) • 1 := by
      rw [two_smul, one_add_one_eq_two]
    rw [h2]
    module
  · rw [ite_eq_right h, ite_eq_right h, smul_zero, smul_zero, add_zero]

/-- The annihilation operators satisfy the canonical anticommutation relations. -/
theorem isAnticommuting_annihilate : Mathematics.IsAnticommuting (annihilate (N := N)) where
  anticomm := annihilate_anticomm
  anticomm_create := annihilate_anticomm_create

/-- The **fermion parity** `(-1)^(number of particles)`. -/
def parity (N : ℕ) : Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ :=
  diagonal fun S => (-1) ^ S.card

theorem parity_mulVec (f : Finset (Fin N) → ℂ) (S : Finset (Fin N)) :
    (parity N *ᵥ f) S = (-1) ^ S.card * f S := mulVec_diagonal _ _ _

theorem parity_mul_self (N : ℕ) : parity N * parity N = 1 := by
  rw [parity, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext S
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- **A Majorana operator changes the parity**: `γ P = -P γ`. -/
theorem majorana_mul_parity (x : Fin N ⊕ Fin N) :
    majorana x * parity N = -(parity N * majorana x) := by
  refine Matrix.toLin'.injective (LinearMap.ext fun f => funext fun S => ?_)
  have hcard : ∀ j : Fin N, ((-1 : ℂ)) ^ (flipSite j S).card = -(-1) ^ S.card := by
    intro j
    unfold flipSite
    split_ifs with h
    · rw [← Finset.card_erase_add_one h, pow_succ]
      ring
    · rw [Finset.card_insert_of_notMem h, pow_succ]
      ring
  simp only [toLin'_apply', mulVecLin_apply, neg_mulVec, Pi.neg_apply, ← mulVec_mulVec,
    majorana_mulVec, parity_mulVec, hcard]
  ring

end PhysicsMath.CondensedMatter.TopologicalChains
