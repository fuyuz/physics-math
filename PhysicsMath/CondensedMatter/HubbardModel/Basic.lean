module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import PhysicsMath.CondensedMatter.TopologicalChains.Fermions
public import PhysicsMath.Mathematics.FermionBilinear
public import PhysicsMath.Mathematics.SectorMinimum

/-!
# The Hubbard model

Electrons on `N` sites hop from site to site and repel each other when two of them are at the same
site:

`H = -∑_{x,y,σ} t_xy c†_{xσ} c_{yσ} + U ∑_x n_{x↑} n_{x↓}`,

with a real symmetric matrix `t` of hopping amplitudes and the interaction energy `U`. The two
spin states `σ = 0, 1` are `↑` and `↓`. The mode `(x, σ)` is number `2x + σ` of the spinless
fermions of `TopologicalChains/Fermions.lean`; the basis states are the sets of occupied modes.

## Physical assumptions
- Electrons are fermions: their operators satisfy the canonical anticommutation relations.
- The Hamiltonian `H` is an input that describes the system (one orbital per site, hopping, and an
  interaction only at the same site); it is not derived and it is not a law.

## Main definitions
- `electron p`: the annihilation operator `c_{xσ}` of the mode `p = (x, σ)`
- `kinetic t`, `interaction N`, `hubbard t U`
- `spinSet S σ`: the sites of the spin-`σ` electrons in the basis state `S`
- `doubleCount S`: the number of doubly occupied sites
- `pairedSet A`: the basis state with the sites of `A` doubly occupied and the others empty

## Main results
- `isAnticommuting_electron`: the canonical anticommutation relations
- `interaction_eq_diagonal`: the interaction counts the doubly occupied sites
- `kinetic_apply_ne_zero`: hopping conserves the number of electrons of each spin
- `isHermitian_hubbard`

## Not covered
More than one orbital per site, interactions between different sites, a magnetic field, and the
thermodynamic limit.

## References
- J. Hubbard, Proc. R. Soc. Lond. A **276**, 238 (1963)
-/

@[expose] public section

open Matrix Finset
open scoped Kronecker

namespace PhysicsMath.CondensedMatter.HubbardModel

open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.Mathematics

variable {N : ℕ}

/-- A basis state: the set of the occupied modes `2x + σ`. -/
abbrev ModeSet (N : ℕ) := Finset (Fin (N * 2))

/-- The operators of the Fock space of `N` sites. -/
abbrev HubbardOp (N : ℕ) := Matrix (ModeSet N) (ModeSet N) ℂ

/-- The number `2x + σ` of the mode `(x, σ)`. -/
abbrev mode (p : Fin N × Fin 2) : Fin (N * 2) := finProdFinEquiv p

/-- The annihilation operator `c_{xσ}`. -/
def electron (p : Fin N × Fin 2) : HubbardOp N := annihilate (mode p)

/-- **The canonical anticommutation relations** of the electrons. -/
theorem isAnticommuting_electron : IsAnticommuting (electron (N := N)) where
  anticomm _ _ := annihilate_anticomm _ _
  anticomm_create p q := by
    rw [electron, electron, annihilate_anticomm_create]
    exact if_congr finProdFinEquiv.injective.eq_iff rfl rfl

/-- The number operator `n_{xσ} = c†_{xσ} c_{xσ}`. -/
def density (p : Fin N × Fin 2) : HubbardOp N := (electron p)ᴴ * electron p

/-! ### Basis states -/

/-- The basis state `|S⟩`. -/
def occupationKet (S : ModeSet N) : ModeSet N → ℂ := Pi.single S 1

theorem occupationKet_ne_zero (S : ModeSet N) : occupationKet S ≠ 0 :=
  Pi.single_ne_zero_iff.2 one_ne_zero

theorem electron_mulVec_apply (p : Fin N × Fin 2) (f : ModeSet N → ℂ) (S : ModeSet N) :
    (electron p *ᵥ f) S
      = if mode p ∈ S then 0 else jwSign (mode p) S * f (insert (mode p) S) := by
  rw [electron, annihilate_mulVec]
  split_ifs with h
  · rfl
  · rw [flipSite, ite_eq_right h]

theorem conjTranspose_electron_mulVec_apply (p : Fin N × Fin 2) (f : ModeSet N → ℂ)
    (S : ModeSet N) :
    ((electron p)ᴴ *ᵥ f) S
      = if mode p ∈ S then jwSign (mode p) S * f (S.erase (mode p)) else 0 := by
  rw [electron, conjTranspose_annihilate_mulVec]
  split_ifs with h
  · rw [flipSite, ite_eq_left h]
  · rfl

/-- Changing the occupation of a mode does not change its own sign. -/
theorem jwSign_insert_self (j : Fin (N * 2)) (S : ModeSet N) :
    jwSign j (insert j S) = jwSign j S := by
  rw [jwSign, jwSign, filter_insert, ite_eq_right (lt_irrefl j)]

theorem jwSign_erase_self (j : Fin (N * 2)) (S : ModeSet N) :
    jwSign j (S.erase j) = jwSign j S := by
  rw [jwSign, jwSign, filter_erase, erase_eq_of_notMem]
  simp

theorem electron_mulVec_ket (p : Fin N × Fin 2) (S : ModeSet N) :
    electron p *ᵥ occupationKet S
      = if mode p ∈ S then jwSign (mode p) S • occupationKet (S.erase (mode p)) else 0 := by
  funext T
  rw [electron_mulVec_apply]
  by_cases hS : mode p ∈ S
  · rw [ite_eq_left hS, Pi.smul_apply, smul_eq_mul, occupationKet, occupationKet, Pi.single_apply,
      Pi.single_apply]
    by_cases hT : mode p ∈ T
    · have hne : T ≠ S.erase (mode p) := fun h => notMem_erase (mode p) S (h ▸ hT)
      rw [ite_eq_left hT, ite_eq_right hne, mul_zero]
    have hiff : insert (mode p) T = S ↔ T = S.erase (mode p) :=
      ⟨fun h => h ▸ (erase_insert hT).symm, fun h => h ▸ insert_erase hS⟩
    rw [ite_eq_right hT]
    by_cases h : T = S.erase (mode p)
    · rw [ite_eq_left (hiff.2 h), ite_eq_left h, h, jwSign_erase_self]
    · rw [ite_eq_right (mt hiff.1 h), ite_eq_right h, mul_zero, mul_zero]
  · rw [ite_eq_right hS, Pi.zero_apply]
    split_ifs
    · rfl
    · rw [occupationKet, Pi.single_apply, ite_eq_right fun h => ?_, mul_zero]
      exact hS (h ▸ mem_insert_self _ _)

theorem conjTranspose_electron_mulVec_ket (p : Fin N × Fin 2) (S : ModeSet N) :
    (electron p)ᴴ *ᵥ occupationKet S
      = if mode p ∈ S then 0
        else jwSign (mode p) S • occupationKet (insert (mode p) S) := by
  funext T
  rw [conjTranspose_electron_mulVec_apply]
  by_cases hS : mode p ∈ S
  · rw [ite_eq_left hS, Pi.zero_apply]
    split_ifs
    · rw [occupationKet, Pi.single_apply, ite_eq_right fun h => ?_, mul_zero]
      exact notMem_erase (mode p) T (h ▸ hS)
    · rfl
  · rw [ite_eq_right hS, Pi.smul_apply, smul_eq_mul, occupationKet, occupationKet,
      Pi.single_apply, Pi.single_apply]
    by_cases hT : mode p ∈ T
    · have hiff : T.erase (mode p) = S ↔ T = insert (mode p) S :=
        ⟨fun h => h ▸ (insert_erase hT).symm, fun h => h ▸ erase_insert hS⟩
      rw [ite_eq_left hT]
      by_cases h : T = insert (mode p) S
      · rw [ite_eq_left (hiff.2 h), ite_eq_left h, h, jwSign_insert_self]
      · rw [ite_eq_right (mt hiff.1 h), ite_eq_right h, mul_zero, mul_zero]
    · rw [ite_eq_right hT, ite_eq_right fun h => ?_, mul_zero]
      exact hT (h ▸ mem_insert_self _ _)

/-- `n_{xσ}` is diagonal: it is `1` if the mode is occupied. -/
theorem density_eq_diagonal (p : Fin N × Fin 2) :
    density p = diagonal fun S : ModeSet N => if mode p ∈ S then 1 else 0 := by
  refine ext_iff_mulVec.2 fun f => funext fun S => ?_
  rw [density, ← mulVec_mulVec, conjTranspose_electron_mulVec_apply, mulVec_diagonal]
  split_ifs with h
  · rw [electron_mulVec_apply, ite_eq_right (notMem_erase _ _), jwSign_erase_self,
      insert_erase h, ← mul_assoc, jwSign_mul_self]
  · rw [zero_mul]

theorem density_mulVec_apply (p : Fin N × Fin 2) (f : ModeSet N → ℂ) (S : ModeSet N) :
    (density p *ᵥ f) S = (if mode p ∈ S then 1 else 0) * f S := by
  rw [density_eq_diagonal, mulVec_diagonal]

/-! ### Occupations -/

/-- The sites of the electrons with the spin `σ` in the basis state `S`. -/
def spinSet (S : ModeSet N) (σ : Fin 2) : Finset (Fin N) := univ.filter fun x => mode (x, σ) ∈ S

@[simp] theorem mem_spinSet {S : ModeSet N} {σ : Fin 2} {x : Fin N} :
    x ∈ spinSet S σ ↔ mode (x, σ) ∈ S := by simp [spinSet]

/-- The number of doubly occupied sites. -/
def doubleCount (S : ModeSet N) : ℕ := (spinSet S 0 ∩ spinSet S 1).card

/-- A sum over the occupied modes, site by site. -/
theorem sum_modeSet {M : Type*} [AddCommMonoid M] (S : ModeSet N) (f : Fin (N * 2) → M) :
    ∑ j ∈ S, f j = ∑ σ, ∑ x ∈ spinSet S σ, f (mode (x, σ)) := by
  have h1 : ∑ j ∈ S, f j = ∑ p : Fin N × Fin 2, if mode p ∈ S then f (mode p) else 0 := by
    rw [Equiv.sum_comp finProdFinEquiv fun j => if j ∈ S then f j else 0, sum_ite_mem,
      univ_inter]
  rw [h1, Fintype.sum_prod_type_right]
  exact sum_congr rfl fun σ _ => by rw [spinSet, sum_filter]

theorem card_eq_card_spinSet (S : ModeSet N) :
    S.card = (spinSet S 0).card + (spinSet S 1).card := by
  simp only [card_eq_sum_ones]
  rw [sum_modeSet S, Fin.sum_univ_two]

/-! ### Doubly occupied basis states -/

/-- The basis state in which the sites of `A` are doubly occupied and the others empty. -/
def pairedSet (A : Finset (Fin N)) : ModeSet N :=
  univ.filter fun j => (finProdFinEquiv.symm j).1 ∈ A

@[simp] theorem mode_mem_pairedSet (p : Fin N × Fin 2) (A : Finset (Fin N)) :
    mode p ∈ pairedSet A ↔ p.1 ∈ A := by
  rw [pairedSet, mem_filter, mode, Equiv.symm_apply_apply]
  exact and_iff_right (mem_univ _)

theorem spinSet_pairedSet (A : Finset (Fin N)) (σ : Fin 2) : spinSet (pairedSet A) σ = A := by
  ext x
  rw [mem_spinSet, mode_mem_pairedSet]

theorem pairedSet_injective : Function.Injective (pairedSet (N := N)) := fun A B h => by
  rw [← spinSet_pairedSet A 0, h, spinSet_pairedSet]

/-! ### The Hamiltonian -/

/-- The coefficients `-t_xy δ_στ` of the hopping term. -/
def hoppingMatrix (t : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ :=
  (-t.map Complex.ofReal) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- The **hopping term** `-∑ t_xy c†_{xσ} c_{yσ}`. -/
def kinetic (t : Matrix (Fin N) (Fin N) ℝ) : HubbardOp N := dGamma electron (hoppingMatrix t)

/-- The **interaction** `∑_x n_{x↑} n_{x↓}`. -/
def interaction (N : ℕ) : HubbardOp N := ∑ x, density (x, 0) * density (x, 1)

/-- The **Hubbard Hamiltonian**. -/
def hubbard (t : Matrix (Fin N) (Fin N) ℝ) (U : ℝ) : HubbardOp N :=
  kinetic t + (U : ℂ) • interaction N

theorem kinetic_eq_sum (t : Matrix (Fin N) (Fin N) ℝ) :
    kinetic t = -∑ x, ∑ y, ∑ σ, (t x y : ℂ) • ((electron (x, σ))ᴴ * electron (y, σ)) := by
  have h : ∀ (x : Fin N) (σ : Fin 2),
      ∑ q : Fin N × Fin 2, hoppingMatrix t (x, σ) q • ((electron (x, σ))ᴴ * electron q)
        = -∑ y, (t x y : ℂ) • ((electron (x, σ))ᴴ * electron (y, σ)) := by
    intro x σ
    rw [Fintype.sum_prod_type, ← sum_neg_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_eq_single σ]
    · simp [hoppingMatrix, neg_smul]
    · intro τ _ hτ
      simp [hoppingMatrix, Ne.symm hτ]
    · simp
  rw [kinetic, dGamma, Fintype.sum_prod_type]
  simp only [h, sum_neg_distrib, neg_inj]
  exact sum_congr rfl fun x _ => sum_comm

/-- The interaction counts the doubly occupied sites. -/
theorem interaction_eq_diagonal (N : ℕ) :
    interaction N = diagonal fun S : ModeSet N => (doubleCount S : ℂ) := by
  ext S T
  simp only [interaction, density_eq_diagonal, diagonal_mul_diagonal, Matrix.sum_apply,
    diagonal_apply]
  split_ifs with h
  · have hx : ∀ x : Fin N, ((if mode (x, 0) ∈ S then 1 else 0 : ℂ)
        * if mode (x, 1) ∈ S then 1 else 0)
        = if x ∈ spinSet S 0 ∩ spinSet S 1 then 1 else 0 := fun x => by
      simp only [mem_inter, mem_spinSet, ite_zero_mul_ite_zero, mul_one]
    simp only [hx, sum_boole, filter_univ_mem, doubleCount]
  · exact sum_const_zero

theorem isHermitian_interaction (N : ℕ) : (interaction N).IsHermitian := by
  rw [interaction_eq_diagonal]
  exact isHermitian_diagonal_of_self_adjoint _ (funext fun S => star_natCast _)

theorem conjTranspose_hoppingMatrix {t : Matrix (Fin N) (Fin N) ℝ} (ht : t.IsSymm) :
    (hoppingMatrix t)ᴴ = hoppingMatrix t := by
  have h : (t.map Complex.ofReal)ᴴ = t.map Complex.ofReal := by
    ext x y
    simp [ht.apply x y]
  rw [hoppingMatrix, conjTranspose_kronecker, conjTranspose_neg, h, conjTranspose_one]

theorem isHermitian_kinetic {t : Matrix (Fin N) (Fin N) ℝ} (ht : t.IsSymm) :
    (kinetic t).IsHermitian := by
  rw [IsHermitian, kinetic, conjTranspose_dGamma, conjTranspose_hoppingMatrix ht]

theorem isHermitian_hubbard {t : Matrix (Fin N) (Fin N) ℝ} (ht : t.IsSymm) (U : ℝ) :
    (hubbard t U).IsHermitian :=
  (isHermitian_kinetic ht).add
    ((isHermitian_interaction N).smul (Complex.conj_ofReal U))

/-! ### Sums over the sites with a given spin matrix -/

/-- `∑_x ∑_{στ} B_στ c†_{xσ} c_{xτ}`. -/
def spinBilinear (B : Matrix (Fin 2) (Fin 2) ℂ) : HubbardOp N :=
  dGamma electron ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ B)

/-- The number `N_σ` of electrons with the spin `σ`. -/
def spinNumber (σ : Fin 2) : HubbardOp N := ∑ x, density (x, σ)

theorem spinNumber_eq_spinBilinear (σ : Fin 2) :
    (spinNumber σ : HubbardOp N) = spinBilinear (Matrix.single σ σ 1) := by
  rw [spinNumber, spinBilinear, dGamma, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single σ]
  · rw [sum_eq_single (x, σ)]
    · simp [density]
    · intro q _ hq
      rcases q with ⟨y, τ⟩
      by_cases h : x = y
      · have : σ ≠ τ := fun e => hq (by rw [h, e])
        simp [h, this]
      · simp [h]
    · simp
  · intro τ _ hτ
    exact sum_eq_zero fun q _ => by simp [hτ.symm]
  · simp

theorem spinNumber_eq_diagonal (σ : Fin 2) :
    (spinNumber σ : HubbardOp N) = diagonal fun S => ((spinSet S σ).card : ℂ) := by
  ext S T
  simp only [spinNumber, density_eq_diagonal, Matrix.sum_apply, diagonal_apply]
  split_ifs with h
  · rw [sum_boole]
    rfl
  · exact sum_const_zero

theorem commute_hoppingMatrix (t : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (hoppingMatrix t) ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ B) := by
  rw [commute_iff_eq, hoppingMatrix, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

/-- The hopping term does not act on the spin. -/
theorem commute_kinetic_spinBilinear (t : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin 2) (Fin 2) ℂ) : Commute (kinetic t) (spinBilinear B) :=
  isAnticommuting_electron.commute_dGamma (commute_hoppingMatrix t B)

/-- A matrix that commutes with a diagonal one connects only equal diagonal entries. -/
private theorem apply_eq_of_commute_diagonal {M : HubbardOp N} {d : ModeSet N → ℕ}
    (h : Commute M (diagonal fun S => (d S : ℂ))) {S T : ModeSet N} (hM : M S T ≠ 0) :
    d S = d T := by
  have h1 := congrFun (congrFun h.eq S) T
  rw [mul_diagonal, diagonal_mul, mul_comm] at h1
  exact_mod_cast (mul_right_cancel₀ hM h1).symm

/-- **Hopping conserves the number of electrons of each spin.** -/
theorem kinetic_apply_ne_zero {t : Matrix (Fin N) (Fin N) ℝ} {S T : ModeSet N}
    (h : kinetic t S T ≠ 0) (σ : Fin 2) : (spinSet S σ).card = (spinSet T σ).card := by
  refine apply_eq_of_commute_diagonal (d := fun S => (spinSet S σ).card) ?_ h
  rw [← spinNumber_eq_diagonal, spinNumber_eq_spinBilinear]
  exact commute_kinetic_spinBilinear t _

theorem hubbard_apply_ne_zero {t : Matrix (Fin N) (Fin N) ℝ} {U : ℝ} {S T : ModeSet N}
    (h : hubbard t U S T ≠ 0) (σ : Fin 2) : (spinSet S σ).card = (spinSet T σ).card := by
  rcases eq_or_ne S T with rfl | hST
  · rfl
  refine kinetic_apply_ne_zero (t := t) (fun h0 => h ?_) σ
  rw [hubbard, Matrix.add_apply, Matrix.smul_apply, interaction_eq_diagonal,
    diagonal_apply_ne _ hST, smul_zero, add_zero, h0]

/-- The kinetic term conserves the number of electrons. -/
theorem preservesSupport_kinetic (t : Matrix (Fin N) (Fin N) ℝ) (p : ℕ → ℕ → Prop) :
    PreservesSupport (fun S : ModeSet N => p (spinSet S 0).card (spinSet S 1).card)
      (kinetic t) := fun S T hT hS => by
  by_contra h
  dsimp only at hS hT
  rw [kinetic_apply_ne_zero h 0, kinetic_apply_ne_zero h 1] at hS
  exact hS hT

/-- **The Hamiltonian conserves the numbers of electrons**: it preserves every sector that is
described by a condition on `N_↑` and `N_↓`. -/
theorem preservesSupport_hubbard (t : Matrix (Fin N) (Fin N) ℝ) (U : ℝ) (p : ℕ → ℕ → Prop) :
    PreservesSupport (fun S : ModeSet N => p (spinSet S 0).card (spinSet S 1).card)
      (hubbard t U) := fun S T hT hS => by
  by_contra h
  dsimp only at hS hT
  rw [hubbard_apply_ne_zero h 0, hubbard_apply_ne_zero h 1] at hS
  exact hS hT

theorem preservesSupport_hubbard_card (t : Matrix (Fin N) (Fin N) ℝ) (U : ℝ) (p : ℕ → Prop) :
    PreservesSupport (fun S : ModeSet N => p S.card) (hubbard t U) := by
  simpa only [← card_eq_card_spinSet] using preservesSupport_hubbard t U fun a b => p (a + b)

theorem preservesSupport_kinetic_card (t : Matrix (Fin N) (Fin N) ℝ) (p : ℕ → Prop) :
    PreservesSupport (fun S : ModeSet N => p S.card) (kinetic t) := by
  simpa only [← card_eq_card_spinSet] using preservesSupport_kinetic t fun a b => p (a + b)

end PhysicsMath.CondensedMatter.HubbardModel
