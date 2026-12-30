module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PhysicsMath.CondensedMatter.Electrons.Graphene

/-!
# More sites on one sublattice: flat bands at zero energy

Electrons hop only between the sites of a set `A` and those of a set `B`,
`H = [[0, T], [T†, 0]]`. If `A` has more sites than `B`, the states on `A` with `T†ψ = 0` have
energy zero, and there are at least `|A| - |B|` independent ones, whatever the hopping amplitudes
are (Sutherland, Lieb). For a crystal this is a band of energy zero for every momentum.

In the dice lattice a site of coordination six (the hub) is joined to two sites of coordination
three: for each momentum `T† = (f̄, f̄')` and the three energies are `0, ±√(|f|² + |f'|²)`.

## Physical assumptions
Non-interacting electrons, one orbital per site, hopping only between the two sublattices and no
on-site energies. The hopping matrix is an input.

## Main definitions
- `sublatticeHamiltonian T`
- `zeroStatesA`, `zeroStatesB`: the states of energy zero on one sublattice
- `diceHamiltonian`, `diceBloch`

## Main results
- `card_sub_card_le_finrank_zeroStatesA`, `..B`: at least `|A| - |B|` states of energy zero on
  the larger sublattice
- `abs_card_sub_card_le_finrank_ker`
- `charpoly_diceHamiltonian`: the bands `0, ±√(|f|² + |f'|²)`
- `exists_dice_zeroState`: **the dice lattice has a flat band**

## Not covered
Interactions (Lieb's theorem on the spin of the ground state), hopping within a sublattice.

## References
- B. Sutherland, *Localization of electronic wave functions due to local topology*, Phys. Rev. B
  **34**, 5208 (1986)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.BandGeometry

open Matrix Complex Polynomial
open PhysicsMath.CondensedMatter.Electrons
open scoped ComplexConjugate

variable {A B : Type*} [Fintype A] [Fintype B]

/-- The hopping Hamiltonian of two sublattices: `T a b` is the amplitude to hop from the site `b`
of the second to the site `a` of the first. -/
def sublatticeHamiltonian (T : Matrix A B ℂ) : Matrix (A ⊕ B) (A ⊕ B) ℂ :=
  fromBlocks 0 T Tᴴ 0

omit [Fintype A] [Fintype B] in
theorem isHermitian_sublatticeHamiltonian (T : Matrix A B ℂ) :
    (sublatticeHamiltonian T).IsHermitian :=
  IsHermitian.fromBlocks isHermitian_zero rfl isHermitian_zero

/-- The states of energy zero that vanish on the sublattice `B`. -/
def zeroStatesA (T : Matrix A B ℂ) : Submodule ℂ (A ⊕ B → ℂ) :=
  LinearMap.ker (sublatticeHamiltonian T).mulVecLin ⊓
    LinearMap.ker (LinearMap.funLeft ℂ ℂ (Sum.inr : B → A ⊕ B))

/-- The states of energy zero that vanish on the sublattice `A`. -/
def zeroStatesB (T : Matrix A B ℂ) : Submodule ℂ (A ⊕ B → ℂ) :=
  LinearMap.ker (sublatticeHamiltonian T).mulVecLin ⊓
    LinearMap.ker (LinearMap.funLeft ℂ ℂ (Sum.inl : A → A ⊕ B))

theorem mem_zeroStatesA {T : Matrix A B ℂ} {ψ : A ⊕ B → ℂ} :
    ψ ∈ zeroStatesA T ↔ sublatticeHamiltonian T *ᵥ ψ = 0 ∧ ∀ b, ψ (Sum.inr b) = 0 := by
  simp only [zeroStatesA, Submodule.mem_inf, LinearMap.mem_ker, mulVecLin_apply,
    funext_iff (f := LinearMap.funLeft ℂ ℂ _ ψ), LinearMap.funLeft_apply, Pi.zero_apply]

theorem mem_zeroStatesB {T : Matrix A B ℂ} {ψ : A ⊕ B → ℂ} :
    ψ ∈ zeroStatesB T ↔ sublatticeHamiltonian T *ᵥ ψ = 0 ∧ ∀ a, ψ (Sum.inl a) = 0 := by
  simp only [zeroStatesB, Submodule.mem_inf, LinearMap.mem_ker, mulVecLin_apply,
    funext_iff (f := LinearMap.funLeft ℂ ℂ _ ψ), LinearMap.funLeft_apply, Pi.zero_apply]

private theorem card_le_finrank_ker_add {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) :
    Fintype.card n ≤ Module.finrank ℂ (LinearMap.ker M.mulVecLin) + Fintype.card m := by
  have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_pi] at h
  have : Module.finrank ℂ (LinearMap.range M.mulVecLin) ≤ Fintype.card m :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_pi ℂ)
  omega

/-- **At least `|A| - |B|` states of energy zero live on the sublattice `A`.** -/
theorem card_sub_card_le_finrank_zeroStatesA (T : Matrix A B ℂ) :
    Fintype.card A - Fintype.card B ≤ Module.finrank ℂ (zeroStatesA T) := by
  classical
  let f : LinearMap.ker (Tᴴ).mulVecLin →ₗ[ℂ] zeroStatesA T :=
    { toFun := fun a => ⟨Sum.elim a.1 0, mem_zeroStatesA.2 ⟨by
        have h : Tᴴ *ᵥ a.1 = 0 := a.2
        rw [sublatticeHamiltonian, fromBlocks_mulVec]
        simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, zero_mulVec, add_zero, h]
        exact Sum.elim_zero_zero, fun _ => rfl⟩⟩
      map_add' := fun x y => Subtype.ext (by ext (i | i) <;> simp)
      map_smul' := fun c x => Subtype.ext (by ext (i | i) <;> simp) }
  have hf : Function.Injective f := fun x y h => Subtype.ext <| funext fun a =>
    congrFun (congrArg Subtype.val h) (Sum.inl a)
  have h := LinearMap.finrank_le_finrank_of_injective hf
  have := card_le_finrank_ker_add Tᴴ
  omega

/-- **At least `|B| - |A|` states of energy zero live on the sublattice `B`.** -/
theorem card_sub_card_le_finrank_zeroStatesB (T : Matrix A B ℂ) :
    Fintype.card B - Fintype.card A ≤ Module.finrank ℂ (zeroStatesB T) := by
  classical
  let f : LinearMap.ker T.mulVecLin →ₗ[ℂ] zeroStatesB T :=
    { toFun := fun b => ⟨Sum.elim 0 b.1, mem_zeroStatesB.2 ⟨by
        have h : T *ᵥ b.1 = 0 := b.2
        rw [sublatticeHamiltonian, fromBlocks_mulVec]
        simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, zero_mulVec, add_zero, h]
        exact Sum.elim_zero_zero, fun _ => rfl⟩⟩
      map_add' := fun x y => Subtype.ext (by ext (i | i) <;> simp)
      map_smul' := fun c x => Subtype.ext (by ext (i | i) <;> simp) }
  have hf : Function.Injective f := fun x y h => Subtype.ext <| funext fun b =>
    congrFun (congrArg Subtype.val h) (Sum.inr b)
  have h := LinearMap.finrank_le_finrank_of_injective hf
  have := card_le_finrank_ker_add T
  omega

/-- **The imbalance of the sublattices forces states of energy zero.** -/
theorem abs_card_sub_card_le_finrank_ker (T : Matrix A B ℂ) :
    |(Fintype.card A : ℤ) - Fintype.card B|
      ≤ Module.finrank ℂ (LinearMap.ker (sublatticeHamiltonian T).mulVecLin) := by
  have a := (card_sub_card_le_finrank_zeroStatesA T).trans
    (Submodule.finrank_mono (inf_le_left : zeroStatesA T ≤ _))
  have b := (card_sub_card_le_finrank_zeroStatesB T).trans
    (Submodule.finrank_mono (inf_le_left : zeroStatesB T ≤ _))
  rw [abs_le]
  omega

/-! ### The dice lattice -/

/-- The Bloch Hamiltonian of a lattice with two rim sites and one hub per cell, in the basis
(rim, rim, hub): `f` and `f'` are the hopping sums from the hub to the two rim sites. -/
noncomputable def diceHamiltonian (f f' : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, f; 0, 0, f'; conj f, conj f', 0]

/-- It is a hopping Hamiltonian between two rim sites and one hub. -/
theorem diceHamiltonian_eq (f f' : ℂ) :
    diceHamiltonian f f' = reindex finSumFinEquiv finSumFinEquiv
      (sublatticeHamiltonian (!![f; f'] : Matrix (Fin 2) (Fin 1) ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The dice lattice with hopping `1`: the two rim sites are the two sites of the honeycomb
lattice and the hub lies at the centre of a hexagon, so the two hopping sums are complex
conjugates of each other. -/
noncomputable def diceBloch (θ₁ θ₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  diceHamiltonian (structureFactor θ₁ θ₂) (conj (structureFactor θ₁ θ₂))

/-- **The bands**: `0` and `±√(|f|² + |f'|²)`. -/
theorem charpoly_diceHamiltonian (f f' : ℂ) :
    (diceHamiltonian f f').charpoly
      = X * (X - C (√(‖f‖ ^ 2 + ‖f'‖ ^ 2) : ℂ)) * (X + C (√(‖f‖ ^ 2 + ‖f'‖ ^ 2) : ℂ)) := by
  have h : (√(‖f‖ ^ 2 + ‖f'‖ ^ 2) : ℂ) ^ 2 = f * conj f + f' * conj f' := by
    rw [← ofReal_pow, Real.sq_sqrt (by positivity), mul_conj', mul_conj']
    push_cast
    ring
  have hC := congrArg C h
  rw [map_pow, map_add, map_mul, map_mul] at hC
  rw [charpoly, det_fin_three]
  simp only [diceHamiltonian, charmatrix_apply, diagonal_apply, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val, empty_val', cons_val_fin_one, Fin.reduceEq, ite_true, ite_false,
    map_zero, sub_zero, zero_sub]
  linear_combination X * hC

/-- **The flat band of the dice lattice**: for every momentum there is a state of energy zero
that vanishes on the hub. -/
theorem exists_dice_zeroState (f f' : ℂ) :
    ∃ ψ : Fin 3 → ℂ, ψ ≠ 0 ∧ ψ 2 = 0 ∧ diceHamiltonian f f' *ᵥ ψ = 0 := by
  have key : ∀ x y : ℂ, conj f * x + conj f' * y = 0 →
      diceHamiltonian f f' *ᵥ ![x, y, 0] = 0 := fun x y h => by
    ext i
    fin_cases i <;> simp [diceHamiltonian, mulVec, dotProduct, Fin.sum_univ_three, h]
  by_cases hf : f = 0
  · refine ⟨![1, 0, 0], fun h => ?_, rfl, key 1 0 (by simp [hf])⟩
    exact one_ne_zero (congrFun h 0)
  · refine ⟨![conj f', -conj f, 0], fun h => ?_, rfl, key _ _ (by ring)⟩
    have := congrFun h 1
    exact hf (by simpa using this)

end PhysicsMath.CondensedMatter.BandGeometry
