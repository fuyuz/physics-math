module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.Complex.Basic

/-!
# Many electrons that repel each other, in a finite basis

`N` electrons whose one-particle states are spanned by a finite set `X` (sites and spins, or any
finite basis). A wave function is a function `ψ : (Fin N → X) → ℂ` that changes its sign when the
arguments of two electrons are exchanged, and the Hamiltonian is

`H = ∑_j h_j + ½ ∑_{i ≠ j} W(x_i, x_j)`

with a Hermitian matrix `h` (kinetic energy and external potential) and a real function `W` (the
repulsion), which is diagonal in the basis `X`.

## Physical assumptions
These are inputs that describe the system, not new laws:
- the states of several electrons are antisymmetric (Pauli's principle);
- the energy is the expectation value of the Hamiltonian `H` above, with one-particle states from
  a finite basis. For a given basis this is the exact model; a finite basis as a description of
  electrons in space is an approximation.

## Main definitions
- `IsAntisymmetric ψ`, `IsState ψ` (antisymmetric and normalized)
- `interaction W`, `hamiltonian h W`, `energy h W ψ`
- `density ψ x`: the expected number of electrons in the basis state `x`
- `addPotential h v`: the Hamiltonian with the additional potential `v`

## Main results
- `IsAntisymmetric.injective_of_ne_zero`: **Pauli's principle**
- `density_nonneg`, `IsState.density_le_one`, `IsState.sum_density`: `0 ≤ ρ ≤ 1`, `∑ ρ = N`
- `energy_addPotential`: `⟨ψ, H_v ψ⟩ = ⟨ψ, H ψ⟩ + ∑_x v(x) ρ_ψ(x)`

## Not covered
Electrons in the continuum, interactions that are not diagonal in the basis.

## References
- P. Hohenberg, W. Kohn, *Inhomogeneous Electron Gas*, Phys. Rev. 136, B864 (1964)
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.ManyElectrons

open Finset Matrix
open scoped ComplexConjugate

variable {N : ℕ} {X : Type*}

/-- The wave function changes its sign when two electrons are exchanged. -/
def IsAntisymmetric (ψ : (Fin N → X) → ℂ) : Prop :=
  ∀ i j, i ≠ j → ∀ c, ψ (c ∘ Equiv.swap i j) = -ψ c

theorem IsAntisymmetric.add {ψ φ : (Fin N → X) → ℂ} (hψ : IsAntisymmetric ψ)
    (hφ : IsAntisymmetric φ) : IsAntisymmetric (ψ + φ) := fun i j h c => by
  rw [Pi.add_apply, Pi.add_apply, hψ i j h, hφ i j h, neg_add]

theorem IsAntisymmetric.smul {ψ : (Fin N → X) → ℂ} (hψ : IsAntisymmetric ψ) (a : ℂ) :
    IsAntisymmetric (a • ψ) := fun i j h c => by
  rw [Pi.smul_apply, Pi.smul_apply, hψ i j h, smul_neg]

/-- **Pauli's principle**: an antisymmetric wave function vanishes if two electrons are in the
same basis state. -/
theorem IsAntisymmetric.injective_of_ne_zero {ψ : (Fin N → X) → ℂ} (hψ : IsAntisymmetric ψ)
    {c : Fin N → X} (hc : ψ c ≠ 0) : Function.Injective c := by
  intro i j hij
  by_contra h
  have hswap : c ∘ Equiv.swap i j = c := by
    funext k
    rw [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, hij]
    · rw [h2, hij]
    · rfl
  have := hψ i j h c
  rw [hswap] at this
  exact hc (self_eq_neg.1 this)

/-- The repulsion `½ ∑_{i ≠ j} W(x_i, x_j)` in the configuration `c`. -/
noncomputable def interaction (W : X → X → ℝ) (c : Fin N → X) : ℝ :=
  (∑ i, ∑ j ∈ univ.erase i, W (c i) (c j)) / 2

/-- The repulsion does not depend on the numbering of the electrons. -/
theorem interaction_comp_perm (W : X → X → ℝ) (c : Fin N → X) (σ : Equiv.Perm (Fin N)) :
    interaction W (c ∘ σ) = interaction W c := by
  have h : ∀ d : Fin N → X, interaction W d
      = (∑ i, ∑ j, if j = i then 0 else W (d i) (d j)) / 2 := fun d => by
    unfold interaction
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [sum_ite, sum_const_zero, zero_add, filter_ne']
  rw [h, h, ← Equiv.sum_comp σ fun i => ∑ j, if j = i then 0 else W (c i) (c j)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp σ fun j => if j = σ i then 0 else W (c (σ i)) (c j)]
  simp only [Function.comp_apply, σ.injective.eq_iff]

variable [Fintype X]

/-- A **state** of `N` electrons: antisymmetric and normalized. -/
structure IsState (ψ : (Fin N → X) → ℂ) : Prop where
  /-- Pauli's principle. -/
  antisymm : IsAntisymmetric ψ
  /-- The total probability is one. -/
  norm_eq : ∑ c, ‖ψ c‖ ^ 2 = 1

/-- The **density**: the expected number of electrons in the basis state `x`. -/
noncomputable def density [DecidableEq X] (ψ : (Fin N → X) → ℂ) (x : X) : ℝ :=
  ∑ c, ‖ψ c‖ ^ 2 * #{j | c j = x}

/-- The one-particle part `∑_j h_j + ½ ∑_{i ≠ j} W(x_i, x_j)` applied to a wave function. -/
noncomputable def hamiltonian [DecidableEq X] (h : Matrix X X ℂ) (W : X → X → ℝ)
    (ψ : (Fin N → X) → ℂ) (c : Fin N → X) : ℂ :=
  ∑ j, ∑ y, h (c j) y * ψ (Function.update c j y) + (interaction W c : ℂ) * ψ c

/-- The expectation value `⟨ψ, H ψ⟩` of the energy. -/
noncomputable def energy [DecidableEq X] (h : Matrix X X ℂ) (W : X → X → ℝ)
    (ψ : (Fin N → X) → ℂ) : ℝ :=
  (∑ c, conj (ψ c) * hamiltonian h W ψ c).re

/-- The one-particle Hamiltonian with the additional potential `v`. -/
noncomputable def addPotential [DecidableEq X] (h : Matrix X X ℂ) (v : X → ℝ) : Matrix X X ℂ :=
  h + diagonal fun x => (v x : ℂ)

variable [DecidableEq X] {h : Matrix X X ℂ} {W : X → X → ℝ} {ψ φ : (Fin N → X) → ℂ}

omit [Fintype X] in
theorem isHermitian_addPotential (hh : h.IsHermitian) (v : X → ℝ) :
    (addPotential h v).IsHermitian :=
  hh.add (isHermitian_diagonal_of_self_adjoint _ (funext fun _ => Complex.conj_ofReal _))

omit [Fintype X] in
theorem addPotential_addPotential (h : Matrix X X ℂ) (v w : X → ℝ) :
    addPotential (addPotential h v) w = addPotential h (v + w) := by
  simp only [addPotential, add_assoc, diagonal_add, Pi.add_apply, Complex.ofReal_add]

omit [Fintype X] in
theorem addPotential_zero (h : Matrix X X ℂ) : addPotential h 0 = h := by
  simp [addPotential]

/-! ### The density -/

theorem density_nonneg (ψ : (Fin N → X) → ℂ) (x : X) : 0 ≤ density ψ x :=
  sum_nonneg fun _ _ => by positivity

/-- A potential acts on a wave function through the density. -/
theorem sum_normSq_mul_potential (ψ : (Fin N → X) → ℂ) (v : X → ℝ) :
    ∑ c, ‖ψ c‖ ^ 2 * ∑ j, v (c j) = ∑ x, v x * density ψ x := by
  have key : ∀ c : Fin N → X, ∑ j, v (c j) = ∑ x, v x * (#{j | c j = x} : ℝ) := fun c => by
    rw [← sum_fiberwise' univ c v]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
  have h1 : ∀ c : Fin N → X, ‖ψ c‖ ^ 2 * ∑ j, v (c j)
      = ∑ x, v x * (‖ψ c‖ ^ 2 * #{j | c j = x}) := fun c => by
    rw [key, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  simp only [density, h1]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => (mul_sum _ _ _).symm

/-- The density is the number of electrons per basis state: `∑_x ρ(x) = N ‖ψ‖²`. -/
theorem sum_density_eq (ψ : (Fin N → X) → ℂ) : ∑ x, density ψ x = N * ∑ c, ‖ψ c‖ ^ 2 := by
  have := sum_normSq_mul_potential ψ fun _ => 1
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_mul] at this
  rw [← this, mul_sum]
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- **The number of electrons**: `∑_x ρ(x) = N`. -/
theorem IsState.sum_density (hψ : IsState ψ) : ∑ x, density ψ x = N := by
  rw [sum_density_eq, hψ.norm_eq, mul_one]

/-- **At most one electron per basis state**: `ρ(x) ≤ 1`. -/
theorem IsState.density_le_one (hψ : IsState ψ) (x : X) : density ψ x ≤ 1 := by
  rw [← hψ.norm_eq]
  refine sum_le_sum fun c _ => ?_
  by_cases hc : ψ c = 0
  · simp [hc]
  refine mul_le_of_le_one_right (sq_nonneg _) (Nat.cast_le_one.2 (card_le_one.2 ?_))
  intro i hi j hj
  rw [mem_filter_univ] at hi hj
  exact hψ.antisymm.injective_of_ne_zero hc (hi.trans hj.symm)

/-- There are states only if there are at least as many basis states as electrons. -/
theorem IsState.le_card (hψ : IsState ψ) : N ≤ Fintype.card X := by
  have h1 := sum_le_sum fun x (_ : x ∈ univ) => hψ.density_le_one x
  rw [hψ.sum_density, sum_const, card_univ, nsmul_eq_mul, mul_one] at h1
  exact_mod_cast h1

/-- The density does not depend on the phase of the wave function. -/
theorem density_smul (a : ℂ) (ψ : (Fin N → X) → ℂ) (x : X) :
    density (a • ψ) x = ‖a‖ ^ 2 * density ψ x := by
  simp only [density, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, mul_sum, mul_assoc]

/-! ### The Hamiltonian -/

theorem hamiltonian_add (ψ φ : (Fin N → X) → ℂ) :
    hamiltonian h W (ψ + φ) = hamiltonian h W ψ + hamiltonian h W φ := by
  funext c
  simp only [hamiltonian, Pi.add_apply, mul_add, sum_add_distrib]
  ring

theorem hamiltonian_smul (a : ℂ) (ψ : (Fin N → X) → ℂ) :
    hamiltonian h W (a • ψ) = a • hamiltonian h W ψ := by
  funext c
  simp only [hamiltonian, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum, mul_left_comm a]

theorem energy_smul (a : ℂ) (ψ : (Fin N → X) → ℂ) :
    energy h W (a • ψ) = ‖a‖ ^ 2 * energy h W ψ := by
  rw [energy, energy, ← Complex.re_ofReal_mul, mul_sum]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  rw [hamiltonian_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul,
    Complex.ofReal_pow, ← Complex.conj_mul']
  ring

/-- The Hamiltonian with a potential. -/
theorem hamiltonian_addPotential (v : X → ℝ) (ψ : (Fin N → X) → ℂ) (c : Fin N → X) :
    hamiltonian (addPotential h v) W ψ c
      = hamiltonian h W ψ c + ((∑ j, v (c j) : ℝ) : ℂ) * ψ c := by
  have e : ∀ j, ∑ y, addPotential h v (c j) y * ψ (Function.update c j y)
      = ∑ y, h (c j) y * ψ (Function.update c j y) + (v (c j) : ℂ) * ψ c := fun j => by
    simp only [addPotential, Matrix.add_apply, add_mul, sum_add_distrib, diagonal_apply, ite_mul,
      zero_mul, sum_ite_eq, mem_univ, ite_true, Function.update_eq_self]
  simp only [hamiltonian, e, sum_add_distrib, Complex.ofReal_sum, sum_mul]
  ring

/-- **The energy in a potential**: `⟨ψ, H_v ψ⟩ = ⟨ψ, H ψ⟩ + ∑_x v(x) ρ_ψ(x)`. -/
theorem energy_addPotential (v : X → ℝ) (ψ : (Fin N → X) → ℂ) :
    energy (addPotential h v) W ψ = energy h W ψ + ∑ x, v x * density ψ x := by
  rw [energy, energy, ← sum_normSq_mul_potential, ← Complex.ofReal_re (∑ c, _), ← Complex.add_re,
    Complex.ofReal_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  rw [hamiltonian_addPotential, mul_add, mul_left_comm, Complex.conj_mul']
  push_cast
  ring

/-- **The Hamiltonian is Hermitian.** -/
theorem sum_conj_mul_hamiltonian (hh : h.IsHermitian) (ψ φ : (Fin N → X) → ℂ) :
    ∑ c, conj (φ c) * hamiltonian h W ψ c = conj (∑ c, conj (ψ c) * hamiltonian h W φ c) := by
  have one : ∀ j : Fin N, ∑ c, ∑ y, conj (φ c) * (h (c j) y * ψ (Function.update c j y))
      = ∑ c, ∑ y, ψ c * (conj (h (c j) y) * conj (φ (Function.update c j y))) := by
    intro j
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    let e : (Fin N → X) × X → (Fin N → X) × X := fun p => (Function.update p.1 j p.2, p.1 j)
    have he : Function.Involutive e := fun p => by
      simp only [e, Function.update_idem, Function.update_eq_self, Function.update_self,
        Prod.mk.eta]
    refine Fintype.sum_equiv he.toPerm _ _ fun p => ?_
    simp only [Function.Involutive.coe_toPerm, e, Function.update_self, Function.update_idem,
      Function.update_eq_self]
    rw [← Complex.star_def, hh.apply]
    ring
  simp only [hamiltonian, map_sum, map_mul, map_add, Complex.conj_conj, Complex.conj_ofReal,
    mul_add, sum_add_distrib, mul_sum]
  congr 1
  · rw [sum_comm]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun j _ => one j
  · exact sum_congr rfl fun c _ => by ring

/-- The Hamiltonian keeps wave functions antisymmetric. -/
theorem IsAntisymmetric.hamiltonian (hψ : IsAntisymmetric ψ) :
    IsAntisymmetric (hamiltonian h W ψ) := by
  intro a b hab c
  have key : ∀ j y, ψ (Function.update (c ∘ Equiv.swap a b) j y)
      = -ψ (Function.update c (Equiv.swap a b j) y) := by
    intro j y
    have e : Function.update (c ∘ Equiv.swap a b) j y
        = Function.update c (Equiv.swap a b j) y ∘ Equiv.swap a b := by
      rw [Function.update_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_self]
    rw [e, hψ a b hab]
  unfold ManyElectrons.hamiltonian
  rw [interaction_comp_perm, hψ a b hab, mul_neg, neg_add, ← sum_neg_distrib]
  congr 1
  rw [← Equiv.sum_comp (Equiv.swap a b) fun j => -∑ y, h (c j) y * ψ (Function.update c j y)]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [key, Function.comp_apply, mul_neg]

end PhysicsMath.QuantumMechanics.ManyElectrons
