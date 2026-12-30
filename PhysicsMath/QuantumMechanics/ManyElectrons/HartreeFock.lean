module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import PhysicsMath.QuantumMechanics.ManyElectrons.Slater

/-!
# The energy of a Slater determinant: Hartree and Fock

For the Slater determinant of orthonormal orbitals `φ_i`, the energy depends only on the
one-particle density matrix `γ(x, y) = ∑_i φ_i(x) φ̄_i(y)`:

`ℰ(γ) = tr(h γ) + ½ ∑_{x,y} W(x, y) (γ(x,x) γ(y,y) - |γ(x,y)|²)`.

`γ` is the orthogonal projection onto the orbitals. The first term of the interaction is the
repulsion of the density with itself (Hartree), the second is the exchange (Fock).

## Physical assumptions
Those of `Basic.lean`. **The approximation of Hartree and Fock** consists in minimizing the energy
over Slater determinants only. The formula for the energy of a Slater determinant is exact; the
minimum of `ℰ` is an upper bound for the ground state energy, not the ground state energy.

## Main definitions
- `densityMatrix Φ = Φ Φᴴ`
- `exchangeForm W γ δ = ∑ W(x,y) (γ(x,x) δ(y,y) - γ(x,y) δ(y,x))`
- `hartreeFockEnergy h W γ`

## Main results
- `energy_slater`: **`⟨ψ, H ψ⟩ = ℰ(γ)`** for the Slater determinant `ψ`
- `density_slater`: the density is `γ(x,x)`
- `isHermitian_densityMatrix`, `densityMatrix_mul_self`, `trace_densityMatrix`: `γ` is a
  projection of trace `N`

## References
- V. Fock, *Näherungsmethode zur Lösung des quantenmechanischen Mehrkörperproblems*,
  Z. Phys. 61, 126 (1930)
- P. A. M. Dirac, *Note on Exchange Phenomena in the Thomas Atom*, Proc. Camb. Philos. Soc. 26,
  376 (1930)
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.ManyElectrons

open Finset Matrix Equiv
open scoped ComplexConjugate

variable {N : ℕ} {X : Type*} [Fintype X]

/-- The **one-particle density matrix** `γ(x, y) = ∑_i φ_i(x) φ̄_i(y)` of the orbitals. -/
def densityMatrix (Φ : Matrix X (Fin N) ℂ) : Matrix X X ℂ := Φ * Φᴴ

/-- The bilinear form of the interaction: direct minus exchange term. -/
def exchangeForm (W : X → X → ℝ) (γ δ : Matrix X X ℂ) : ℂ :=
  ∑ x, ∑ y, (W x y : ℂ) * (γ x x * δ y y - γ x y * δ y x)

/-- The **energy functional of Hartree and Fock**. -/
noncomputable def hartreeFockEnergy (h : Matrix X X ℂ) (W : X → X → ℝ) (γ : Matrix X X ℂ) : ℝ :=
  (trace (h * γ)).re + (exchangeForm W γ γ).re / 2

variable {Φ : Matrix X (Fin N) ℂ}

omit [Fintype X] in
theorem isHermitian_densityMatrix (Φ : Matrix X (Fin N) ℂ) : (densityMatrix Φ).IsHermitian :=
  isHermitian_mul_conjTranspose_self Φ

/-- `γ` is a projection. -/
theorem densityMatrix_mul_self (hΦ : Φᴴ * Φ = 1) :
    densityMatrix Φ * densityMatrix Φ = densityMatrix Φ := by
  rw [densityMatrix, Matrix.mul_assoc, ← Matrix.mul_assoc Φᴴ, hΦ, Matrix.one_mul]

/-- The trace of `γ` is the number of electrons. -/
theorem trace_densityMatrix (hΦ : Φᴴ * Φ = 1) : trace (densityMatrix Φ) = N := by
  rw [densityMatrix, trace_mul_comm, hΦ, trace_one, Fintype.card_fin]

/-! ### Matrix elements between products -/

omit [Fintype X] in
/-- The determinant of a Slater matrix as a sum of products over the electrons. -/
private theorem det_submatrix_eq (Φ : Matrix X (Fin N) ℂ) (c : Fin N → X) :
    (Φ.submatrix c id).det
      = ∑ σ : Perm (Fin N), ((Perm.sign σ : ℤ) : ℂ) * ∏ k, Φ (c k) (σ k) := by
  rw [← det_transpose, det_apply']
  rfl

private theorem sum_conj_mul (hΦ : Φᴴ * Φ = 1) (a b : Fin N) :
    ∑ x, conj (Φ x a) * Φ x b = if a = b then 1 else 0 := by
  have := congrFun (congrFun hΦ a) b
  rwa [Matrix.mul_apply, Matrix.one_apply] at this

private theorem sign_mul_sign (σ : Perm (Fin N)) :
    ((Perm.sign σ : ℤ) : ℂ) * ((Perm.sign σ : ℤ) : ℂ) = 1 := by
  rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]

variable [DecidableEq X]

omit [DecidableEq X] in
/-- The one-particle operator of the electron `j` between two products of orbitals. -/
private theorem sum_one_body (hΦ : Φᴴ * Φ = 1) (h : Matrix X X ℂ) (j : Fin N)
    (σ τ : Perm (Fin N)) :
    ∑ c : Fin N → X, (∏ k, conj (Φ (c k) (σ k)))
        * ∑ y, h (c j) y * ∏ k, Φ (Function.update c j y k) (τ k)
      = if σ = τ then (Φᴴ * h * Φ) (σ j) (σ j) else 0 := by
  let g : Fin N → X → ℂ := Function.update (fun k x => conj (Φ x (σ k)) * Φ x (τ k)) j
    fun x => conj (Φ x (σ j)) * ∑ y, h x y * Φ y (τ j)
  have prod : ∀ c : Fin N → X, (∏ k, conj (Φ (c k) (σ k)))
      * ∑ y, h (c j) y * ∏ k, Φ (Function.update c j y k) (τ k) = ∏ k, g k (c k) := by
    intro c
    have e : ∀ y, ∏ k, Φ (Function.update c j y k) (τ k)
        = Φ y (τ j) * ∏ k ∈ univ.erase j, Φ (c k) (τ k) := fun y => by
      rw [← mul_prod_erase _ _ (mem_univ j), Function.update_self]
      congr 1
      exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]
    have eg : ∏ k ∈ univ.erase j, g k (c k)
        = (∏ k ∈ univ.erase j, conj (Φ (c k) (σ k))) * ∏ k ∈ univ.erase j, Φ (c k) (τ k) := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun k hk => by
        simp only [g, Function.update_of_ne (ne_of_mem_erase hk)]
    rw [← mul_prod_erase univ (fun k => g k (c k)) (mem_univ j), eg,
      ← mul_prod_erase univ (fun k => conj (Φ (c k) (σ k))) (mem_univ j)]
    simp only [g, Function.update_self, e, sum_mul, mul_sum]
    exact sum_congr rfl fun y _ => by ring
  simp only [prod]
  rw [← Fintype.prod_sum g, ← mul_prod_erase _ _ (mem_univ j)]
  have rest : ∀ k ∈ univ.erase j, ∑ x, g k x = if σ k = τ k then 1 else 0 := fun k hk => by
    simp only [g, Function.update_of_ne (ne_of_mem_erase hk), sum_conj_mul hΦ]
  rw [prod_congr rfl rest, prod_boole]
  have iff : (∀ k ∈ univ.erase j, σ k = τ k) ↔ σ = τ := by
    refine ⟨fun H => Equiv.ext fun k => ?_, fun H k _ => by rw [H]⟩
    by_cases hk : k = j
    · subst hk
      by_contra hne
      have h1 : τ.symm (σ k) ≠ k := fun e => hne (by rw [← e, τ.apply_symm_apply, e])
      have h2 := H _ (mem_erase.2 ⟨h1, mem_univ _⟩)
      rw [τ.apply_symm_apply] at h2
      exact h1 (σ.injective h2)
    · exact H k (mem_erase.2 ⟨hk, mem_univ _⟩)
  simp only [iff]
  split_ifs with hστ
  · subst hστ
    rw [mul_one, Matrix.mul_assoc]
    simp only [g, Function.update_self]
    rfl
  · rw [mul_zero]

/-- The interaction of the electrons `i` and `j` between two products of orbitals. -/
private theorem sum_two_body (hΦ : Φᴴ * Φ = 1) (W : X → X → ℝ) {i j : Fin N} (hij : i ≠ j)
    (σ τ : Perm (Fin N)) :
    ∑ c : Fin N → X, (W (c i) (c j) : ℂ) * ∏ k, conj (Φ (c k) (σ k)) * Φ (c k) (τ k)
      = if ∀ k ∈ (univ.erase i).erase j, σ k = τ k then
          ∑ x, ∑ y, (W x y : ℂ) * ((conj (Φ x (σ i)) * Φ x (τ i))
            * (conj (Φ y (σ j)) * Φ y (τ j)))
        else 0 := by
  have hj : j ∈ univ.erase i := mem_erase.2 ⟨hij.symm, mem_univ _⟩
  have split : ∀ f : Fin N → ℂ, ∏ k, f k = f i * (f j * ∏ k ∈ (univ.erase i).erase j, f k) :=
    fun f => by rw [mul_prod_erase _ _ hj, mul_prod_erase _ _ (mem_univ i)]
  have key : ∀ x y : X,
      ∑ c : Fin N → X, (if c i = x then (if c j = y then
          ∏ k, conj (Φ (c k) (σ k)) * Φ (c k) (τ k) else 0) else 0)
        = (conj (Φ x (σ i)) * Φ x (τ i)) * (conj (Φ y (σ j)) * Φ y (τ j))
          * if ∀ k ∈ (univ.erase i).erase j, σ k = τ k then 1 else 0 := by
    intro x y
    let g : Fin N → X → ℂ := fun k z =>
      (if k = i then (if z = x then 1 else 0) else 1)
        * (if k = j then (if z = y then 1 else 0) else 1)
        * (conj (Φ z (σ k)) * Φ z (τ k))
    have gi : ∀ z, g i z = if z = x then conj (Φ z (σ i)) * Φ z (τ i) else 0 := fun z => by
      simp only [g, ite_true, hij, ite_false, ite_mul, one_mul, zero_mul]
    have gj : ∀ z, g j z = if z = y then conj (Φ z (σ j)) * Φ z (τ j) else 0 := fun z => by
      simp only [g, ite_true, hij.symm, ite_false, one_mul, ite_mul, zero_mul]
    have gk : ∀ k ∈ (univ.erase i).erase j, ∀ z, g k z = conj (Φ z (σ k)) * Φ z (τ k) := by
      intro k hk z
      rw [mem_erase, mem_erase] at hk
      simp only [g, hk.1, hk.2.1, ite_false, one_mul]
    have prod : ∀ c : Fin N → X, (if c i = x then (if c j = y then
        ∏ k, conj (Φ (c k) (σ k)) * Φ (c k) (τ k) else 0) else 0) = ∏ k, g k (c k) := by
      intro c
      rw [split fun k => g k (c k), split fun k => conj (Φ (c k) (σ k)) * Φ (c k) (τ k), gi, gj,
        prod_congr rfl fun k hk => gk k hk (c k)]
      split_ifs <;> simp [mul_assoc]
    simp only [prod]
    rw [← Fintype.prod_sum g, split]
    simp only [gi, gj, sum_ite_eq', mem_univ, ite_true]
    rw [prod_congr rfl fun k hk => (sum_congr rfl fun z _ => gk k hk z).trans
      (sum_conj_mul hΦ _ _), prod_boole]
    ring_nf
  have expand : ∀ c : Fin N → X,
      (W (c i) (c j) : ℂ) * ∏ k, conj (Φ (c k) (σ k)) * Φ (c k) (τ k)
        = ∑ x, ∑ y, (W x y : ℂ) * (if c i = x then (if c j = y then
            ∏ k, conj (Φ (c k) (σ k)) * Φ (c k) (τ k) else 0) else 0) := by
    intro c
    simp only [mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]
  simp only [expand]
  rw [sum_comm]
  simp only [sum_comm (s := (univ : Finset (Fin N → X))), ← mul_sum, key]
  split_ifs with hc
  · simp only [mul_one]
  · simp only [mul_zero, sum_const_zero]

omit [Fintype X] [DecidableEq X] in
/-- The permutations that agree with `σ` away from `i` and `j` are `σ` and `σ ∘ (i j)`. -/
private theorem sum_agreeing {i j : Fin N} (hij : i ≠ j) (σ : Perm (Fin N)) (f : Perm (Fin N) → ℂ) :
    (∑ τ : Perm (Fin N), if ∀ k ∈ (univ.erase i).erase j, σ k = τ k then f τ else 0)
      = f σ + f (σ * swap i j) := by
  have iff : ∀ τ : Perm (Fin N), (∀ k ∈ (univ.erase i).erase j, σ k = τ k)
      ↔ τ ∈ ({σ, σ * swap i j} : Finset (Perm (Fin N))) := by
    intro τ
    have mem : ∀ k, k ∈ (univ.erase i).erase j ↔ k ≠ j ∧ k ≠ i := fun k => by
      simp only [mem_erase, mem_univ, and_true]
    rw [mem_insert, mem_singleton]
    constructor
    · intro H
      set π := σ⁻¹ * τ with hπ
      have fix : ∀ k, k ≠ i → k ≠ j → π k = k := fun k h1 h2 => by
        rw [hπ, Perm.mul_apply, ← H k ((mem k).2 ⟨h2, h1⟩), Perm.coe_inv, symm_apply_apply]
      have img : ∀ a, (a = i ∨ a = j) → π a = i ∨ π a = j := by
        intro a ha
        by_contra hne
        rw [not_or] at hne
        have := π.injective (fix (π a) hne.1 hne.2)
        rcases ha with rfl | rfl
        · exact hne.1 this
        · exact hne.2 this
      have τe : τ = σ * π := by rw [hπ, mul_inv_cancel_left]
      rcases img i (Or.inl rfl) with hi | hi
      · have hj : π j = j := (img j (Or.inr rfl)).resolve_left fun e =>
          hij (π.injective (hi.trans e.symm))
        refine Or.inl ?_
        have : π = 1 := Equiv.ext fun k => by
          by_cases h1 : k = i
          · rw [h1, hi, Perm.one_apply]
          by_cases h2 : k = j
          · rw [h2, hj, Perm.one_apply]
          · rw [fix k h1 h2, Perm.one_apply]
        rw [τe, this, mul_one]
      · have hj : π j = i := (img j (Or.inr rfl)).resolve_right fun e =>
          hij (π.injective (hi.trans e.symm))
        refine Or.inr ?_
        have : π = swap i j := Equiv.ext fun k => by
          by_cases h1 : k = i
          · rw [h1, hi, swap_apply_left]
          by_cases h2 : k = j
          · rw [h2, hj, swap_apply_right]
          · rw [fix k h1 h2, swap_apply_of_ne_of_ne h1 h2]
        rw [τe, this]
    · rintro (rfl | rfl) k hk
      · rfl
      · rw [mem] at hk
        rw [Perm.mul_apply, swap_apply_of_ne_of_ne hk.2 hk.1]
  have ne : σ ≠ σ * swap i j := fun e => hij (swap_eq_one_iff.1 (left_eq_mul.1 e))
  simp only [iff]
  rw [sum_ite_mem, univ_inter, sum_pair ne]

/-! ### The energy -/

/-- `∑_σ ∑_j M(σj, σj) = N! tr M`. -/
private theorem sum_perm_trace (M : Matrix (Fin N) (Fin N) ℂ) :
    ∑ σ : Perm (Fin N), ∑ j, M (σ j) (σ j) = N.factorial * trace M := by
  have : ∀ σ : Perm (Fin N), ∑ j, M (σ j) (σ j) = trace M := fun σ =>
    Equiv.sum_comp σ fun j => M j j
  rw [sum_congr rfl fun σ _ => this σ, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

omit [DecidableEq X] in
/-- The sum of the one-particle terms over the determinant. -/
private theorem sum_det_one_body (hΦ : Φᴴ * Φ = 1) (h : Matrix X X ℂ) :
    ∑ c : Fin N → X, conj ((Φ.submatrix c id).det)
        * ∑ j, ∑ y, h (c j) y * (Φ.submatrix (Function.update c j y) id).det
      = N.factorial * trace (h * densityMatrix Φ) := by
  have tr : trace (h * densityMatrix Φ) = trace (Φᴴ * h * Φ) := by
    rw [densityMatrix, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  have expand : ∀ (c : Fin N → X) (j : Fin N) (y : X), conj ((Φ.submatrix c id).det)
      * (h (c j) y * (Φ.submatrix (Function.update c j y) id).det)
      = ∑ σ : Perm (Fin N), ∑ τ : Perm (Fin N), ((Perm.sign σ : ℤ) : ℂ) * ((Perm.sign τ : ℤ) : ℂ)
          * ((∏ k, conj (Φ (c k) (σ k)))
            * (h (c j) y * ∏ k, Φ (Function.update c j y k) (τ k))) := by
    intro c j y
    simp only [det_submatrix_eq, map_sum, map_mul, map_prod, map_intCast, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => by ring
  have one : ∀ j : Fin N, ∑ c : Fin N → X, ∑ y, conj ((Φ.submatrix c id).det)
      * (h (c j) y * (Φ.submatrix (Function.update c j y) id).det)
      = ∑ σ : Perm (Fin N), (Φᴴ * h * Φ) (σ j) (σ j) := by
    intro j
    simp only [expand]
    rw [sum_congr rfl fun c _ => sum_comm, sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    rw [sum_congr rfl fun c _ => sum_comm, sum_comm]
    simp only [← mul_sum, sum_one_body hΦ, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true,
      sign_mul_sign, one_mul]
  simp only [mul_sum]
  rw [sum_comm]
  simp only [one]
  rw [sum_comm, sum_perm_trace, tr]

/-- The sum of the interaction of the electrons `i` and `j` over the determinant. -/
private theorem sum_det_two_body (hΦ : Φᴴ * Φ = 1) (W : X → X → ℝ) {i j : Fin N} (hij : i ≠ j) :
    ∑ c : Fin N → X, conj ((Φ.submatrix c id).det)
        * ((W (c i) (c j) : ℂ) * (Φ.submatrix c id).det)
      = ∑ σ : Perm (Fin N), ∑ x, ∑ y, (W x y : ℂ)
          * ((conj (Φ x (σ i)) * Φ x (σ i)) * (conj (Φ y (σ j)) * Φ y (σ j))
            - (conj (Φ x (σ i)) * Φ x (σ j)) * (conj (Φ y (σ j)) * Φ y (σ i))) := by
  have expand : ∀ c : Fin N → X, conj ((Φ.submatrix c id).det)
      * ((W (c i) (c j) : ℂ) * (Φ.submatrix c id).det)
      = ∑ σ : Perm (Fin N), ∑ τ : Perm (Fin N), ((Perm.sign σ : ℤ) : ℂ) * ((Perm.sign τ : ℤ) : ℂ)
          * ((W (c i) (c j) : ℂ) * ∏ k, conj (Φ (c k) (σ k)) * Φ (c k) (τ k)) := by
    intro c
    simp only [det_submatrix_eq, map_sum, map_mul, map_prod, map_intCast, sum_mul, mul_sum,
      prod_mul_distrib]
    rw [sum_comm]
    exact sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => by ring
  simp only [expand]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, sum_two_body hΦ W hij, mul_ite, mul_zero]
  rw [sum_agreeing hij, sign_mul_sign, one_mul]
  have sg : ((Perm.sign (σ * swap i j) : ℤ) : ℂ) = -((Perm.sign σ : ℤ) : ℂ) := by
    rw [Perm.sign_mul, Perm.sign_swap hij, mul_neg_one, Units.val_neg, Int.cast_neg]
  rw [sg, mul_neg, sign_mul_sign, neg_one_mul]
  simp only [Perm.mul_apply, swap_apply_left, swap_apply_right, ← sum_neg_distrib,
    ← sum_add_distrib]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

/-- **The energy of a Slater determinant** is the functional of Hartree and Fock of its density
matrix. -/
theorem energy_slater (hΦ : Φᴴ * Φ = 1) (h : Matrix X X ℂ) (W : X → X → ℝ) :
    energy h W (slater Φ) = hartreeFockEnergy h W (densityMatrix Φ) := by
  set D : Fin N → Fin N → ℂ := fun a b => ∑ x, ∑ y, (W x y : ℂ)
    * ((conj (Φ x a) * Φ x a) * (conj (Φ y b) * Φ y b)
      - (conj (Φ x a) * Φ x b) * (conj (Φ y b) * Φ y a)) with hD
  have Dself : ∀ a, D a a = 0 := fun a => by
    simp only [hD, sub_self, mul_zero, sum_const_zero]
  have Dsum : ∑ a, ∑ b, D a b = exchangeForm W (densityMatrix Φ) (densityMatrix Φ) := by
    simp only [hD, exchangeForm, densityMatrix, Matrix.mul_apply, conjTranspose_apply,
      Complex.star_def]
    rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp only [← mul_sum]
    congr 1
    rw [sum_mul_sum, sum_mul_sum]
    simp only [sum_sub_distrib]
    congr 1
    · exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    · rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have two : ∑ c : Fin N → X, conj ((Φ.submatrix c id).det)
      * ((interaction W c : ℂ) * (Φ.submatrix c id).det)
      = N.factorial * (exchangeForm W (densityMatrix Φ) (densityMatrix Φ) / 2) := by
    have e : ∀ c : Fin N → X, conj ((Φ.submatrix c id).det)
        * ((interaction W c : ℂ) * (Φ.submatrix c id).det)
        = (∑ i, ∑ j ∈ univ.erase i, conj ((Φ.submatrix c id).det)
            * ((W (c i) (c j) : ℂ) * (Φ.submatrix c id).det)) / 2 := fun c => by
      simp only [interaction, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_ofNat,
        ← mul_sum, ← sum_mul]
      ring
    have perm : ∀ σ : Perm (Fin N), ∑ i, ∑ j ∈ univ.erase i, D (σ i) (σ j)
        = ∑ a, ∑ b, D a b := by
      intro σ
      rw [← Equiv.sum_comp σ fun a => ∑ b, D a b]
      refine sum_congr rfl fun i _ => ?_
      rw [← Equiv.sum_comp σ fun b => D (σ i) b]
      exact sum_erase _ (Dself _)
    have swap : ∑ i, ∑ j ∈ univ.erase i, ∑ c : Fin N → X, conj ((Φ.submatrix c id).det)
        * ((W (c i) (c j) : ℂ) * (Φ.submatrix c id).det)
        = N.factorial * ∑ a, ∑ b, D a b := by
      rw [sum_congr rfl fun i _ => sum_congr rfl fun j hj =>
          sum_det_two_body hΦ W (ne_of_mem_erase hj).symm,
        sum_congr rfl fun i _ => sum_comm, sum_comm, sum_congr rfl fun σ _ => perm σ, sum_const,
        card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    simp only [e, ← sum_div]
    rw [sum_comm, sum_congr rfl fun i _ => sum_comm, swap, Dsum, mul_div_assoc]
  have total : ∑ c, conj (slater Φ c) * hamiltonian h W (slater Φ) c
      = trace (h * densityMatrix Φ)
        + exchangeForm W (densityMatrix Φ) (densityMatrix Φ) / 2 := by
    have s2 : (√N.factorial : ℂ) * √N.factorial = N.factorial := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    have e : ∀ c, conj (slater Φ c) * hamiltonian h W (slater Φ) c
        = (conj ((Φ.submatrix c id).det)
              * (∑ j, ∑ y, h (c j) y * (Φ.submatrix (Function.update c j y) id).det)
            + conj ((Φ.submatrix c id).det)
              * ((interaction W c : ℂ) * (Φ.submatrix c id).det)) / N.factorial := by
      intro c
      have pull : ∑ j, ∑ y, h (c j) y * slater Φ (Function.update c j y)
          = (∑ j, ∑ y, h (c j) y * (Φ.submatrix (Function.update c j y) id).det)
            / √N.factorial := by
        simp only [slater, mul_div_assoc', ← sum_div]
      rw [hamiltonian, pull, slater, map_div₀, Complex.conj_ofReal, ← s2]
      ring
    simp only [e, ← sum_div, sum_add_distrib]
    rw [sum_det_one_body hΦ h, two, ← mul_add,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 N.factorial_ne_zero : (N.factorial : ℂ) ≠ 0)]
  rw [energy, total, Complex.add_re, hartreeFockEnergy, Complex.div_ofNat_re]

/-- **The density of a Slater determinant** is the diagonal of `γ`. -/
theorem density_slater (hΦ : Φᴴ * Φ = 1) (x : X) :
    density (slater Φ) x = (densityMatrix Φ x x).re := by
  have h1 := energy_slater hΦ (addPotential 0 (Pi.single x 1)) 0
  rw [energy_addPotential] at h1
  have h0 : energy (0 : Matrix X X ℂ) 0 (slater Φ) = 0 := by
    simp [energy, hamiltonian, interaction]
  have v : ∑ y, (Pi.single x 1 : X → ℝ) y * density (slater Φ) y = density (slater Φ) x := by
    simp [Pi.single_apply]
  have d : trace (addPotential 0 (Pi.single x 1) * densityMatrix Φ) = densityMatrix Φ x x := by
    simp [addPotential, trace, diagonal_mul, Pi.single_apply, apply_ite Complex.ofReal]
  have q : exchangeForm (0 : X → X → ℝ) (densityMatrix Φ) (densityMatrix Φ) = 0 := by
    simp [exchangeForm]
  rw [h0, v, hartreeFockEnergy, d, q, zero_add, Complex.zero_re, zero_div, add_zero] at h1
  exact h1

end PhysicsMath.QuantumMechanics.ManyElectrons
