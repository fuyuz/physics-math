module

public import PhysicsMath.QuantumMechanics.ManyElectrons.HartreeFockEquation

/-!
# Koopmans' theorem and the absence of unfilled shells

The eigenvalues of the Fock operator have a meaning (**Koopmans**): taking the orbital `i` out
changes the energy of Hartree and Fock by `-ε_i`, if the other orbitals are kept fixed. Moving an
electron to an unoccupied orbital `a` costs `ε_a - ε_i - ½ ∑ W |φ_i(x) a(y) - a(x) φ_i(y)|²`. So at
a minimum the occupied orbitals lie below the unoccupied ones, strictly for `W > 0`: there are no
unfilled shells (Bach, Lieb, Loss, Solovej).

## Physical assumptions
Those of `HartreeFock.lean`: all statements are about the energy `ℰ` of **the approximation of
Hartree and Fock**, not about the true ground state energies, and Koopmans' theorem does not let
the other orbitals relax.

## Main definitions
- `orbitalProjection φ = |φ⟩⟨φ|`

## Main results
- `koopmans`, `hartreeFockEnergy_excitation`
- `IsHartreeFockMinimum.eigenvalue_le`, `IsHartreeFockMinimum.eigenvalue_lt`

## References
- T. Koopmans, *Über die Zuordnung von Wellenfunktionen und Eigenwerten zu den einzelnen
  Elektronen eines Atoms*, Physica 1, 104 (1934)
- V. Bach, E. H. Lieb, M. Loss, J. P. Solovej, *There are no unfilled shells in unrestricted
  Hartree-Fock theory*, Phys. Rev. Lett. 72, 2981 (1994)
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.ManyElectrons

open Finset Matrix
open scoped ComplexConjugate

variable {N : ℕ} {X : Type*} [Fintype X] [DecidableEq X] {Φ : Matrix X (Fin N) ℂ}
  {γ h : Matrix X X ℂ} {W : X → X → ℝ}

/-! ### Koopmans -/

/-- The projection `|φ⟩⟨φ|` onto an orbital. -/
def orbitalProjection (φ : X → ℂ) : Matrix X X ℂ := vecMulVec φ (star φ)

omit [DecidableEq X] in
private theorem trace_mul_orbitalProjection (F : Matrix X X ℂ) (φ : X → ℂ) :
    trace (F * orbitalProjection φ) = star φ ⬝ᵥ (F *ᵥ φ) := by
  rw [orbitalProjection, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

omit [DecidableEq X] in
private theorem exchangeForm_orbital (W : X → X → ℝ) (φ : X → ℂ) :
    exchangeForm W (orbitalProjection φ) (orbitalProjection φ) = 0 := by
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  simp only [orbitalProjection, vecMulVec_apply]
  ring

/-- Removing an orbital from the density matrix. -/
theorem hartreeFockEnergy_sub_orbital (hW : ∀ x y, W x y = W y x) (γ : Matrix X X ℂ)
    (φ : X → ℂ) :
    hartreeFockEnergy h W (γ - orbitalProjection φ)
      = hartreeFockEnergy h W γ - (star φ ⬝ᵥ (fockMatrix h W γ *ᵥ φ)).re := by
  have neg : exchangeForm W (-orbitalProjection φ) (-orbitalProjection φ) = 0 := by
    rw [← exchangeForm_orbital W φ]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
      simp only [Matrix.neg_apply, neg_mul_neg]
  rw [sub_eq_add_neg, hartreeFockEnergy_add hW, neg, Matrix.mul_neg, trace_neg,
    trace_mul_orbitalProjection, Complex.neg_re, Complex.zero_re, zero_div, add_zero,
    ← sub_eq_add_neg]

omit [Fintype X] [DecidableEq X] in
/-- The column `i` of `Φ` contributes its projection to `γ`. -/
private theorem densityMatrix_succAbove {n : ℕ} (Φ : Matrix X (Fin (n + 1)) ℂ)
    (i : Fin (n + 1)) :
    densityMatrix (Φ.submatrix id i.succAbove)
      = densityMatrix Φ - orbitalProjection (fun x => Φ x i) := by
  ext x y
  rw [Matrix.sub_apply, eq_sub_iff_add_eq']
  simp only [densityMatrix, orbitalProjection, Matrix.mul_apply, conjTranspose_apply,
    submatrix_apply, id, vecMulVec_apply, Pi.star_apply]
  rw [Fin.sum_univ_succAbove _ i]

/-- **Koopmans**: taking the orbital `i` out, without changing the others, costs `-ε_i`. -/
theorem koopmans {n : ℕ} {Φ : Matrix X (Fin (n + 1)) ℂ} (hW : ∀ x y, W x y = W y x)
    (hΦ : Φᴴ * Φ = 1) {ε : Fin (n + 1) → ℝ}
    (he : fockMatrix h W (densityMatrix Φ) * Φ = Φ * diagonal fun i => (ε i : ℂ))
    (i : Fin (n + 1)) :
    hartreeFockEnergy h W (densityMatrix (Φ.submatrix id i.succAbove))
      = hartreeFockEnergy h W (densityMatrix Φ) - ε i := by
  rw [densityMatrix_succAbove, hartreeFockEnergy_sub_orbital hW]
  congr 1
  have : (Φᴴ * (fockMatrix h W (densityMatrix Φ) * Φ)) i i = ε i := by
    rw [he, ← Matrix.mul_assoc, hΦ, Matrix.one_mul, diagonal_apply_eq]
  exact (congrArg Complex.re this).trans (Complex.ofReal_re _)

/-- **Moving an electron** from the orbital `φ_i` to an orbital `a` that is orthogonal to all
occupied ones costs `⟨a, F a⟩ - ⟨φ_i, F φ_i⟩ - ½ ∑ W |φ_i(x) a(y) - a(x) φ_i(y)|²`. -/
theorem hartreeFockEnergy_excitation (hW : ∀ x y, W x y = W y x) (γ : Matrix X X ℂ)
    (a b : X → ℂ) :
    hartreeFockEnergy h W (γ - orbitalProjection b + orbitalProjection a)
      = hartreeFockEnergy h W γ + (star a ⬝ᵥ (fockMatrix h W γ *ᵥ a)).re
        - (star b ⬝ᵥ (fockMatrix h W γ *ᵥ b)).re
        - (coulombIntegral W b a - exchangeIntegral W b a) := by
  have q : (exchangeForm W (orbitalProjection a - orbitalProjection b)
      (orbitalProjection a - orbitalProjection b)).re
      = -(2 * (coulombIntegral W b a - exchangeIntegral W b a)) := by
    have expand : exchangeForm W (orbitalProjection a - orbitalProjection b)
        (orbitalProjection a - orbitalProjection b)
        = -(exchangeForm W (orbitalProjection a) (orbitalProjection b)
          + exchangeForm W (orbitalProjection b) (orbitalProjection a)) := by
      have : exchangeForm W (orbitalProjection a - orbitalProjection b)
          (orbitalProjection a - orbitalProjection b)
          = exchangeForm W (orbitalProjection a) (orbitalProjection a)
            + exchangeForm W (orbitalProjection b) (orbitalProjection b)
            - (exchangeForm W (orbitalProjection a) (orbitalProjection b)
              + exchangeForm W (orbitalProjection b) (orbitalProjection a)) := by
        simp only [exchangeForm, Matrix.sub_apply, ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
      rw [this, exchangeForm_orbital, exchangeForm_orbital, add_zero, zero_sub]
    have cross : (exchangeForm W (orbitalProjection b) (orbitalProjection a)).re
        = coulombIntegral W b a - exchangeIntegral W b a := by
      simp only [exchangeForm, coulombIntegral, exchangeIntegral, Complex.re_sum,
        ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      have J : orbitalProjection b x x * orbitalProjection a y y
          = ((‖b x‖ ^ 2 * ‖a y‖ ^ 2 : ℝ) : ℂ) := by
        simp only [orbitalProjection, vecMulVec_apply, Pi.star_apply, Complex.star_def,
          Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
      have K : orbitalProjection b x y * orbitalProjection a y x
          = conj (b y) * conj (a x) * a y * b x := by
        simp only [orbitalProjection, vecMulVec_apply, Pi.star_apply, Complex.star_def]
        ring
      have K' : (conj (b y) * conj (a x) * a y * b x).re
          = (conj (b x) * conj (a y) * a x * b y).re := by
        rw [← Complex.conj_re]
        simp only [map_mul, Complex.conj_conj]
        congr 1
        ring
      rw [J, K, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re,
        K', mul_sub]
    rw [expand, exchangeForm_comm hW, Complex.neg_re, Complex.add_re, cross]
    ring
  rw [sub_add_eq_add_sub, add_sub_assoc, hartreeFockEnergy_add hW, q, Matrix.mul_sub, trace_sub,
    trace_mul_orbitalProjection, trace_mul_orbitalProjection, Complex.sub_re]
  ring

omit [Fintype X] [DecidableEq X] in
/-- The density matrix of the orbitals with the column `i` replaced by `a`. -/
private theorem densityMatrix_updateCol (Φ : Matrix X (Fin N) ℂ) (i : Fin N) (a : X → ℂ) :
    densityMatrix (Φ.updateCol i a)
      = densityMatrix Φ - orbitalProjection (fun x => Φ x i) + orbitalProjection a := by
  ext x y
  simp only [densityMatrix, orbitalProjection, Matrix.add_apply, Matrix.sub_apply,
    Matrix.mul_apply, conjTranspose_apply, vecMulVec_apply, Pi.star_apply]
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i)]
  simp only [updateCol_self]
  rw [sum_congr rfl fun k hk => by rw [updateCol_ne (ne_of_mem_erase hk),
    updateCol_ne (ne_of_mem_erase hk)]]
  ring

omit [DecidableEq X] in
private theorem orthonormal_updateCol (hΦ : Φᴴ * Φ = 1) (i : Fin N) {a : X → ℂ}
    (ha : star a ⬝ᵥ a = 1) (h0 : Φᴴ *ᵥ a = 0) :
    (Φ.updateCol i a)ᴴ * Φ.updateCol i a = 1 := by
  have left : ∀ k, star (fun x => Φ x k) ⬝ᵥ a = 0 := fun k => congrFun h0 k
  have right : ∀ k, star a ⬝ᵥ (fun x => Φ x k) = 0 := fun k => by
    have := congrArg star (left k)
    rwa [star_dotProduct, star_star, star_zero] at this
  have col : ∀ k, (fun x => Φ.updateCol i a x k) = if k = i then a else fun x => Φ x k := by
    intro k
    funext x
    rw [updateCol_apply]
    split_ifs <;> rfl
  ext k l
  change star (fun x => Φ.updateCol i a x k) ⬝ᵥ (fun x => Φ.updateCol i a x l) = _
  rw [col, col]
  by_cases hk : k = i <;> by_cases hl : l = i
  · subst hk hl
    simp only [ite_true, ha, one_apply_eq]
  · subst hk
    simp only [ite_true, hl, ite_false, right, one_apply_ne (Ne.symm hl)]
  · subst hl
    simp only [ite_true, hk, ite_false, left, one_apply_ne hk]
  · simp only [hk, hl, ite_false]
    exact congrFun (congrFun hΦ k) l

/-- The energy gap at a minimum is at least the self-energy `J - K` of the pair of orbitals. -/
theorem IsHartreeFockMinimum.coulomb_sub_exchange_le (hW : ∀ x y, W x y = W y x)
    (hm : IsHartreeFockMinimum h W Φ) {ε : Fin N → ℝ}
    (he : fockMatrix h W (densityMatrix Φ) * Φ = Φ * diagonal fun i => (ε i : ℂ))
    {a : X → ℂ} (ha : star a ⬝ᵥ a = 1) (h0 : Φᴴ *ᵥ a = 0) {e : ℝ}
    (hea : fockMatrix h W (densityMatrix Φ) *ᵥ a = (e : ℂ) • a) (i : Fin N) :
    coulombIntegral W (fun x => Φ x i) a - exchangeIntegral W (fun x => Φ x i) a
      ≤ e - ε i := by
  have le := hm.le _ (orthonormal_updateCol hm.orthonormal i ha h0)
  rw [densityMatrix_updateCol, hartreeFockEnergy_excitation hW] at le
  have ea : (star a ⬝ᵥ (fockMatrix h W (densityMatrix Φ) *ᵥ a)).re = e := by
    rw [hea, dotProduct_smul, ha, smul_eq_mul, mul_one, Complex.ofReal_re]
  have ei : (star (fun x => Φ x i)
      ⬝ᵥ (fockMatrix h W (densityMatrix Φ) *ᵥ fun x => Φ x i)).re = ε i := by
    have : (Φᴴ * (fockMatrix h W (densityMatrix Φ) * Φ)) i i = ε i := by
      rw [he, ← Matrix.mul_assoc, hm.orthonormal, Matrix.one_mul, diagonal_apply_eq]
    exact (congrArg Complex.re this).trans (Complex.ofReal_re _)
  rw [ea, ei] at le
  linarith

/-- **At a minimum the occupied orbitals are the lowest ones** (for a repulsion `W ≥ 0`). -/
theorem IsHartreeFockMinimum.eigenvalue_le (hW : ∀ x y, W x y = W y x) (hpos : ∀ x y, 0 ≤ W x y)
    (hm : IsHartreeFockMinimum h W Φ) {ε : Fin N → ℝ}
    (he : fockMatrix h W (densityMatrix Φ) * Φ = Φ * diagonal fun i => (ε i : ℂ))
    {a : X → ℂ} (ha : star a ⬝ᵥ a = 1) (h0 : Φᴴ *ᵥ a = 0) {e : ℝ}
    (hea : fockMatrix h W (densityMatrix Φ) *ᵥ a = (e : ℂ) • a) (i : Fin N) : ε i ≤ e := by
  have := hm.coulomb_sub_exchange_le hW he ha h0 hea i
  have := exchangeIntegral_le_coulombIntegral hW hpos (fun x => Φ x i) a
  linarith

/-- **No unfilled shells**: for a repulsion `W > 0` every unoccupied level lies strictly above
every occupied one. -/
theorem IsHartreeFockMinimum.eigenvalue_lt (hW : ∀ x y, W x y = W y x) (h0W : ∀ x y, 0 ≤ W x y)
    (hpos : ∀ x y, x ≠ y → 0 < W x y) (hm : IsHartreeFockMinimum h W Φ) {ε : Fin N → ℝ}
    (he : fockMatrix h W (densityMatrix Φ) * Φ = Φ * diagonal fun i => (ε i : ℂ))
    {a : X → ℂ} (ha : star a ⬝ᵥ a = 1) (h0 : Φᴴ *ᵥ a = 0) {e : ℝ}
    (hea : fockMatrix h W (densityMatrix Φ) *ᵥ a = (e : ℂ) • a) (i : Fin N) : ε i < e := by
  refine (hm.eigenvalue_le hW h0W he ha h0 hea i).lt_of_ne fun eq => ?_
  set φ : X → ℂ := fun x => Φ x i with hφ
  have gap := hm.coulomb_sub_exchange_le hW he ha h0 hea i
  rw [← hφ, eq, sub_self, coulombIntegral_sub_exchangeIntegral hW] at gap
  have nn : ∀ x y, 0 ≤ W x y * ‖φ x * a y - a x * φ y‖ ^ 2 := fun x y =>
    mul_nonneg (h0W x y) (sq_nonneg _)
  have zero : ∑ x, ∑ y, W x y * ‖φ x * a y - a x * φ y‖ ^ 2 = 0 :=
    le_antisymm (by linarith) (sum_nonneg fun x _ => sum_nonneg fun y _ => nn x y)
  have prod : ∀ x y, φ x * a y = a x * φ y := by
    intro x y
    rcases eq_or_ne x y with rfl | hxy
    · rw [mul_comm]
    have t := (sum_eq_zero_iff_of_nonneg fun y _ => nn x y).1
      ((sum_eq_zero_iff_of_nonneg fun x _ => sum_nonneg fun y _ => nn x y).1 zero x (mem_univ _))
      y (mem_univ _)
    have := (mul_eq_zero.1 t).resolve_left (hpos x y hxy).ne'
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))
  have norm : star φ ⬝ᵥ φ = 1 := by
    have := congrFun (congrFun hm.orthonormal i) i
    rwa [one_apply_eq] at this
  have orth : star φ ⬝ᵥ a = 0 := congrFun h0 i
  have : a = 0 := by
    funext y
    calc a y = (star φ ⬝ᵥ φ) * a y := by rw [norm, one_mul]
      _ = (star φ ⬝ᵥ a) * φ y := by
          simp only [dotProduct, sum_mul]
          exact sum_congr rfl fun x _ => by rw [mul_assoc, prod, ← mul_assoc]
      _ = 0 := by rw [orth, zero_mul]
  rw [this, dotProduct_zero] at ha
  exact zero_ne_one ha

end PhysicsMath.QuantumMechanics.ManyElectrons
