module

public import Mathlib.Analysis.Matrix.Order
public import PhysicsMath.QuantumMechanics.AngularMomentum.Representations
public import PhysicsMath.Mathematics.PauliMatrices
public import PhysicsMath.QuantumMechanics.ManyBody.Support

/-!
# Spins on a finite set of sites

At every site `x` of a finite set `Λ` sits a spin `s = n/2`, with the basis states `k = 0, …, 2s`
in which `S^z = s - k`. The three spin operators of a site are the matrices of the representation
`spinRep` of `QuantumMechanics/AngularMomentum`, in units `ħ = 1`.

## Physical assumptions
None beyond the postulates of quantum mechanics. Which sites carry which spin, and how they
interact, describes the system.

## Main definitions
- `spinMatrix n a`: the component `a = 0, 1, 2` of a spin `n/2`
- `spin n x a`: the operator `S_x^a`
- `ladderUp n x`, `ladderDown n x`: `S_x^+ = S_x^x + i S_x^y` and `S_x^-`
- `totalSpin n X a`: `∑_{x ∈ X} S_x^a`
- `spinDot n x y`: `S_x · S_y`

## Main results
- `spin_commute`, `spin_lie₀₁`, `spin_lie₁₂`, `spin_lie₂₀`:
  `[S_x^a, S_y^b] = i δ_xy ε_abc S_x^c`
- `spinDot_self`: `S_x · S_x = s (s + 1)`
- `totalSpin_commute_spinDot`: `S_x · S_y` is invariant under rotations of all spins
- `posSemidef_transverse`: `± (S_x^a S_y^a + S_x^b S_y^b) ≤ s (s + 1)` for `x ≠ y`, `a ≠ b`

## References
- H. Tasaki, *Physics and Mathematics of Quantum Many-Body Systems* (2020), ch. 2
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.QuantumSpins

open PhysicsMath.QuantumMechanics.ManyBody PhysicsMath.QuantumMechanics.AngularMomentum

/-! ### One spin -/

/-- The component `a = 0, 1, 2` of a spin `n/2`. -/
noncomputable def spinMatrix (n : ℕ) (a : Fin 3) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  matrixOp.symm ((spinRep 1 n one_pos).J a)

/-- The operator of `spinMatrix` is the component of `spinRep`. -/
theorem matrixOp_spinMatrix (n : ℕ) (a : Fin 3) :
    matrixOp (spinMatrix n a) = (spinRep 1 n one_pos).J a :=
  matrixOp.apply_symm_apply _

/-- The spin components are Hermitian. -/
theorem isHermitian_spinMatrix (n : ℕ) (a : Fin 3) : (spinMatrix n a).IsHermitian := by
  change star (spinMatrix n a) = spinMatrix n a
  rw [spinMatrix, ← map_star]
  exact congrArg _ ((spinRep 1 n one_pos).obs a).2

/-- `[S^x, S^y] = i S^z`. -/
theorem spinMatrix_lie₀₁ (n : ℕ) :
    spinMatrix n 0 * spinMatrix n 1 - spinMatrix n 1 * spinMatrix n 0
      = Complex.I • spinMatrix n 2 := by
  have h := congrArg matrixOp.symm (spinRep 1 n one_pos).comm₁₂
  rw [Ring.lie_def, Complex.ofReal_one, mul_one, map_sub, map_mul, map_mul, map_smul] at h
  exact h

/-- `[S^y, S^z] = i S^x`. -/
theorem spinMatrix_lie₁₂ (n : ℕ) :
    spinMatrix n 1 * spinMatrix n 2 - spinMatrix n 2 * spinMatrix n 1
      = Complex.I • spinMatrix n 0 := by
  have h := congrArg matrixOp.symm (spinRep 1 n one_pos).comm₂₃
  rw [Ring.lie_def, Complex.ofReal_one, mul_one, map_sub, map_mul, map_mul, map_smul] at h
  exact h

/-- `[S^z, S^x] = i S^y`. -/
theorem spinMatrix_lie₂₀ (n : ℕ) :
    spinMatrix n 2 * spinMatrix n 0 - spinMatrix n 0 * spinMatrix n 2
      = Complex.I • spinMatrix n 1 := by
  have h := congrArg matrixOp.symm (spinRep 1 n one_pos).comm₃₁
  rw [Ring.lie_def, Complex.ofReal_one, mul_one, map_sub, map_mul, map_mul, map_smul] at h
  exact h

/-- The square of the spin is `s (s + 1)`. -/
theorem sum_spinMatrix_mul_self (n : ℕ) :
    ∑ a, spinMatrix n a * spinMatrix n a = ((n / 2 * (n / 2 + 1) : ℝ) : ℂ) • 1 := by
  have h := congrArg matrixOp.symm (spinRep_sq 1 n one_pos)
  rw [Triple.sq, casimir, one_pow, one_mul, map_add, map_add, map_mul, map_mul, map_mul,
    map_smul, map_one] at h
  rw [Fin.sum_univ_three]
  exact h

/-- `S^z` is diagonal with the entries `s - k`. -/
theorem spinMatrix_two (n : ℕ) :
    spinMatrix n 2 = diagonal fun k : Fin (n + 1) => ((n / 2 - (k : ℕ) : ℝ) : ℂ) := by
  have h : spinMatrix n 2 = thirdMatrix 1 n := matrixOp.symm_apply_apply _
  simp only [h, thirdMatrix, one_mul]

/-- `S^x + i S^y` is the raising matrix. -/
theorem spinMatrix_raise (n : ℕ) :
    spinMatrix n 0 + Complex.I • spinMatrix n 1 = raiseMatrix 1 n := by
  have hr : (spinRep 1 n one_pos).raise = matrixOp (raiseMatrix 1 n) := Triple.raise_ofRaising
  have h := congrArg matrixOp.symm hr
  rw [Triple.raise, map_add, map_smul, matrixOp.symm_apply_apply] at h
  exact h

/-- `S^x - i S^y` is the adjoint of the raising matrix. -/
theorem spinMatrix_lower (n : ℕ) :
    spinMatrix n 0 - Complex.I • spinMatrix n 1 = (raiseMatrix 1 n)ᴴ := by
  rw [← spinMatrix_raise, conjTranspose_add, conjTranspose_smul, (isHermitian_spinMatrix n 0).eq,
    (isHermitian_spinMatrix n 1).eq, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]

open PhysicsMath.Mathematics in
/-- The spin `½` of the library is `σ/2`. -/
theorem spinMatrix_one_eq_pauli (a : Fin 3) :
    spinMatrix 1 a = (2⁻¹ : ℂ) • pauliSigma a := by
  have hr : raiseMatrix 1 1
      = !![0, 1; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [raiseMatrix]
  have h1 := spinMatrix_raise 1
  have h2 := spinMatrix_lower 1
  rw [hr] at h1 h2
  have h0 : spinMatrix 1 0 = (2⁻¹ : ℂ) • pauliSigma 0 := by
    have h : (2 : ℂ) • spinMatrix 1 0 = !![0, 1; 0, 0] + (!![0, 1; 0, 0] : Matrix _ _ ℂ)ᴴ := by
      rw [← h2, ← h1]
      module
    have e : !![0, 1; 0, 0] + (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = pauliSigma 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pauliSigma]
    rw [← e, ← h, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  fin_cases a
  · exact h0
  · have h : (2 * Complex.I) • spinMatrix 1 1
        = !![0, 1; 0, 0] - (!![0, 1; 0, 0] : Matrix _ _ ℂ)ᴴ := by
      rw [← h2, ← h1]
      module
    have e : !![0, 1; 0, 0] - (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ
        = Complex.I • pauliSigma 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pauliSigma]
    rw [e] at h
    have h' := congrArg (fun M => (2 * Complex.I)⁻¹ • M) h
    simp only [smul_smul] at h'
    rw [inv_mul_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero), one_smul, mul_inv,
      mul_assoc, inv_mul_cancel₀ Complex.I_ne_zero, mul_one] at h'
    exact h'
  · simp only [Fin.reduceFinMk]
    rw [spinMatrix_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliSigma]
    norm_num

/-! ### Spins on the sites -/

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The operators of the spins `n/2` on the sites `Λ`. -/
abbrev SpinOp (Λ : Type*) (n : ℕ) := Op fun _ : Λ => Fin (n + 1)

/-- The operator `S_x^a`: the component `a` of the spin at the site `x`. -/
noncomputable def spin (n : ℕ) (x : Λ) (a : Fin 3) : SpinOp Λ n := onSite x (spinMatrix n a)

variable (n : ℕ) {x y : Λ}

/-- The spin operators are Hermitian. -/
theorem isHermitian_spin (x : Λ) (a : Fin 3) : (spin n x a).IsHermitian := by
  change star (spin n x a) = spin n x a
  rw [spin, ← map_star, star_eq_conjTranspose, (isHermitian_spinMatrix n a).eq]

/-- Spins at different sites commute. -/
theorem spin_commute (h : x ≠ y) (a b : Fin 3) : Commute (spin n x a) (spin n y b) :=
  (isSupportedOn_onSite x _).commute (isSupportedOn_onSite y _) (disjoint_singleton.2 h)

/-- `[S_x^x, S_x^y] = i S_x^z`. -/
theorem spin_lie₀₁ (x : Λ) :
    spin n x 0 * spin n x 1 - spin n x 1 * spin n x 0 = Complex.I • spin n x 2 := by
  simp only [spin, ← map_mul, ← map_sub, ← map_smul, spinMatrix_lie₀₁]

/-- `[S_x^y, S_x^z] = i S_x^x`. -/
theorem spin_lie₁₂ (x : Λ) :
    spin n x 1 * spin n x 2 - spin n x 2 * spin n x 1 = Complex.I • spin n x 0 := by
  simp only [spin, ← map_mul, ← map_sub, ← map_smul, spinMatrix_lie₁₂]

/-- `[S_x^z, S_x^x] = i S_x^y`. -/
theorem spin_lie₂₀ (x : Λ) :
    spin n x 2 * spin n x 0 - spin n x 0 * spin n x 2 = Complex.I • spin n x 1 := by
  simp only [spin, ← map_mul, ← map_sub, ← map_smul, spinMatrix_lie₂₀]

/-- The scalar product `S_x · S_y`. -/
noncomputable def spinDot (x y : Λ) : SpinOp Λ n := ∑ a, spin n x a * spin n y a

/-- `S_x · S_x = s (s + 1)`. -/
theorem spinDot_self (x : Λ) : spinDot n x x = ((n / 2 * (n / 2 + 1) : ℝ) : ℂ) • 1 := by
  simp only [spinDot, spin, ← map_mul, ← map_sum, sum_spinMatrix_mul_self, map_smul, map_one]

/-- `S_x · S_y = S_y · S_x`. -/
theorem spinDot_comm (x y : Λ) : spinDot n x y = spinDot n y x := by
  rcases eq_or_ne x y with rfl | h
  · rfl
  · exact sum_congr rfl fun a _ => (spin_commute n h a a).eq

/-- `S_x · S_y` is Hermitian. -/
theorem isHermitian_spinDot (x y : Λ) : (spinDot n x y).IsHermitian := by
  change (spinDot n x y)ᴴ = spinDot n x y
  conv_rhs => rw [spinDot_comm n x y]
  rw [spinDot, spinDot, conjTranspose_sum]
  exact sum_congr rfl fun a _ => by
    rw [conjTranspose_mul, (isHermitian_spin n x a).eq, (isHermitian_spin n y a).eq]

/-- The component `a` of the total spin of the sites in `X`. -/
noncomputable def totalSpin (X : Finset Λ) (a : Fin 3) : SpinOp Λ n := ∑ x ∈ X, spin n x a

/-- The total spin is Hermitian. -/
theorem isHermitian_totalSpin (X : Finset Λ) (a : Fin 3) : (totalSpin n X a).IsHermitian := by
  change (totalSpin n X a)ᴴ = totalSpin n X a
  rw [totalSpin, conjTranspose_sum]
  exact sum_congr rfl fun x _ => (isHermitian_spin n x a).eq

/-- The commutator of the total spin with the spin of one of its sites is the commutator at that
site. -/
theorem totalSpin_lie_spin {X : Finset Λ} (hx : x ∈ X) (a b : Fin 3) :
    totalSpin n X a * spin n x b - spin n x b * totalSpin n X a
      = spin n x a * spin n x b - spin n x b * spin n x a := by
  rw [totalSpin, sum_mul, mul_sum, ← sum_sub_distrib]
  exact sum_eq_single x (fun y _ hy => sub_eq_zero.2 (spin_commute n hy a b).eq)
    (fun h => absurd hx h)

/-- The commutator of two components of the total spin is the sum of the commutators at the
sites. -/
private theorem totalSpin_lie_of_site (X : Finset Λ) {a b c : Fin 3}
    (h : ∀ x : Λ, spin n x a * spin n x b - spin n x b * spin n x a = Complex.I • spin n x c) :
    totalSpin n X a * totalSpin n X b - totalSpin n X b * totalSpin n X a
      = Complex.I • totalSpin n X c := by
  rw [totalSpin.eq_def n X b, mul_sum, sum_mul, ← sum_sub_distrib, totalSpin.eq_def n X c,
    smul_sum]
  exact sum_congr rfl fun x hx => by rw [totalSpin_lie_spin n hx, h x]

/-- `[S_X^x, S_X^y] = i S_X^z`. -/
theorem totalSpin_lie₀₁ (X : Finset Λ) :
    totalSpin n X 0 * totalSpin n X 1 - totalSpin n X 1 * totalSpin n X 0
      = Complex.I • totalSpin n X 2 := totalSpin_lie_of_site n X (spin_lie₀₁ n)

/-- `[S_X^y, S_X^z] = i S_X^x`. -/
theorem totalSpin_lie₁₂ (X : Finset Λ) :
    totalSpin n X 1 * totalSpin n X 2 - totalSpin n X 2 * totalSpin n X 1
      = Complex.I • totalSpin n X 0 := totalSpin_lie_of_site n X (spin_lie₁₂ n)

/-- `[S_X^z, S_X^x] = i S_X^y`. -/
theorem totalSpin_lie₂₀ (X : Finset Λ) :
    totalSpin n X 2 * totalSpin n X 0 - totalSpin n X 0 * totalSpin n X 2
      = Complex.I • totalSpin n X 1 := totalSpin_lie_of_site n X (spin_lie₂₀ n)

/-- **Rotation invariance**: the total spin commutes with `S_x · S_y`. -/
theorem totalSpin_commute_spinDot (a : Fin 3) (x y : Λ) :
    Commute (totalSpin n univ a) (spinDot n x y) := by
  have key : ∀ b, totalSpin n univ a * (spin n x b * spin n y b)
      - spin n x b * spin n y b * totalSpin n univ a
      = (spin n x a * spin n x b - spin n x b * spin n x a) * spin n y b
        + spin n x b * (spin n y a * spin n y b - spin n y b * spin n y a) := by
    intro b
    rw [← totalSpin_lie_spin n (mem_univ x), ← totalSpin_lie_spin n (mem_univ y)]
    noncomm_ring
  have swap : ∀ (z : Λ) {a b c : Fin 3},
      spin n z a * spin n z b - spin n z b * spin n z a = Complex.I • spin n z c →
      spin n z b * spin n z a - spin n z a * spin n z b = -(Complex.I • spin n z c) :=
    fun z a b c h => by rw [← h, neg_sub]
  rw [commute_iff_eq, ← sub_eq_zero, spinDot, mul_sum, sum_mul, ← sum_sub_distrib]
  simp only [key, Fin.sum_univ_three]
  fin_cases a <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sub_self, spin_lie₀₁, spin_lie₁₂,
      spin_lie₂₀, swap _ (spin_lie₀₁ n _), swap _ (spin_lie₁₂ n _), swap _ (spin_lie₂₀ n _),
      smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, zero_mul, mul_zero, add_zero, zero_add] <;>
    abel

/-! ### Bounds for products of spins -/

/-- The sum of the squares of two components of a spin is at most `s (s + 1)`. -/
theorem posSemidef_spin_sq_add (x : Λ) {a b c : Fin 3}
    (habc : ∀ F : Fin 3 → SpinOp Λ n, ∑ i, F i = F a + F b + F c) :
    (((n / 2 * (n / 2 + 1) : ℝ) : ℂ) • 1
      - (spin n x a * spin n x a + spin n x b * spin n x b)).PosSemidef := by
  have hself := spinDot_self n x
  rw [spinDot, habc] at hself
  rw [← hself, add_sub_cancel_left]
  have h := posSemidef_conjTranspose_mul_self (spin n x c)
  rwa [(isHermitian_spin n x c).eq] at h

/-- `± (S_x^a S_y^a + S_x^b S_y^b) ≤ s (s + 1)` for two different sites and two different
components. -/
theorem posSemidef_transverse {x y : Λ} (hxy : x ≠ y) {e : ℝ} (he : e ^ 2 = 1)
    {a₁ a₂ c : Fin 3}
    (habc : ∀ F : Fin 3 → SpinOp Λ n, ∑ i, F i = F a₁ + F a₂ + F c) :
    (((n / 2 * (n / 2 + 1) : ℝ) : ℂ) • 1
      - (e : ℂ) • (spin n x a₁ * spin n y a₁ + spin n x a₂ * spin n y a₂)).PosSemidef := by
  have he' : (e : ℂ) * e = 1 := by rw [← Complex.ofReal_mul, ← sq, he, Complex.ofReal_one]
  have hsq : ∀ a : Fin 3, ((spin n x a - (e : ℂ) • spin n y a)
      * (spin n x a - (e : ℂ) • spin n y a)).PosSemidef := by
    intro a
    have hH : (spin n x a - (e : ℂ) • spin n y a)ᴴ = spin n x a - (e : ℂ) • spin n y a := by
      rw [conjTranspose_sub, conjTranspose_smul, (isHermitian_spin n x a).eq,
        (isHermitian_spin n y a).eq, Complex.star_def, Complex.conj_ofReal]
    have h := posSemidef_conjTranspose_mul_self (spin n x a - (e : ℂ) • spin n y a)
    rwa [hH] at h
  have hexp : ∀ a : Fin 3, (spin n x a - (e : ℂ) • spin n y a)
      * (spin n x a - (e : ℂ) • spin n y a)
      = spin n x a * spin n x a + spin n y a * spin n y a
        - (2 * e : ℂ) • (spin n x a * spin n y a) := by
    intro a
    have he2 : (e : ℂ) ^ 2 = 1 := by rw [sq, he']
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      (spin_commute n hxy.symm a a).eq]
    match_scalars <;> first | ring1 | linear_combination he2
  have h0 : ∀ z : Λ, (((n / 2 * (n / 2 + 1) : ℝ) : ℂ) • 1
      - (spin n z a₁ * spin n z a₁ + spin n z a₂ * spin n z a₂)).PosSemidef := fun z =>
    posSemidef_spin_sq_add n z habc
  have hpos := (((h0 x).add (h0 y)).add ((h0 x).add (h0 y))).add
    (((hsq a₁).add (hsq a₂)).add ((hsq a₁).add (hsq a₂)))
  have hid : ((n / 2 * (n / 2 + 1) : ℝ) : ℂ) • 1
      - (e : ℂ) • (spin n x a₁ * spin n y a₁ + spin n x a₂ * spin n y a₂)
      = (4⁻¹ : ℂ) • ((((n / 2 * (n / 2 + 1) : ℝ) : ℂ) • 1
            - (spin n x a₁ * spin n x a₁ + spin n x a₂ * spin n x a₂)
          + (((n / 2 * (n / 2 + 1) : ℝ) : ℂ) • 1
            - (spin n y a₁ * spin n y a₁ + spin n y a₂ * spin n y a₂))
          + (((n / 2 * (n / 2 + 1) : ℝ) : ℂ) • 1
            - (spin n x a₁ * spin n x a₁ + spin n x a₂ * spin n x a₂)
          + (((n / 2 * (n / 2 + 1) : ℝ) : ℂ) • 1
            - (spin n y a₁ * spin n y a₁ + spin n y a₂ * spin n y a₂))))
        + ((spin n x a₁ - (e : ℂ) • spin n y a₁) * (spin n x a₁ - (e : ℂ) • spin n y a₁)
          + (spin n x a₂ - (e : ℂ) • spin n y a₂) * (spin n x a₂ - (e : ℂ) • spin n y a₂)
          + ((spin n x a₁ - (e : ℂ) • spin n y a₁) * (spin n x a₁ - (e : ℂ) • spin n y a₁)
            + (spin n x a₂ - (e : ℂ) • spin n y a₂)
              * (spin n x a₂ - (e : ℂ) • spin n y a₂)))) := by
    rw [hexp, hexp]
    module
  rw [hid]
  have h4 : (4⁻¹ : ℂ) = ((4⁻¹ : ℝ) : ℂ) := by rw [Complex.ofReal_inv, Complex.ofReal_ofNat]
  exact hpos.smul (h4 ▸ Complex.zero_le_real.2 (inv_nonneg.2 zero_le_four))

/-! ### Basis states -/

/-- `S_x^z` on a basis state. -/
theorem spin_two_mulVec_ket (x : Λ) (σ : Λ → Fin (n + 1)) :
    spin n x 2 *ᵥ ket σ = ((n / 2 - (σ x : ℕ) : ℝ) : ℂ) • ket σ := by
  rw [spin, onSite_mulVec_ket, sum_eq_single (σ x)]
  · rw [spinMatrix_two, diagonal_apply_eq, Function.update_eq_self]
  · intro q _ hq
    rw [spinMatrix_two, diagonal_apply_ne _ hq, zero_smul]
  · simp

/-- `S_x^z` is diagonal in the basis of configurations. -/
theorem spin_two_eq_diagonal (x : Λ) :
    spin n x 2 = diagonal fun σ : Λ → Fin (n + 1) => ((n / 2 - (σ x : ℕ) : ℝ) : ℂ) := by
  ext σ τ
  have h := congrFun (spin_two_mulVec_ket n x τ) σ
  rw [ket, mulVec_single_one, col_apply] at h
  rw [h, Pi.smul_apply, smul_eq_mul, diagonal_apply, Pi.single_apply]
  split_ifs with hστ
  · rw [hστ, mul_one]
  · rw [mul_zero]

/-- The raising operator `S_x^+ = S_x^x + i S_x^y`. -/
noncomputable def ladderUp (x : Λ) : SpinOp Λ n := spin n x 0 + Complex.I • spin n x 1

/-- The lowering operator `S_x^- = S_x^x - i S_x^y`. -/
noncomputable def ladderDown (x : Λ) : SpinOp Λ n := spin n x 0 - Complex.I • spin n x 1

/-- `S_x^+` is the raising matrix at the site `x`. -/
theorem ladderUp_eq (x : Λ) : ladderUp n x = onSite x (raiseMatrix 1 n) := by
  simp only [ladderUp, spin, ← map_smul, ← map_add, spinMatrix_raise]

/-- `S_x^-` is the adjoint of the raising matrix at the site `x`. -/
theorem ladderDown_eq (x : Λ) : ladderDown n x = onSite x (raiseMatrix 1 n)ᴴ := by
  simp only [ladderDown, spin, ← map_smul, ← map_sub, spinMatrix_lower]

/-- `S_x · S_y = S_x^z S_y^z + (S_x^+ S_y^- + S_x^- S_y^+) / 2`. -/
theorem spinDot_eq_ladder (x y : Λ) :
    spinDot n x y = spin n x 2 * spin n y 2
      + (2⁻¹ : ℂ) • (ladderUp n x * ladderDown n y + ladderDown n x * ladderUp n y) := by
  have h : ladderUp n x * ladderDown n y + ladderDown n x * ladderUp n y
      = (2 : ℂ) • (spin n x 0 * spin n y 0 + spin n x 1 * spin n y 1) := by
    simp only [ladderUp, ladderDown, add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc,
      mul_smul_comm, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]
    match_scalars <;> ring_nf
    rw [Complex.I_sq]
    ring
  rw [h, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, spinDot, Fin.sum_univ_three]
  abel

/-- An entry of `S_x^+ S_y^-` vanishes unless it flips the two spins. -/
theorem hop_of_ladder_ne_zero {σ τ : Config fun _ : Λ => Fin (n + 1)} {x y : Λ}
    (hxy : x ≠ y) (h : (ladderUp n x * ladderDown n y) σ τ ≠ 0) :
    (∀ z, z ≠ x → z ≠ y → σ z = τ z) ∧ (σ x : ℕ) + 1 = τ x ∧ (τ y : ℕ) + 1 = σ y := by
  rw [Matrix.mul_apply] at h
  obtain ⟨ρ, -, hρ⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [ladderUp_eq, ladderDown_eq, onSite_apply, onSite_apply] at hρ
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hρ
  rw [ite_ne_right_iff] at h1 h2
  obtain ⟨hσρ, hr1⟩ := h1
  obtain ⟨hρτ, hr2⟩ := h2
  rw [raiseMatrix, ite_ne_right_iff] at hr1
  rw [conjTranspose_apply, star_ne_zero, raiseMatrix, ite_ne_right_iff] at hr2
  refine ⟨fun z hx hy => (hσρ z hx).trans (hρτ z hy), ?_, ?_⟩
  · rw [hr1.1, hρτ x hxy]
  · rw [hr2.1, hσρ y hxy.symm]

end PhysicsMath.CondensedMatter.QuantumSpins
