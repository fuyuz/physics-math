module

public import PhysicsMath.Mathematics.GaussianPolynomialZeros
public import PhysicsMath.QuantumMechanics.QuantumChaos.GaussianEnsembles
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Levels of a random matrix do not coincide

For every size `N` the probability that two levels of a matrix of the Gaussian unitary or
orthogonal ensemble coincide is zero. Degeneracies are not forbidden, but they need special
values of the entries: the discriminant `∏_{i<j} (E_j - E_i)²` is a polynomial in the entries
that is not zero.

## Physical assumptions
That the Hamiltonian of a complicated system behaves like a random matrix of a Gaussian ensemble
is a **statistical assumption**, an input (conjectured for quantum chaotic systems, not proved).
Everything that follows from it is exact.

## Main results
- `ae_injective_levels_unitary`, `ae_injective_levels_orthogonal`

## Not covered
The strength of the repulsion for `N > 2` (the joint density of the eigenvalues).

## References
- F. J. Dyson, *Statistical Theory of the Energy Levels of Complex Systems. I*, J. Math. Phys.
  **3**, 140 (1962)
-/

@[expose] public section

open MeasureTheory Matrix Finset MvPolynomial PhysicsMath.Mathematics

namespace PhysicsMath.QuantumMechanics.QuantumChaos

/-- `tr H^k = ∑ E_i^k` for a Hermitian matrix. -/
private theorem trace_pow_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (k : ℕ) :
    (H ^ k).trace = ∑ i, (hH.eigenvalues i : ℂ) ^ k := by
  conv_lhs => rw [hH.spectral_theorem]
  rw [← map_pow, Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self,
    Matrix.one_mul, diagonal_pow, trace_diagonal]
  rfl

/-- **The levels are almost surely different** if one matrix of the family has different
levels. -/
private theorem ae_injective_levels {κ : Type*} [Fintype κ] {N : ℕ}
    {M : κ → Matrix (Fin N) (Fin N) ℂ} (hM : ∀ k, (M k).IsHermitian) (g₀ : κ → ℝ)
    {d : Fin N → ℝ} (hd : Function.Injective d)
    (h₀ : gaussianMatrix M g₀ = diagonal fun i => (d i : ℂ)) :
    ∀ᵐ g ∂stdGaussianPi κ, Function.Injective (levels hM g) := by
  -- the discriminant as a polynomial in the coefficients
  set A : Matrix (Fin N) (Fin N) (MvPolynomial κ ℂ) :=
    ∑ k, (X k : MvPolynomial κ ℂ) • (M k).map (C : ℂ →+* MvPolynomial κ ℂ) with hA
  set T : Matrix (Fin N) (Fin N) (MvPolynomial κ ℂ) :=
    of fun i j => (A ^ (i.val + j.val)).trace with hT
  have hev : ∀ g : κ → ℝ, eval (fun k => (g k : ℂ)) T.det
      = (of fun i j : Fin N => (gaussianMatrix M g ^ (i.val + j.val)).trace).det := by
    intro g
    set φ := eval fun k => (g k : ℂ) with hφ
    have hAφ : φ.mapMatrix A = gaussianMatrix M g := by
      ext a b
      simp only [RingHom.mapMatrix_apply, map_apply, hA, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, map_sum, map_mul, gaussianMatrix_apply, hφ, eval_X, eval_C]
    rw [RingHom.map_det]
    congr 1
    ext i j
    rw [RingHom.mapMatrix_apply, map_apply, hT, of_apply, of_apply, ← hAφ, ← map_pow,
      AddMonoidHom.map_trace φ]
    rfl
  -- it is the square of a Vandermonde determinant
  have hdet : ∀ g : κ → ℝ, eval (fun k => (g k : ℂ)) T.det
      = (vandermonde fun i => (levels hM g i : ℂ)).det ^ 2 := by
    intro g
    set V := vandermonde fun i => (levels hM g i : ℂ) with hV
    have h : (of fun i j : Fin N => (gaussianMatrix M g ^ (i.val + j.val)).trace)
        = Vᵀ * V := by
      ext i j
      rw [of_apply, trace_pow_eq_sum_eigenvalues (isHermitian_gaussianMatrix hM g),
        Matrix.mul_apply]
      refine sum_congr rfl fun a _ => ?_
      rw [transpose_apply, hV, vandermonde_apply, vandermonde_apply, pow_add]
      rfl
    rw [hev, h, det_mul, det_transpose, sq]
  have hP : T.det ≠ 0 := by
    intro h
    have h1 : (of fun i j : Fin N => (gaussianMatrix M g₀ ^ (i.val + j.val)).trace)
        = (vandermonde fun i => (d i : ℂ))ᵀ * vandermonde fun i => (d i : ℂ) := by
      ext i j
      rw [of_apply, h₀, diagonal_pow, trace_diagonal, Matrix.mul_apply]
      refine sum_congr rfl fun a _ => ?_
      rw [transpose_apply, vandermonde_apply, vandermonde_apply, Pi.pow_apply, pow_add]
    have h2 := hev g₀
    rw [h, map_zero, h1, det_mul, det_transpose] at h2
    exact det_vandermonde_ne_zero_iff.2 (Complex.ofReal_injective.comp hd)
      (mul_self_eq_zero.1 h2.symm)
  filter_upwards [ae_eval_ne_zero_stdGaussianPi hP] with g hg
  rw [hdet] at hg
  have h := det_vandermonde_ne_zero_iff.1 (pow_ne_zero_iff two_ne_zero |>.1 hg)
  exact fun a b hab => h (congrArg Complex.ofReal hab)

/-- **The levels of the unitary ensemble are almost surely different.** -/
theorem ae_injective_levels_unitary (N : ℕ) :
    ∀ᵐ g ∂stdGaussianPi ((Fin N × Fin N) × Fin 2),
      Function.Injective (levels (isHermitian_unitaryBasis (ι := Fin N)) g) := by
  set c : ℝ := (2 * √(Fintype.card (Fin N)))⁻¹ with hc
  -- the coefficients of a diagonal matrix with different entries
  refine ae_injective_levels _ (fun k => if k.1.1 = k.1.2 ∧ k.2 = 0 then (k.1.1 : ℝ) else 0)
    (d := fun i => (i : ℝ) * (2 * c)) ?_ ?_
  · intro a b hab
    have : Nonempty (Fin N) := ⟨a⟩
    have hN : (0 : ℝ) < Fintype.card (Fin N) := Nat.cast_pos.2 Fintype.card_pos
    have hc0 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero
      (inv_ne_zero (mul_ne_zero two_ne_zero (Real.sqrt_pos.2 hN).ne'))
    exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ hc0 hab))
  · ext a b
    rw [gaussianMatrix_unitaryBasis_apply, diagonal_apply]
    rcases eq_or_ne a b with rfl | h
    · rw [ite_eq_left rfl]
      simp only [true_and, ↓reduceIte, one_ne_zero, and_false]
      rw [hc, div_eq_mul_inv]
      push_cast
      ring
    · rw [ite_eq_right h]
      simp [h, h.symm]

/-- **The levels of the orthogonal ensemble are almost surely different.** -/
theorem ae_injective_levels_orthogonal (N : ℕ) :
    ∀ᵐ g ∂stdGaussianPi (Fin N × Fin N),
      Function.Injective (levels (isHermitian_orthogonalBasis (ι := Fin N)) g) := by
  set c : ℝ := (√(2 * Fintype.card (Fin N)))⁻¹ with hc
  refine ae_injective_levels _ (fun k => if k.1 = k.2 then (k.1 : ℝ) else 0)
    (d := fun i => (i : ℝ) * (2 * c)) ?_ ?_
  · intro a b hab
    have : Nonempty (Fin N) := ⟨a⟩
    have hN : (0 : ℝ) < Fintype.card (Fin N) := Nat.cast_pos.2 Fintype.card_pos
    have hc0 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero
      (inv_ne_zero (Real.sqrt_pos.2 (mul_pos two_pos hN)).ne')
    exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ hc0 hab))
  · ext a b
    rw [gaussianMatrix_orthogonalBasis_apply, diagonal_apply]
    rcases eq_or_ne a b with rfl | h
    · rw [ite_eq_left rfl]
      simp only [↓reduceIte, hc, div_eq_mul_inv]
      push_cast
      ring
    · rw [ite_eq_right h]
      simp [h, h.symm]

end PhysicsMath.QuantumMechanics.QuantumChaos
