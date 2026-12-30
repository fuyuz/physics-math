module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The Gaussian ensembles of random Hamiltonians

The Hamiltonian is a matrix `H(g) = ∑_k g_k M_k` with independent standard Gaussian variables
`g_k` and fixed Hermitian matrices `M_k`:
* **orthogonal ensemble** (with time reversal symmetry, `SymmetryClasses`): `H = (G + Gᵀ)/√(2N)`
  for a matrix `G` of independent standard Gaussian variables: real symmetric, with independent
  entries of variance `1/N` off the diagonal and `2/N` on it;
* **unitary ensemble** (without it): `H = (G + G†)/√(2N)` for complex `G` with `E |G_ij|² = 1`:
  Hermitian with `E |H_ij|² = 1/N`.

Here the matrices `M_k` of the two ensembles and their algebra. The second moments of the entries
are in `GaussianCovariances`; that neither ensemble has a preferred basis is in
`GaussianInvariance`.

## Physical assumptions
That the Hamiltonian of a complicated system behaves like a matrix of one of these ensembles is a
**statistical assumption**, an input (conjectured for quantum systems whose classical motion is
chaotic, not proved). Everything that follows from it is exact.

## Main definitions
- `gaussianMatrix`, `orthogonalBasis`, `unitaryBasis`: the two ensembles
- `levels hM g`: the eigenvalues of `H = ∑_k g_k M_k`

## Main results
- `gaussianMatrix_orthogonalBasis_apply`, `gaussianMatrix_unitaryBasis_apply`: the entries
- `isHermitian_gaussianMatrix`
- `sum_orthogonalBasis_mul_mul`, `sum_unitaryBasis_mul_mul`: `∑_k M_k X M_k`

## Not covered
The symplectic ensemble; other distributions of the entries (universality); the joint density of
the eigenvalues.

## References
- E. P. Wigner, *Characteristic Vectors of Bordered Matrices With Infinite Dimensions*,
  Ann. Math. **62**, 548 (1955)
- F. J. Dyson, *Statistical Theory of the Energy Levels of Complex Systems. I*, J. Math. Phys.
  **3**, 140 (1962)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexConjugate

namespace PhysicsMath.QuantumMechanics.QuantumChaos

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The random matrix `∑_k g_k M_k`. -/
noncomputable def gaussianMatrix (M : κ → Matrix ι ι ℂ) (g : κ → ℝ) : Matrix ι ι ℂ :=
  ∑ k, (g k : ℂ) • M k

/-- The matrices of the **Gaussian orthogonal ensemble**, `(E_ab + E_ba)/√(2N)`. -/
noncomputable def orthogonalBasis (k : ι × ι) : Matrix ι ι ℂ :=
  ((√(2 * Fintype.card ι))⁻¹ : ℝ) • (single k.1 k.2 1 + single k.2 k.1 1)

/-- The matrices of the **Gaussian unitary ensemble**: `(E_ab + E_ba)/(2√N)` for the real part and
`i (E_ab - E_ba)/(2√N)` for the imaginary part of the variable `G_ab`. -/
noncomputable def unitaryBasis (k : (ι × ι) × Fin 2) : Matrix ι ι ℂ :=
  ((2 * √(Fintype.card ι))⁻¹ : ℝ) •
    ![single k.1.1 k.1.2 1 + single k.1.2 k.1.1 1,
      Complex.I • (single k.1.1 k.1.2 1 - single k.1.2 k.1.1 1)] k.2

omit [Fintype ι] [DecidableEq ι] in
theorem gaussianMatrix_apply (M : κ → Matrix ι ι ℂ) (g : κ → ℝ) (a b : ι) :
    gaussianMatrix M g a b = ∑ k, (g k : ℂ) * M k a b := by
  simp [gaussianMatrix, Matrix.sum_apply]

private theorem sum_mul_single_apply (g : ι × ι → ℝ) (c : ℂ) (a b : ι) :
    ∑ k : ι × ι, (g k : ℂ) * (c * (single k.1 k.2 (1 : ℂ) : Matrix ι ι ℂ) a b)
      = g (a, b) * c := by
  rw [Fintype.sum_eq_single (a, b)]
  · simp
  · rintro ⟨x, y⟩ h
    rw [single_apply_of_ne, mul_zero, mul_zero]
    rintro ⟨rfl, rfl⟩
    exact h rfl

private theorem sum_mul_single_apply' (g : ι × ι → ℝ) (c : ℂ) (a b : ι) :
    ∑ k : ι × ι, (g k : ℂ) * (c * (single k.2 k.1 (1 : ℂ) : Matrix ι ι ℂ) a b)
      = g (b, a) * c := by
  rw [Fintype.sum_eq_single (b, a)]
  · simp
  · rintro ⟨x, y⟩ h
    rw [single_apply_of_ne, mul_zero, mul_zero]
    rintro ⟨rfl, rfl⟩
    exact h rfl

/-- The entries of the orthogonal ensemble: `H_ab = (g_ab + g_ba)/√(2N)`, a real number. -/
theorem gaussianMatrix_orthogonalBasis_apply (g : ι × ι → ℝ) (a b : ι) :
    gaussianMatrix orthogonalBasis g a b
      = ((g (a, b) + g (b, a)) / √(2 * Fintype.card ι) : ℝ) := by
  rw [gaussianMatrix_apply]
  simp only [orthogonalBasis, Matrix.smul_apply, Matrix.add_apply, Complex.real_smul, mul_add,
    sum_add_distrib, sum_mul_single_apply, sum_mul_single_apply']
  push_cast
  ring

/-- The entries of the unitary ensemble:
`H_ab = (g_ab0 + g_ba0 + i (g_ab1 - g_ba1))/(2√N)`. -/
theorem gaussianMatrix_unitaryBasis_apply (g : (ι × ι) × Fin 2 → ℝ) (a b : ι) :
    gaussianMatrix unitaryBasis g a b
      = ((g ((a, b), 0) + g ((b, a), 0) : ℝ)
          + Complex.I * (g ((a, b), 1) - g ((b, a), 1) : ℝ)) / (2 * √(Fintype.card ι) : ℝ) := by
  rw [gaussianMatrix_apply, Fintype.sum_prod_type_right, Fin.sum_univ_two]
  simp only [unitaryBasis, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Complex.real_smul, smul_eq_mul]
  have h0 : ∀ k : ι × ι, (g (k, 0) : ℂ) * (((2 * √(Fintype.card ι))⁻¹ : ℝ)
        * ((single k.1 k.2 (1 : ℂ) : Matrix ι ι ℂ) a b
          + (single k.2 k.1 (1 : ℂ) : Matrix ι ι ℂ) a b))
      = (g (k, 0) : ℂ) * (((2 * √(Fintype.card ι))⁻¹ : ℝ)
          * (single k.1 k.2 (1 : ℂ) : Matrix ι ι ℂ) a b)
        + (g (k, 0) : ℂ) * (((2 * √(Fintype.card ι))⁻¹ : ℝ)
          * (single k.2 k.1 (1 : ℂ) : Matrix ι ι ℂ) a b) := fun k => by ring
  have h1 : ∀ k : ι × ι, (g (k, 1) : ℂ) * (((2 * √(Fintype.card ι))⁻¹ : ℝ)
        * (Complex.I * ((single k.1 k.2 (1 : ℂ) : Matrix ι ι ℂ) a b
          - (single k.2 k.1 (1 : ℂ) : Matrix ι ι ℂ) a b)))
      = (g (k, 1) : ℂ) * ((((2 * √(Fintype.card ι))⁻¹ : ℝ) * Complex.I)
          * (single k.1 k.2 (1 : ℂ) : Matrix ι ι ℂ) a b)
        - (g (k, 1) : ℂ) * ((((2 * √(Fintype.card ι))⁻¹ : ℝ) * Complex.I)
          * (single k.2 k.1 (1 : ℂ) : Matrix ι ι ℂ) a b) := fun k => by ring
  simp only [h0, h1, sum_add_distrib, sum_sub_distrib]
  rw [sum_mul_single_apply (fun k => g (k, 0)), sum_mul_single_apply' (fun k => g (k, 0)),
    sum_mul_single_apply (fun k => g (k, 1)), sum_mul_single_apply' (fun k => g (k, 1))]
  push_cast
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- The matrices of both ensembles are Hermitian, so `H` is Hermitian. -/
theorem isHermitian_gaussianMatrix {M : κ → Matrix ι ι ℂ} (hM : ∀ k, (M k).IsHermitian)
    (g : κ → ℝ) : (gaussianMatrix M g).IsHermitian := by
  unfold Matrix.IsHermitian gaussianMatrix
  rw [conjTranspose_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [conjTranspose_smul, (hM k).eq, Complex.star_def, Complex.conj_ofReal]

theorem isHermitian_orthogonalBasis (k : ι × ι) : (orthogonalBasis k).IsHermitian := by
  unfold Matrix.IsHermitian orthogonalBasis
  rw [conjTranspose_smul, star_trivial, conjTranspose_add, conjTranspose_single,
    conjTranspose_single, star_one, add_comm]

theorem isHermitian_unitaryBasis (k : (ι × ι) × Fin 2) : (unitaryBasis k).IsHermitian := by
  obtain ⟨⟨a, b⟩, t⟩ := k
  unfold Matrix.IsHermitian unitaryBasis
  rw [conjTranspose_smul, star_trivial]
  congr 1
  fin_cases t
  · simp [conjTranspose_add, add_comm]
  · simp [conjTranspose_smul, conjTranspose_sub, ← smul_neg]

/-! ### The sums `∑_k M_k X M_k` -/

private theorem sum_single_mul_mul_single (X : Matrix ι ι ℂ) :
    ∑ k : ι × ι, single k.1 k.2 (1 : ℂ) * X * single k.2 k.1 1 = X.trace • 1 := by
  simp only [single_mul_mul_single, one_mul, mul_one]
  rw [Fintype.sum_prod_type]
  ext a b
  simp only [Matrix.sum_apply, single_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace,
    diag_apply]
  rcases eq_or_ne a b with rfl | h
  · simp [sum_ite_eq']
  · simp [ite_and, h, sum_ite_eq']

private theorem sum_single_mul_mul_single_self (X : Matrix ι ι ℂ) :
    ∑ k : ι × ι, single k.1 k.2 (1 : ℂ) * X * single k.1 k.2 1 = Xᵀ := by
  simp only [single_mul_mul_single, one_mul, mul_one]
  rw [Fintype.sum_prod_type]
  ext a b
  simp only [Matrix.sum_apply, single_apply, transpose_apply, ite_and]
  rw [sum_eq_single a]
  · simp
  · intro x _ hx
    simp [hx]
  · simp

omit [DecidableEq ι] in
private theorem sum_swap_pair (f : ι → ι → Matrix ι ι ℂ) :
    ∑ k : ι × ι, f k.2 k.1 = ∑ k : ι × ι, f k.1 k.2 :=
  Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ fun _ => rfl

/-- `∑_k M_k X M_k = (tr X + Xᵀ)/N` for the orthogonal ensemble. -/
theorem sum_orthogonalBasis_mul_mul (X : Matrix ι ι ℂ) :
    ∑ k, orthogonalBasis k * X * orthogonalBasis k
      = (Fintype.card ι : ℂ)⁻¹ • (X.trace • 1 + Xᵀ) := by
  have hc : (((√(2 * Fintype.card ι))⁻¹ : ℝ) : ℂ) * ((√(2 * Fintype.card ι))⁻¹ : ℝ)
      = (Fintype.card ι : ℂ)⁻¹ * (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
    push_cast
    ring
  have h : ∀ k : ι × ι, orthogonalBasis k * X * orthogonalBasis k
      = ((Fintype.card ι : ℂ)⁻¹ * (2 : ℂ)⁻¹) •
        (single k.1 k.2 1 * X * single k.1 k.2 1 + single k.1 k.2 1 * X * single k.2 k.1 1
          + single k.2 k.1 1 * X * single k.1 k.2 1
          + single k.2 k.1 1 * X * single k.2 k.1 1) := fun k => by
    rw [orthogonalBasis, ← Complex.coe_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      smul_smul, hc]
    congr 1
    simp only [Matrix.add_mul, Matrix.mul_add]
    abel
  simp only [h, ← smul_sum, sum_add_distrib]
  rw [sum_swap_pair fun a b => single a b 1 * X * single a b 1,
    sum_swap_pair fun a b => single a b 1 * X * single b a 1,
    sum_single_mul_mul_single, sum_single_mul_mul_single_self, mul_smul]
  congr 1
  module

/-- `∑_k M_k X M_k = tr X / N` for the unitary ensemble. -/
theorem sum_unitaryBasis_mul_mul (X : Matrix ι ι ℂ) :
    ∑ k, unitaryBasis k * X * unitaryBasis k = (Fintype.card ι : ℂ)⁻¹ • (X.trace • 1) := by
  have hc : (((2 * √(Fintype.card ι))⁻¹ : ℝ) : ℂ) * ((2 * √(Fintype.card ι))⁻¹ : ℝ)
      = (Fintype.card ι : ℂ)⁻¹ * (4 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, mul_mul_mul_comm,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    push_cast
    ring
  have h : ∀ k : ι × ι, ∑ t, unitaryBasis (k, t) * X * unitaryBasis (k, t)
      = ((Fintype.card ι : ℂ)⁻¹ * (2 : ℂ)⁻¹) •
        (single k.1 k.2 1 * X * single k.2 k.1 1
          + single k.2 k.1 1 * X * single k.1 k.2 1) := fun k => by
    have h2 : (Fintype.card ι : ℂ)⁻¹ * (2 : ℂ)⁻¹
        = (Fintype.card ι : ℂ)⁻¹ * (4 : ℂ)⁻¹ * 2 := by ring
    rw [Fin.sum_univ_two, h2]
    simp only [unitaryBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ← Complex.coe_smul, smul_mul_assoc, mul_smul_comm,
      smul_smul, hc]
    have hI : (((2 * √(Fintype.card ι))⁻¹ : ℝ) : ℂ) * Complex.I
          * ((((2 * √(Fintype.card ι))⁻¹ : ℝ) : ℂ) * Complex.I)
        = -((Fintype.card ι : ℂ)⁻¹ * (4 : ℂ)⁻¹) := by
      rw [mul_mul_mul_comm, hc, Complex.I_mul_I, mul_neg_one]
    rw [hI, neg_smul, ← sub_eq_add_neg, ← smul_sub,
      mul_smul ((Fintype.card ι : ℂ)⁻¹ * (4 : ℂ)⁻¹) 2]
    congr 1
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, two_smul]
    abel
  rw [Fintype.sum_prod_type]
  simp only [h, ← smul_sum, sum_add_distrib]
  rw [sum_swap_pair fun a b => single a b 1 * X * single b a 1,
    sum_single_mul_mul_single, mul_smul]
  congr 1
  module

/-! ### The energy levels -/

/-- The energy levels: the eigenvalues of the Gaussian matrix `H = ∑_k g_k M_k`. -/
noncomputable def levels {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {M : κ → Matrix ι ι ℂ} (hM : ∀ k, (M k).IsHermitian) (g : κ → ℝ) : ι → ℝ :=
  (isHermitian_gaussianMatrix hM g).eigenvalues

end PhysicsMath.QuantumMechanics.QuantumChaos
