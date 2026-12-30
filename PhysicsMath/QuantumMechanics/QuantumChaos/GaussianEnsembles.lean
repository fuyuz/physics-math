module

public import PhysicsMath.Mathematics.GaussianIsometry
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# The Gaussian ensembles of random Hamiltonians

The Hamiltonian is a matrix `H(g) = ∑_k g_k M_k` with independent standard Gaussian variables
`g_k` and fixed Hermitian matrices `M_k`:
* **orthogonal ensemble** (with time reversal symmetry, `SymmetryClasses`): `H = (G + Gᵀ)/√(2N)`
  for a matrix `G` of independent standard Gaussian variables: real symmetric, with independent
  entries of variance `1/N` off the diagonal and `2/N` on it;
* **unitary ensemble** (without it): `H = (G + G†)/√(2N)` for complex `G` with `E |G_ij|² = 1`:
  Hermitian with `E |H_ij|² = 1/N`.

Neither has a preferred basis: the statistics do not change under `H → U H U†` with orthogonal,
or unitary, `U`.

## Physical assumptions
That the Hamiltonian of a complicated system behaves like a matrix of one of these ensembles is a
**statistical assumption**, an input (conjectured for quantum systems whose classical motion is
chaotic, not proved). Everything that follows from it is exact.

## Main definitions
- `gaussianMatrix`, `orthogonalBasis`, `unitaryBasis`: the two ensembles

## Main results
- `gaussianMatrix_orthogonalBasis_apply`, `gaussianMatrix_unitaryBasis_apply`: the entries
- `integral_apply_mul_apply_orthogonal`, `integral_apply_mul_apply_unitary`: the covariances
- `iIndepFun_orthogonal_entries`: the entries `H_ij`, `i ≤ j`, are independent
- `integral_orthogonal_conj`, `integral_unitary_conj`: no basis is preferred
- `integral_trace_sq_orthogonal`, `integral_trace_sq_unitary`: `E tr H²` is `N + 1` and `N`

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

open MeasureTheory ProbabilityTheory Matrix Finset PhysicsMath.Mathematics
open scoped Kronecker ComplexConjugate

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

/-! ### Second moments -/

omit [Fintype ι] [DecidableEq ι] in
theorem integrable_apply_mul_apply (M : κ → Matrix ι ι ℂ) (a b c d : ι) :
    Integrable (fun g => gaussianMatrix M g a b * gaussianMatrix M g c d)
      (stdGaussianPi κ) := by
  have h : ∀ g : κ → ℝ, gaussianMatrix M g a b * gaussianMatrix M g c d
      = ∑ k, ∑ l, ((g k * g l : ℝ) : ℂ) * (M k a b * M l c d) := fun g => by
    rw [gaussianMatrix_apply, gaussianMatrix_apply, sum_mul_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    push_cast
    ring
  simp only [h]
  exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    ((integrable_eval_mul_eval_stdGaussianPi k l).ofReal (𝕜 := ℂ)).mul_const _

omit [Fintype ι] [DecidableEq ι] in
/-- `E H_ab H_cd = ∑_k (M_k)_ab (M_k)_cd`. -/
theorem integral_apply_mul_apply (M : κ → Matrix ι ι ℂ) (a b c d : ι) :
    ∫ g, gaussianMatrix M g a b * gaussianMatrix M g c d ∂stdGaussianPi κ
      = ∑ k, M k a b * M k c d := by
  classical
  have h : ∀ g : κ → ℝ, gaussianMatrix M g a b * gaussianMatrix M g c d
      = ∑ k, ∑ l, ((g k * g l : ℝ) : ℂ) * (M k a b * M l c d) := fun g => by
    rw [gaussianMatrix_apply, gaussianMatrix_apply, sum_mul_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    push_cast
    ring
  have hi : ∀ k l : κ, Integrable (fun g : κ → ℝ => ((g k * g l : ℝ) : ℂ)
      * (M k a b * M l c d)) (stdGaussianPi κ) := fun k l =>
    ((integrable_eval_mul_eval_stdGaussianPi k l).ofReal (𝕜 := ℂ)).mul_const _
  simp only [h]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi k l]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => hi k l]
  simp only [integral_mul_const, integral_complex_ofReal, integral_eval_mul_eval_stdGaussianPi,
    apply_ite, Complex.ofReal_one, Complex.ofReal_zero, ite_mul, one_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true]

omit [DecidableEq ι] in
/-- `(∑_k M_k X M_k)_ad = ∑_{b,c} X_bc ∑_k (M_k)_ab (M_k)_cd`. -/
private theorem sum_mul_mul_apply (M : κ → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) (a d : ι) :
    (∑ k, M k * X * M k) a d = ∑ b, ∑ c, X b c * ∑ k, M k a b * M k c d := by
  simp only [Matrix.sum_apply, Matrix.mul_apply, sum_mul]
  have h : ∀ b, ∑ c, X b c * ∑ k, M k a b * M k c d
      = ∑ k, ∑ c, X b c * (M k a b * M k c d) := fun b => by
    simp only [mul_sum]
    exact sum_comm
  simp only [h]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring

/-- `E H_ab H_cd` from the matrices `∑_k M_k E_bc M_k`. -/
private theorem sum_apply_mul_apply (M : κ → Matrix ι ι ℂ) (a b c d : ι) :
    ∑ k, M k a b * M k c d = (∑ k, M k * single b c (1 : ℂ) * M k) a d := by
  rw [sum_mul_mul_apply, Fintype.sum_eq_single b, Fintype.sum_eq_single c]
  · simp
  · intro y hy
    rw [single_apply_of_ne _ _ _ _ _ (fun h => hy h.2.symm), zero_mul]
  · intro x hx
    exact sum_eq_zero fun y _ => by
      rw [single_apply_of_ne _ _ _ _ _ (fun h => hx h.1.symm), zero_mul]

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

/-- **The covariances of the orthogonal ensemble**:
`E H_ab H_cd = (δ_ac δ_bd + δ_ad δ_bc)/N`. -/
theorem integral_apply_mul_apply_orthogonal (a b c d : ι) :
    ∫ g, gaussianMatrix orthogonalBasis g a b * gaussianMatrix orthogonalBasis g c d
        ∂stdGaussianPi (ι × ι)
      = ((if a = d ∧ b = c then 1 else 0) + if a = c ∧ b = d then 1 else 0)
        / Fintype.card ι := by
  rw [integral_apply_mul_apply, sum_apply_mul_apply, sum_orthogonalBasis_mul_mul,
    div_eq_inv_mul]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, transpose_apply, single_apply,
    smul_eq_mul]
  congr 1
  rcases eq_or_ne b c with rfl | h
  · by_cases h1 : a = b <;> by_cases h2 : b = d <;> simp [h1, h2, eq_comm]
  · simp [trace_single_eq_of_ne _ _ _ h, h, and_comm, eq_comm]

/-- **The covariances of the unitary ensemble**: `E H_ab H_cd = δ_ad δ_bc / N`. -/
theorem integral_apply_mul_apply_unitary (a b c d : ι) :
    ∫ g, gaussianMatrix unitaryBasis g a b * gaussianMatrix unitaryBasis g c d
        ∂stdGaussianPi ((ι × ι) × Fin 2)
      = (if a = d ∧ b = c then 1 else 0) / Fintype.card ι := by
  rw [integral_apply_mul_apply, sum_apply_mul_apply, sum_unitaryBasis_mul_mul,
    div_eq_inv_mul]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  congr 1
  rcases eq_or_ne b c with rfl | h
  · simp
  · simp [trace_single_eq_of_ne _ _ _ h, h]

private theorem integral_trace_sq (M : κ → Matrix ι ι ℂ) :
    ∫ g, (gaussianMatrix M g * gaussianMatrix M g).trace ∂stdGaussianPi κ
      = (∑ k, M k * 1 * M k).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_one, Matrix.sum_apply, Matrix.mul_apply]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    integrable_apply_mul_apply M a b b a]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => integrable_apply_mul_apply M a b b a,
    sum_comm (s := univ (α := κ))]
  exact sum_congr rfl fun b _ => integral_apply_mul_apply M a b b a

/-- `E tr H² = N + 1` in the orthogonal ensemble. -/
theorem integral_trace_sq_orthogonal [Nonempty ι] :
    ∫ g, (gaussianMatrix orthogonalBasis g * gaussianMatrix orthogonalBasis g).trace
        ∂stdGaussianPi (ι × ι) = Fintype.card ι + 1 := by
  have h : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [integral_trace_sq, sum_orthogonalBasis_mul_mul, transpose_one, trace_smul, trace_add,
    trace_smul, trace_one, smul_eq_mul, smul_eq_mul]
  field_simp

/-- `E tr H² = N` in the unitary ensemble. -/
theorem integral_trace_sq_unitary :
    ∫ g, (gaussianMatrix unitaryBasis g * gaussianMatrix unitaryBasis g).trace
        ∂stdGaussianPi ((ι × ι) × Fin 2) = Fintype.card ι := by
  rw [integral_trace_sq, sum_unitaryBasis_mul_mul, trace_smul, trace_smul, trace_one,
    smul_eq_mul, smul_eq_mul]
  rcases eq_or_ne (Fintype.card ι : ℂ) 0 with h | h
  · rw [h, mul_zero, mul_zero]
  · rw [inv_mul_cancel_left₀ h]

/-! ### Independence of the entries -/

/-- **The entries `H_ab`, `a ≤ b`, of the orthogonal ensemble are independent.** -/
theorem iIndepFun_orthogonal_entries [LinearOrder ι] :
    iIndepFun (fun (e : {e : ι × ι // e.1 ≤ e.2}) (g : ι × ι → ℝ) =>
      (gaussianMatrix orthogonalBasis g e.1.1 e.1.2).re) (stdGaussianPi (ι × ι)) := by
  have h2 : HasGaussianLaw (WithLp.toLp 2 : (ι × ι → ℝ) → EuclideanSpace ℝ (ι × ι))
      (stdGaussianPi (ι × ι)) := by
    have : IsGaussian ((stdGaussianPi (ι × ι)).map (WithLp.toLp 2)) := by
      rw [map_pi_eq_stdGaussian]
      infer_instance
    exact IsGaussian.hasGaussianLaw (by fun_prop)
  have hid : HasGaussianLaw (fun g : ι × ι → ℝ => g) (stdGaussianPi (ι × ι)) :=
    h2.map_fun (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι × ι => ℝ).toContinuousLinearMap
  set L : (ι × ι → ℝ) →L[ℝ] ({e : ι × ι // e.1 ≤ e.2} → ℝ) :=
    ContinuousLinearMap.pi fun e => (√(2 * Fintype.card ι))⁻¹ •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × ι => ℝ) (e.1.1, e.1.2)
        + ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × ι => ℝ) (e.1.2, e.1.1)) with hL
  have hX : ∀ (e : {e : ι × ι // e.1 ≤ e.2}) (g : ι × ι → ℝ),
      (gaussianMatrix orthogonalBasis g e.1.1 e.1.2).re = L g e := fun e g => by
    rw [gaussianMatrix_orthogonalBasis_apply, Complex.ofReal_re, div_eq_inv_mul]
    rfl
  simp only [hX]
  refine HasGaussianLaw.iIndepFun_of_covariance_eq_zero (hid.map_fun L) fun e f hef => ?_
  have hint : ∀ k : ι × ι, MemLp (fun g : ι × ι → ℝ => g k) 2 (stdGaussianPi (ι × ι)) :=
    fun k => (memLp_two_iff_integrable_sq (measurable_pi_apply k).aestronglyMeasurable).2
      (by simpa only [sq] using integrable_eval_mul_eval_stdGaussianPi k k)
  have h0 : ∀ k l : ι × ι, k ≠ l →
      cov[fun g => g k, fun g => g l; stdGaussianPi (ι × ι)] = 0 := fun k l hkl => by
    rw [covariance_eq_sub (hint k) (hint l)]
    simp only [Pi.mul_apply, integral_eval_mul_eval_stdGaussianPi, ite_eq_right hkl,
      integral_eval_stdGaussianPi, mul_zero, sub_zero]
  have hne : ∀ a b : ι × ι, (a = e.1 ∨ a = e.1.swap) → (b = f.1 ∨ b = f.1.swap) → a ≠ b := by
    rintro a b ha hb rfl
    apply hef
    apply Subtype.ext
    have he := e.2
    have hf := f.2
    rcases ha with rfl | rfl <;> rcases hb with h | h
    · exact h
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Prod.fst_swap, Prod.snd_swap] at h1 h2
      have : f.1.1 = f.1.2 := le_antisymm hf (by rwa [h1, h2] at he)
      exact Prod.ext (h1.trans this.symm) (h2.trans this)
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Prod.fst_swap, Prod.snd_swap] at h1 h2
      have : e.1.1 = e.1.2 := le_antisymm he (by rwa [← h2, ← h1] at hf)
      exact Prod.ext (this.trans h1) (this.symm.trans h2)
    · exact Prod.swap_injective h
  have hLe : ∀ e : {e : ι × ι // e.1 ≤ e.2}, (fun g => L g e)
      = fun g => (√(2 * Fintype.card ι))⁻¹ * (g e.1 + g e.1.swap) := fun e => rfl
  rw [hLe, hLe, covariance_const_mul_left, covariance_const_mul_right,
    ← Pi.add_def, ← Pi.add_def,
    covariance_add_left (hint _) (hint _) ((hint _).add (hint _)),
    covariance_add_right (hint _) (hint _) (hint _),
    covariance_add_right (hint _) (hint _) (hint _),
    h0 _ _ (hne _ _ (.inl rfl) (.inl rfl)), h0 _ _ (hne _ _ (.inl rfl) (.inr rfl)),
    h0 _ _ (hne _ _ (.inr rfl) (.inl rfl)), h0 _ _ (hne _ _ (.inr rfl) (.inr rfl))]
  simp

/-! ### No preferred basis -/

/-- The real matrix that a complex matrix is on the real and imaginary parts. -/
private noncomputable def realify {n : Type*} (K : Matrix n n ℂ) :
    Matrix (n × Fin 2) (n × Fin 2) ℝ :=
  of fun x y => ![![(K x.1 y.1).re, -(K x.1 y.1).im], ![(K x.1 y.1).im, (K x.1 y.1).re]] x.2 y.2

private theorem realify_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix n n ℂ} (hK : K * Kᴴ = 1) : realify K * (realify K)ᵀ = 1 := by
  have h : ∀ a b : n, ∑ c, K a c * conj (K b c) = (1 : Matrix n n ℂ) a b := fun a b => by
    rw [← hK, Matrix.mul_apply]
    rfl
  have hre : ∀ a b : n, ∑ c, ((K a c).re * (K b c).re + (K a c).im * (K b c).im)
      = (1 : Matrix n n ℝ) a b := fun a b => by
    have := congrArg Complex.re (h a b)
    simp only [Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg,
      sub_neg_eq_add] at this
    rw [this, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have him : ∀ a b : n, ∑ c, ((K a c).im * (K b c).re - (K a c).re * (K b c).im) = 0 :=
    fun a b => by
      have := congrArg Complex.im (h a b)
      simp only [Complex.im_sum, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        mul_neg] at this
      have e : ((1 : Matrix n n ℂ) a b).im = 0 := by
        rw [Matrix.one_apply]
        split_ifs <;> simp
      rw [e] at this
      rw [← this]
      exact sum_congr rfl fun c _ => by ring
  ext ⟨a, s⟩ ⟨b, t⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  simp only [realify, transpose_apply, of_apply, Fin.sum_univ_two, Prod.mk.injEq, ite_and]
  fin_cases s <;> fin_cases t
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg, neg_mul, neg_neg, one_ne_zero,
    zero_ne_one, ite_true, ite_false, ite_self]
  · rw [hre, Matrix.one_apply]
  · rw [← neg_eq_zero, ← sum_neg_distrib, ← him a b]
    refine sum_congr rfl fun c _ => by ring
  · rw [← him a b]
    refine sum_congr rfl fun c _ => by ring
  · rw [← Matrix.one_apply, ← hre a b]
    exact sum_congr rfl fun c _ => by ring

omit [Fintype ι] [DecidableEq ι] in
/-- The real and imaginary parts of a complex coefficient. -/
private theorem sum_realify (w : ℂ) (A B : Matrix ι ι ℂ) (t : Fin 2) :
    ∑ s, ((![![w.re, -w.im], ![w.im, w.re]] s t : ℝ) : ℂ) • ![A + B, Complex.I • (A - B)] s
      = ![w • A + conj w • B, Complex.I • (w • A - conj w • B)] t := by
  rw [Fin.sum_univ_two]
  ext i j
  fin_cases t <;> apply Complex.ext <;> simp <;> ring

omit [Fintype ι] [DecidableEq ι] in
/-- Rotating the coefficients `g` is the same as rotating the matrices `M_k`. -/
private theorem gaussianMatrix_mulVec (M : κ → Matrix ι ι ℂ) (A : Matrix κ κ ℝ) (g : κ → ℝ) :
    gaussianMatrix M (A *ᵥ g) = ∑ l, (g l : ℂ) • ∑ k, (A k l : ℂ) • M k := by
  simp only [gaussianMatrix, mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
    sum_smul, smul_sum, smul_smul]
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by rw [mul_comm]

omit [DecidableEq ι] in
private theorem mul_gaussianMatrix_mul (M : κ → Matrix ι ι ℂ) (U V : Matrix ι ι ℂ)
    (g : κ → ℝ) : U * gaussianMatrix M g * V = ∑ l, (g l : ℂ) • (U * M l * V) := by
  simp only [gaussianMatrix, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

private theorem mul_single_mul_apply (U V : Matrix ι ι ℂ) (a b i j : ι) :
    (U * single a b (1 : ℂ) * V) i j = U i a * V b j := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single b]
  · rw [mul_single_apply_same, mul_one]
  · intro x hx
    rw [mul_single_apply_of_ne _ _ _ _ _ hx, zero_mul]

private theorem sum_kronecker_smul_single (U V : Matrix ι ι ℂ) (c d : ι) :
    ∑ k : ι × ι, (U k.1 c * V d k.2) • single k.1 k.2 (1 : ℂ)
      = U * single c d 1 * V := by
  ext i j
  rw [Matrix.sum_apply, Fintype.sum_eq_single (i, j), mul_single_mul_apply]
  · simp
  · rintro ⟨x, y⟩ h
    rw [Matrix.smul_apply, single_apply_of_ne, smul_zero]
    rintro ⟨rfl, rfl⟩
    exact h rfl

/-- **The orthogonal ensemble has no preferred basis**: the average of any function of `H` is that
of the same function of `O H Oᵀ`, for every orthogonal `O`. -/
theorem integral_orthogonal_conj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Matrix ι ι ℝ} (hO : O ∈ orthogonalGroup ι ℝ) (f : Matrix ι ι ℂ → E) :
    ∫ g, f (O.map Complex.ofReal * gaussianMatrix orthogonalBasis g
        * (O.map Complex.ofReal)ᵀ) ∂stdGaussianPi (ι × ι)
      = ∫ g, f (gaussianMatrix orthogonalBasis g) ∂stdGaussianPi (ι × ι) := by
  have hOO : O * Oᵀ = 1 := (mem_orthogonalGroup_iff ι ℝ).1 hO
  have hA : (O ⊗ₖ O) * (O ⊗ₖ O)ᵀ = 1 := by
    rw [← kroneckerMap_transpose, ← mul_kronecker_mul, hOO, one_kronecker_one]
  rw [← integral_comp_mulVec_stdGaussianPi hA fun g => f (gaussianMatrix orthogonalBasis g)]
  refine integral_congr_ae (.of_forall fun g => congrArg f ?_)
  rw [mul_gaussianMatrix_mul, gaussianMatrix_mulVec]
  refine sum_congr rfl fun l _ => congrArg _ ?_
  obtain ⟨c, d⟩ := l
  set U := O.map Complex.ofReal with hU
  have h1 : ∑ k : ι × ι, (((O ⊗ₖ O) k (c, d) : ℝ) : ℂ) • single k.1 k.2 (1 : ℂ)
      = U * single c d 1 * Uᵀ := by
    rw [← sum_kronecker_smul_single]
    refine sum_congr rfl fun k _ => ?_
    simp [hU]
  have h2 : ∑ k : ι × ι, (((O ⊗ₖ O) k (c, d) : ℝ) : ℂ) • single k.2 k.1 (1 : ℂ)
      = U * single d c 1 * Uᵀ := by
    rw [← sum_kronecker_smul_single]
    refine Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ fun k => ?_
    simp [hU, mul_comm]
  simp only [orthogonalBasis, smul_comm (M := ℂ), ← smul_sum, smul_add (M := ℂ), sum_add_distrib,
    h1, h2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]

/-- **The unitary ensemble has no preferred basis**: the average of any function of `H` is that of
the same function of `U H U†`, for every unitary `U`. -/
theorem integral_unitary_conj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (f : Matrix ι ι ℂ → E) :
    ∫ g, f (U * gaussianMatrix unitaryBasis g * Uᴴ) ∂stdGaussianPi ((ι × ι) × Fin 2)
      = ∫ g, f (gaussianMatrix unitaryBasis g) ∂stdGaussianPi ((ι × ι) × Fin 2) := by
  have hUU : U * Uᴴ = 1 := mem_unitaryGroup_iff.1 hU
  set K : Matrix (ι × ι) (ι × ι) ℂ := U ⊗ₖ U.map (starRingEnd ℂ) with hK
  have hKK : K * Kᴴ = 1 := by
    have h1 : U.map (starRingEnd ℂ) * (U.map (starRingEnd ℂ))ᴴ = 1 := by
      have e : (U.map (starRingEnd ℂ))ᴴ = (Uᴴ).map (starRingEnd ℂ) := by
        ext i j
        rfl
      rw [e, ← Matrix.map_mul, hUU, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [hK, conjTranspose_kronecker, ← mul_kronecker_mul, hUU, h1, one_kronecker_one]
  rw [← integral_comp_mulVec_stdGaussianPi (realify_mul_transpose hKK)
    fun g => f (gaussianMatrix unitaryBasis g)]
  refine integral_congr_ae (.of_forall fun g => congrArg f ?_)
  rw [mul_gaussianMatrix_mul, gaussianMatrix_mulVec]
  refine sum_congr rfl fun l _ => congrArg _ ?_
  obtain ⟨⟨c, d⟩, t⟩ := l
  have hKkl : ∀ k : ι × ι, K k (c, d) = U k.1 c * Uᴴ d k.2 := fun k => by
    rw [hK]
    rfl
  have h1 : ∑ k : ι × ι, K k (c, d) • single k.1 k.2 (1 : ℂ) = U * single c d 1 * Uᴴ := by
    simp only [hKkl, sum_kronecker_smul_single]
  have h2 : ∑ k : ι × ι, conj (K k (c, d)) • single k.2 k.1 (1 : ℂ)
      = U * single d c 1 * Uᴴ := by
    rw [← sum_kronecker_smul_single]
    refine Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ fun k => ?_
    simp [hKkl, conjTranspose_apply, mul_comm]
  have key : ∀ k : ι × ι, ∑ s, (realify K (k, s) ((c, d), t) : ℂ) •
        ![single k.1 k.2 1 + single k.2 k.1 1,
          Complex.I • (single k.1 k.2 (1 : ℂ) - single k.2 k.1 1)] s
      = ![K k (c, d) • single k.1 k.2 1 + conj (K k (c, d)) • single k.2 k.1 1,
          Complex.I • (K k (c, d) • single k.1 k.2 (1 : ℂ)
            - conj (K k (c, d)) • single k.2 k.1 1)] t :=
    fun k => sum_realify (K k (c, d)) (single k.1 k.2 1) (single k.2 k.1 1) t
  simp only [unitaryBasis, smul_comm (M := ℂ) (N := ℝ), ← smul_sum]
  rw [Fintype.sum_prod_type]
  simp only [key, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  fin_cases t
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, sum_add_distrib, h1, h2,
      Matrix.mul_add, Matrix.add_mul]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ← smul_sum, sum_sub_distrib, h1, h2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
      Matrix.sub_mul]

end PhysicsMath.QuantumMechanics.QuantumChaos
