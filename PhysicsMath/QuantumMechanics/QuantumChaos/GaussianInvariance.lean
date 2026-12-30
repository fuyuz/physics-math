module

public import PhysicsMath.Mathematics.GaussianIsometry
public import PhysicsMath.QuantumMechanics.QuantumChaos.GaussianEnsembles
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The Gaussian ensembles have no preferred basis

The statistics of `H` do not change under `H → U H U†` with orthogonal, or unitary, `U`: the
transformation of `H` is an isometry of the coefficients `g_k`. No further assumption is used.

## Main results
- `integral_orthogonal_conj`, `integral_unitary_conj`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Finset PhysicsMath.Mathematics
open scoped Kronecker ComplexConjugate

namespace PhysicsMath.QuantumMechanics.QuantumChaos

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-! ### No preferred basis -/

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
  rw [← integral_comp_mulVec_stdGaussianPi (realifyMatrix_mul_transpose hKK)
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
  have key : ∀ k : ι × ι, ∑ s, (realifyMatrix K (k, s) ((c, d), t) : ℂ) •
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
