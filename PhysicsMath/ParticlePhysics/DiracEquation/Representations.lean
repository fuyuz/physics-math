module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Real.Sqrt
public import PhysicsMath.Mathematics.PauliMatrices
public import PhysicsMath.ParticlePhysics.DiracEquation.Gamma5

/-!
# The standard and the chiral representation

Two families of `4 × 4` gamma matrices, written with `2 × 2` blocks of Pauli matrices: the standard
(Dirac) representation, in which `γ⁰` is diagonal, and the chiral (Weyl) representation, in which
`γ⁵` is diagonal. Pure algebra; nothing is assumed about nature.

The index type is `Fin 2 ⊕ Fin 2`, so that the upper and the lower two components of a spinor are
`ψ ∘ Sum.inl` and `ψ ∘ Sum.inr`.

## Main definitions
- `diracGamma`: `γ⁰ = diag(1, -1)`, `γⁱ = [[0, σᵢ], [-σᵢ, 0]]`
- `weylGamma`: `γ⁰ = [[0, 1], [1, 0]]`, the same `γⁱ`

## Main results
- `isGammaFamily_diracGamma`, `isGammaFamily_weylGamma`: both satisfy the Clifford relations, so
  Dirac's conditions can be satisfied by `4 × 4` matrices
- `exists_unitary_weylGamma`: the two are unitarily equivalent
- `gamma5_weylGamma`: `γ⁵ = diag(-1, 1)` in the chiral representation

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §3.2
- J. D. Bjorken, S. D. Drell, *Relativistic Quantum Mechanics*, Ch. 1
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DiracEquation

open Matrix Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski

/-- The index of a four-component spinor: two upper and two lower components. -/
abbrev SpinorIndex := Fin 2 ⊕ Fin 2

/-- The block matrix `[[0, σᵢ], [-σᵢ, 0]]`, the spatial gamma matrix of both representations. -/
def spatialGamma (i : Fin 3) : Matrix SpinorIndex SpinorIndex ℂ :=
  fromBlocks 0 (pauliSigma i) (-pauliSigma i) 0

/-- The gamma matrices of the **standard (Dirac) representation**. -/
def diracGamma : Fin 4 → Matrix SpinorIndex SpinorIndex ℂ :=
  Fin.cons (fromBlocks 1 0 0 (-1)) spatialGamma

/-- The gamma matrices of the **chiral (Weyl) representation**. -/
def weylGamma : Fin 4 → Matrix SpinorIndex SpinorIndex ℂ :=
  Fin.cons (fromBlocks 0 1 1 0) spatialGamma

@[simp]
theorem diracGamma_zero : diracGamma 0 = fromBlocks 1 0 0 (-1) := Fin.cons_zero ..

@[simp]
theorem diracGamma_succ (i : Fin 3) : diracGamma i.succ = spatialGamma i := Fin.cons_succ ..

@[simp]
theorem weylGamma_zero : weylGamma 0 = fromBlocks 0 1 1 0 := Fin.cons_zero ..

@[simp]
theorem weylGamma_succ (i : Fin 3) : weylGamma i.succ = spatialGamma i := Fin.cons_succ ..

theorem spatialGamma_anticomm (i j : Fin 3) :
    spatialGamma i * spatialGamma j + spatialGamma j * spatialGamma i
      = ((2 * if i = j then -1 else 0 : ℝ) : ℂ) • 1 := by
  have h : spatialGamma i * spatialGamma j + spatialGamma j * spatialGamma i
      = fromBlocks (-(pauliSigma i * pauliSigma j + pauliSigma j * pauliSigma i)) 0 0
          (-(pauliSigma i * pauliSigma j + pauliSigma j * pauliSigma i)) := by
    simp only [spatialGamma, fromBlocks_multiply, fromBlocks_add, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul, ← neg_add, neg_zero]
  rw [h, pauliSigma_anticomm, ← fromBlocks_one, fromBlocks_smul, smul_zero]
  split_ifs
  · push_cast
    rw [mul_neg_one, neg_smul, two_smul, one_add_one_eq_two]
  · simp

theorem conjTranspose_spatialGamma (i : Fin 3) : (spatialGamma i)ᴴ = -spatialGamma i := by
  rw [spatialGamma, fromBlocks_conjTranspose, fromBlocks_neg]
  simp

private theorem metricSign_succ (i : Fin 3) : metricSign i.succ = -1 := by
  fin_cases i <;> simp [metricSign]

/-- The criterion used for both representations: a Hermitian `γ⁰` with square one that
anticommutes with the spatial matrices. -/
private theorem isGammaFamily_cons {B : Matrix SpinorIndex SpinorIndex ℂ} (hB : B * B = 1)
    (hH : Bᴴ = B) (ha : ∀ i, B * spatialGamma i + spatialGamma i * B = 0) :
    IsGammaFamily (Fin.cons B spatialGamma : Fin 4 → Matrix SpinorIndex SpinorIndex ℂ) := by
  refine ⟨⟨fun μ ν => ?_⟩, fun μ => ?_⟩
  · cases μ using Fin.cases with
    | zero =>
      cases ν using Fin.cases with
      | zero => simp [hB, metricSign, two_smul, one_add_one_eq_two]
      | succ j => simp [ha, (Fin.succ_ne_zero j).symm]
    | succ i =>
      cases ν using Fin.cases with
      | zero =>
        rw [add_comm]
        simp [ha, Fin.succ_ne_zero i]
      | succ j =>
        simp only [Fin.cons_succ, spatialGamma_anticomm, Fin.succ_inj, metricSign_succ]
  · cases μ using Fin.cases with
    | zero => simp [hH, metricSign]
    | succ i => simp [conjTranspose_spatialGamma, metricSign_succ]

/-- The standard representation satisfies the relations of the gamma matrices. -/
theorem isGammaFamily_diracGamma : IsGammaFamily diracGamma := by
  refine isGammaFamily_cons ?_ ?_ fun i => ?_
  · simp [fromBlocks_multiply, ← fromBlocks_one]
  · simp [fromBlocks_conjTranspose]
  · simp [spatialGamma, fromBlocks_multiply, fromBlocks_add]

/-- The chiral representation satisfies the relations of the gamma matrices. -/
theorem isGammaFamily_weylGamma : IsGammaFamily weylGamma := by
  refine isGammaFamily_cons ?_ ?_ fun i => ?_
  · simp [fromBlocks_multiply, ← fromBlocks_one]
  · simp [fromBlocks_conjTranspose]
  · simp [spatialGamma, fromBlocks_multiply, fromBlocks_add]

/-- **The two representations are unitarily equivalent**: there is a unitary `U` with
`γ_Weyl^μ = U γ_Dirac^μ U†`. -/
theorem exists_unitary_weylGamma :
    ∃ U ∈ unitaryGroup SpinorIndex ℂ, ∀ μ, weylGamma μ = U * diracGamma μ * star U := by
  set V : Matrix SpinorIndex SpinorIndex ℂ := fromBlocks 1 (-1) 1 1 with hV
  set c : ℂ := (((√2)⁻¹ : ℝ) : ℂ) with hc
  have hcc : star c * c = 2⁻¹ := by
    rw [hc, Complex.star_def, Complex.conj_ofReal, ← ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num), ofReal_inv, ofReal_ofNat]
  have hVV : V * star V = (2 : ℂ) • 1 := by
    rw [hV, star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply,
      ← fromBlocks_one, fromBlocks_smul]
    simp [one_add_one_eq_two, two_smul]
  have hU : c • V * star (c • V) = 1 := by
    rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hVV, smul_smul, mul_comm c, hcc,
      inv_mul_cancel₀ (two_ne_zero' ℂ), one_smul]
  refine ⟨c • V, mem_unitaryGroup_iff.2 hU, fun μ => ?_⟩
  have hint : weylGamma μ * V = V * diracGamma μ := by
    cases μ using Fin.cases with
    | zero => simp [hV, fromBlocks_multiply]
    | succ i => simp [hV, spatialGamma, fromBlocks_multiply]
  rw [Matrix.smul_mul, ← hint, ← Matrix.mul_smul, Matrix.mul_assoc, hU, Matrix.mul_one]

/-- `γ⁵ = diag(-1, 1)` in the chiral representation: the upper two components of a spinor are
left-handed, the lower two right-handed. -/
theorem gamma5_weylGamma : gamma5 weylGamma = fromBlocks (-1) 0 0 1 := by
  have h1 : weylGamma 0 * weylGamma 1 = fromBlocks (-pauliSigma 0) 0 0 (pauliSigma 0) := by
    rw [weylGamma_zero, ← Fin.succ_zero_eq_one, weylGamma_succ]
    simp [spatialGamma, fromBlocks_multiply]
  have h2 : weylGamma 2 * weylGamma 3
      = fromBlocks (-(I • pauliSigma 0)) 0 0 (-(I • pauliSigma 0)) := by
    rw [← Fin.succ_one_eq_two, show (3 : Fin 4) = (2 : Fin 3).succ by decide, weylGamma_succ,
      weylGamma_succ]
    simp [spatialGamma, fromBlocks_multiply, pauliSigma_one_mul_two]
  rw [gamma5, Matrix.mul_assoc (weylGamma 0 * weylGamma 1), h1, h2, fromBlocks_multiply]
  simp [smul_smul, fromBlocks_smul]

end PhysicsMath.ParticlePhysics.DiracEquation
