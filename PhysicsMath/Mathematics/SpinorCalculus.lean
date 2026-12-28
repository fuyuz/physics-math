module

public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Trace
public import PhysicsMath.Mathematics.PartialDeriv

/-!
# Calculus and linear algebra of vectors in `ℂ^m`

Partial derivatives of `M ψ` and of `ψ† χ` for functions `ψ`, `χ` with values in `ℂ^m`, and two
facts about the trace of matrices. Pure mathematics; no physical assumption is used.

## Main results
- `partialDeriv_mulVec_const`: `∂ (M ψ) = M ∂ψ`
- `partialDeriv_star_dotProduct`: `∂ (ψ† χ) = (∂ψ)† χ + ψ† ∂χ`
- `star_star_dotProduct_mulVec`: `(u† M v)* = v† M† u`
- `trace_eq_zero_of_anticomm`: a matrix that anticommutes with an invertible one is traceless
- `trace_eq_finrank_range_of_mul_self`: the trace of an idempotent matrix is its rank
-/

@[expose] public section

open scoped ContDiff ComplexConjugate

namespace PhysicsMath.Mathematics

open Matrix

variable {d : ℕ} {m k : Type*} [Fintype m] [Fintype k] {x : Fin d → ℝ} {i : Fin d}
  {ψ χ : (Fin d → ℝ) → (m → ℂ)} {n : ℕ∞ω}

/-- `ψ ↦ M ψ` as a continuous real linear map. -/
noncomputable def mulVecCLM (M : Matrix k m ℂ) : (m → ℂ) →L[ℝ] (k → ℂ) :=
  (M.mulVecLin.restrictScalars ℝ).toContinuousLinearMap

omit [Fintype k] in
theorem mulVecCLM_apply (M : Matrix k m ℂ) (v : m → ℂ) : mulVecCLM M v = M *ᵥ v := by
  simp [mulVecCLM]

omit [Fintype k] in
theorem hasFDerivAt_mulVec_const (M : Matrix k m ℂ) (hψ : DifferentiableAt ℝ ψ x) :
    HasFDerivAt (fun y => M *ᵥ ψ y) ((mulVecCLM M).comp (fderiv ℝ ψ x)) x := by
  have h := (mulVecCLM M).hasFDerivAt.comp x hψ.hasFDerivAt
  have he : (fun y => M *ᵥ ψ y) = mulVecCLM M ∘ ψ := by
    funext y
    rw [Function.comp_apply, mulVecCLM_apply]
  rwa [he]

omit [Fintype k] in
theorem differentiableAt_mulVec_const (M : Matrix k m ℂ) (hψ : DifferentiableAt ℝ ψ x) :
    DifferentiableAt ℝ (fun y => M *ᵥ ψ y) x :=
  (hasFDerivAt_mulVec_const M hψ).differentiableAt

theorem contDiff_mulVec_const (M : Matrix k m ℂ) (hψ : ContDiff ℝ n ψ) :
    ContDiff ℝ n fun y => M *ᵥ ψ y := by
  have he : (fun y => M *ᵥ ψ y) = mulVecCLM M ∘ ψ := by
    funext y
    rw [Function.comp_apply, mulVecCLM_apply]
  rw [he]
  exact (mulVecCLM M).contDiff.comp hψ

/-- `∂_i (M ψ) = M ∂_i ψ` for a constant matrix `M`. -/
theorem partialDeriv_mulVec_const (M : Matrix k m ℂ) (hψ : DifferentiableAt ℝ ψ x) :
    partialDeriv i (fun y => M *ᵥ ψ y) x = M *ᵥ partialDeriv i ψ x := by
  rw [partialDeriv, (hasFDerivAt_mulVec_const M hψ).fderiv, ContinuousLinearMap.comp_apply,
    mulVecCLM_apply, partialDeriv]

/-- `(u, v) ↦ u† v` as a continuous real bilinear map. -/
noncomputable def starDotCLM (m : Type*) [Fintype m] : (m → ℂ) →L[ℝ] (m → ℂ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := m → ℂ) (F' := ℂ)).toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ (fun u v : m → ℂ => star u ⬝ᵥ v)
        (fun u u' v => by rw [star_add, add_dotProduct])
        (fun c u v => by rw [star_smul, star_trivial, smul_dotProduct])
        (fun u v v' => dotProduct_add _ _ _)
        (fun c u v => dotProduct_smul _ _ _))

theorem starDotCLM_apply (u v : m → ℂ) : starDotCLM m u v = star u ⬝ᵥ v := by
  simp [starDotCLM]

theorem hasFDerivAt_star_dotProduct (hψ : DifferentiableAt ℝ ψ x) (hχ : DifferentiableAt ℝ χ x) :
    HasFDerivAt (fun y => star (ψ y) ⬝ᵥ χ y)
      ((starDotCLM m).precompR (Fin d → ℝ) (ψ x) (fderiv ℝ χ x)
        + (starDotCLM m).precompL (Fin d → ℝ) (fderiv ℝ ψ x) (χ x)) x := by
  have h := (starDotCLM m).hasFDerivAt_of_bilinear hψ.hasFDerivAt hχ.hasFDerivAt
  have he : (fun y => star (ψ y) ⬝ᵥ χ y) = fun y => starDotCLM m (ψ y) (χ y) := by
    funext y
    rw [starDotCLM_apply]
  rwa [he]

theorem differentiableAt_star_dotProduct (hψ : DifferentiableAt ℝ ψ x)
    (hχ : DifferentiableAt ℝ χ x) : DifferentiableAt ℝ (fun y => star (ψ y) ⬝ᵥ χ y) x :=
  (hasFDerivAt_star_dotProduct hψ hχ).differentiableAt

theorem contDiff_star_dotProduct (hψ : ContDiff ℝ n ψ) (hχ : ContDiff ℝ n χ) :
    ContDiff ℝ n fun y => star (ψ y) ⬝ᵥ χ y := by
  have he : (fun y => star (ψ y) ⬝ᵥ χ y) = fun y => starDotCLM m (ψ y) (χ y) := by
    funext y
    rw [starDotCLM_apply]
  rw [he]
  exact ((starDotCLM m).contDiff.comp hψ).clm_apply hχ

/-- **Product rule**: `∂_i (ψ† χ) = (∂_i ψ)† χ + ψ† ∂_i χ`. -/
theorem partialDeriv_star_dotProduct (hψ : DifferentiableAt ℝ ψ x)
    (hχ : DifferentiableAt ℝ χ x) :
    partialDeriv i (fun y => star (ψ y) ⬝ᵥ χ y) x
      = star (partialDeriv i ψ x) ⬝ᵥ χ x + star (ψ x) ⬝ᵥ partialDeriv i χ x := by
  rw [partialDeriv, (hasFDerivAt_star_dotProduct hψ hχ).fderiv, add_comm]
  simp only [_root_.add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, starDotCLM_apply, partialDeriv]

/-- `∂_i Re f = Re ∂_i f`. -/
theorem partialDeriv_re {f : (Fin d → ℝ) → ℂ} (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y => (f y).re) x = (partialDeriv i f x).re := by
  have h : HasFDerivAt (fun y => (f y).re) (Complex.reCLM.comp (fderiv ℝ f x)) x :=
    Complex.reCLM.hasFDerivAt.comp x hf.hasFDerivAt
  rw [partialDeriv, h.fderiv, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, partialDeriv]

/-- `(u† M v)* = v† M† u`. -/
theorem star_star_dotProduct_mulVec (M : Matrix m m ℂ) (u v : m → ℂ) :
    star (star u ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (Mᴴ *ᵥ u) := by
  rw [← star_dotProduct_star, star_star, star_mulVec, dotProduct_comm, dotProduct_mulVec,
    dotProduct_comm]

/-- `Re (u† M v) = Re (v† M† u)`. -/
theorem re_star_dotProduct_mulVec_comm (M : Matrix m m ℂ) (u v : m → ℂ) :
    (star u ⬝ᵥ (M *ᵥ v)).re = (star v ⬝ᵥ (Mᴴ *ᵥ u)).re := by
  rw [← star_star_dotProduct_mulVec, Complex.star_def, Complex.conj_re]

/-- The expectation value of a Hermitian matrix is real. -/
theorem im_star_dotProduct_mulVec_of_isHermitian {M : Matrix m m ℂ} (hM : Mᴴ = M)
    (u : m → ℂ) : (star u ⬝ᵥ (M *ᵥ u)).im = 0 := by
  refine Complex.conj_eq_iff_im.1 ?_
  rw [← Complex.star_def, star_star_dotProduct_mulVec, hM]

/-- A matrix that anticommutes with a matrix `U` whose square is a nonzero multiple of `1` has
trace zero. -/
theorem trace_eq_zero_of_anticomm [DecidableEq m] {U M : Matrix m m ℂ} {c : ℂ} (hc : c ≠ 0)
    (hU : U * U = c • 1) (h : U * M = -(M * U)) : M.trace = 0 := by
  have h1 : (U * M * U).trace = c * M.trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.smul_mul, Matrix.one_mul, trace_smul,
      smul_eq_mul]
  have h2 : (U * M * U).trace = -(c * M.trace) := by
    rw [h, Matrix.neg_mul, trace_neg, Matrix.mul_assoc, hU, Matrix.mul_smul, Matrix.mul_one,
      trace_smul, smul_eq_mul]
  have h3 : c * M.trace = 0 := by linear_combination (h2 - h1) / (2 : ℂ)
  exact (mul_eq_zero.1 h3).resolve_left hc

/-- The trace of an idempotent matrix is the dimension of its range. -/
theorem trace_eq_finrank_range_of_mul_self [DecidableEq m] {P : Matrix m m ℂ} (hP : P * P = P) :
    P.trace = Module.finrank ℂ (LinearMap.range P.mulVecLin) := by
  have h : LinearMap.IsProj (LinearMap.range P.mulVecLin) P.mulVecLin := by
    refine ⟨fun v => LinearMap.mem_range_self _ v, ?_⟩
    rintro _ ⟨v, rfl⟩
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, hP]
  rw [← h.trace, trace_mulVecLin_eq]

end PhysicsMath.Mathematics
