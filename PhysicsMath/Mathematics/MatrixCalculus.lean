module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import PhysicsMath.Mathematics.PartialDeriv

/-!
# Partial derivatives of linear and bilinear expressions, and of determinants

What calculations with matrix-valued fields use. Pure analysis; no physical assumption is used.

## Main results
- `partialDeriv_linearMap`: `∂_i (L f) = L (∂_i f)` for a linear map `L`
- `partialDeriv_bilinearMap`: the product rule for a bilinear map
- `partialDeriv_mem`: the derivative of a field with values in a subspace lies in that subspace
- `hasDerivAt_det_of_eq_one`: the derivative of `det` at the identity is the trace
-/

@[expose] public section

open scoped ContDiff

namespace PhysicsMath.Mathematics

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {d : ℕ} {x : Fin d → ℝ} {i : Fin d} {n : ℕ∞ω}
variable {f : (Fin d → ℝ) → E} {g : (Fin d → ℝ) → F}

/-- A linear map on a finite-dimensional space preserves differentiability class. -/
theorem contDiff_linearMap [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] F) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n fun y => L (f y) :=
  L.toContinuousLinearMap.contDiff.comp hf

/-- A linear map on a finite-dimensional space preserves differentiability. -/
theorem differentiableAt_linearMap [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] F)
    (hf : DifferentiableAt ℝ f x) : DifferentiableAt ℝ (fun y => L (f y)) x :=
  L.toContinuousLinearMap.differentiableAt.comp x hf

/-- `∂_i (L f) = L (∂_i f)` for a linear map `L`. -/
theorem partialDeriv_linearMap [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] F)
    (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y => L (f y)) x = L (partialDeriv i f x) := by
  have h : HasFDerivAt (fun y => L (f y)) (L.toContinuousLinearMap.comp (fderiv ℝ f x)) x :=
    L.toContinuousLinearMap.hasFDerivAt.comp x hf.hasFDerivAt
  rw [partialDeriv, h.fderiv]
  rfl

/-- A bilinear map on finite-dimensional spaces, as a continuous bilinear map. -/
noncomputable def continuousBilinear [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (B : E →ₗ[ℝ] F →ₗ[ℝ] H) : E →L[ℝ] F →L[ℝ] H :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (F →ₗ[ℝ] H) ≃ₗ[ℝ] (F →L[ℝ] H)).toLinearMap ∘ₗ B)

/-- A bilinear map on finite-dimensional spaces preserves differentiability class. -/
theorem contDiff_bilinearMap [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (B : E →ₗ[ℝ] F →ₗ[ℝ] H) (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n fun y => B (f y) (g y) :=
  ((continuousBilinear B).contDiff.comp hf).clm_apply hg

/-- A bilinear map on finite-dimensional spaces preserves differentiability. -/
theorem differentiableAt_bilinearMap [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (B : E →ₗ[ℝ] F →ₗ[ℝ] H) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => B (f y) (g y)) x :=
  ((continuousBilinear B).hasFDerivAt_of_bilinear hf.hasFDerivAt
    hg.hasFDerivAt).differentiableAt

/-- **The product rule** `∂_i B(f, g) = B(∂_i f, g) + B(f, ∂_i g)` for a bilinear map `B`. -/
theorem partialDeriv_bilinearMap [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (B : E →ₗ[ℝ] F →ₗ[ℝ] H) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => B (f y) (g y)) x
      = B (partialDeriv i f x) (g x) + B (f x) (partialDeriv i g x) := by
  have h := (continuousBilinear B).hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt
  change fderiv ℝ (fun y => (continuousBilinear B) (f y) (g y)) x (Pi.single i 1) = _
  rw [h.fderiv, add_comm]
  rfl

/-- The derivative of a field with values in a subspace of a finite-dimensional space lies in that
subspace. -/
theorem partialDeriv_mem [FiniteDimensional ℝ E] {S : Submodule ℝ E} (hf : ∀ y, f y ∈ S)
    (hd : DifferentiableAt ℝ f x) : partialDeriv i f x ∈ S := by
  have h : (fun y => S.mkQ (f y)) = fun _ => 0 :=
    funext fun y => (Submodule.Quotient.mk_eq_zero S).2 (hf y)
  obtain ⟨T, hT⟩ := S.exists_isCompl
  let P : E →ₗ[ℝ] T := T.projectionOnto S hT.symm
  have hP : (fun y => P (f y)) = fun _ => 0 :=
    funext fun y => (Submodule.projectionOnto_apply_eq_zero_iff hT.symm).2 (hf y)
  refine (Submodule.projectionOnto_apply_eq_zero_iff hT.symm).1 ?_
  change P (partialDeriv i f x) = 0
  rw [← partialDeriv_linearMap P hd, hP, partialDeriv_const]

/-- The partial derivative `∂_i f` is the derivative of `f` along the `i`-th coordinate line. -/
theorem hasDerivAt_partialDeriv (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ => f (x + t • Pi.single i 1)) (partialDeriv i f x) 0 :=
  hf.hasFDerivAt.hasLineDerivAt (Pi.single i 1)

/-- **The derivative of the determinant at the identity is the trace**: if `W 0 = 1` and `W` has
derivative `M` at `0`, entry by entry, then `det W` has derivative `tr M`. -/
theorem hasDerivAt_det_of_eq_one {n : ℕ} {W : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {M : Matrix (Fin n) (Fin n) ℂ} (hW : ∀ i j, HasDerivAt (fun t => W t i j) (M i j) 0)
    (h0 : W 0 = 1) : HasDerivAt (fun t => (W t).det) M.trace 0 := by
  have h : HasDerivAt (fun t => ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, W t (σ i) i)
      (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ)
        * ∑ i, (∏ j ∈ Finset.univ.erase i, W 0 (σ j) j) • M (σ i) i) 0 :=
    HasDerivAt.fun_sum fun σ _ =>
      (HasDerivAt.fun_finsetProd fun i _ => hW (σ i) i).const_mul _
  have hfun : (fun t => (W t).det) = fun t => ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, W t (σ i) i :=
    funext fun t => Matrix.det_apply' _
  rw [hfun]
  convert h using 1
  rw [Finset.sum_eq_single 1]
  · simp [Matrix.trace, h0]
  · intro σ _ hσ
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
    -- a permutation other than the identity moves some index other than `i`
    have : ∃ j, j ≠ i ∧ σ j ≠ j := by
      by_contra hc
      push Not at hc
      refine hσ (Equiv.ext fun j => ?_)
      rcases eq_or_ne j i with rfl | hj
      · by_contra hne
        exact hne (σ.injective (hc (σ j) hne))
      · exact hc j hj
    obtain ⟨j, hj, hσj⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩), zero_smul]
    rw [h0, Matrix.one_apply_ne hσj]
  · simp

end PhysicsMath.Mathematics
