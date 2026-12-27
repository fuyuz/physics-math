module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Trace

/-!
# The derivative of a determinant along a linear differential equation

**Jacobi's formula** (Liouville's formula for linear systems): if `W' = A W`, then
`(det W)' = tr A · det W`. No invertibility of `W` is needed. Also: the trace of the composition of
an antisymmetric and a symmetric tensor vanishes. Pure analysis; no physical assumption is used.

## Main results
- `hasDerivAt_det_of_matrix_ode`, `hasDerivAt_det_of_linear_ode`
- `trace_antisymm_comp_symm`
-/

@[expose] public section

open Matrix

namespace PhysicsMath.Mathematics

/-- If `W' = A W` entry by entry at `t`, then `(det W)' = tr A · det W`. -/
theorem hasDerivAt_det_of_matrix_ode {n : Type*} [Fintype n] [DecidableEq n]
    {W : ℝ → Matrix n n ℝ} {A : Matrix n n ℝ} {t : ℝ}
    (hW : ∀ i j, HasDerivAt (fun s => W s i j) ((A * W t) i j) t) :
    HasDerivAt (fun s => (W s).det) (A.trace * (W t).det) t := by
  have hdet : ∀ M : Matrix n n ℝ,
      M.det = ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M i (σ i) := by
    intro M
    rw [← det_transpose, det_apply']
    rfl
  have h : HasDerivAt (fun s => ∑ σ : Equiv.Perm n,
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, W s i (σ i))
      (∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℝ)
        * ∑ i, (∏ j ∈ Finset.univ.erase i, W t j (σ j)) • (A * W t) i (σ i)) t :=
    HasDerivAt.fun_sum fun σ _ =>
      (HasDerivAt.fun_finsetProd fun i _ => hW i (σ i)).const_mul _
  have hfun : (fun s => (W s).det) = fun s => ∑ σ : Equiv.Perm n,
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, W s i (σ i) :=
    funext fun s => hdet _
  rw [hfun]
  refine h.congr_deriv ?_
  -- the derivative is the sum of the determinants with one row differentiated
  have hrow : ∀ i, ((W t).updateRow i ((A * W t) i)).det = A i i * (W t).det := by
    intro i
    have : (A * W t) i = ∑ k, A i k • (W t) k := by
      ext j
      simp [Matrix.mul_apply, Finset.sum_apply]
    rw [this, det_updateRow_sum, smul_eq_mul]
  have hprod : ∀ (σ : Equiv.Perm n) (i : n),
      ∏ j, (W t).updateRow i ((A * W t) i) j (σ j)
        = (∏ j ∈ Finset.univ.erase i, W t j (σ j)) * (A * W t) i (σ i) := by
    intro σ i
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), updateRow_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [updateRow_ne (Finset.ne_of_mem_erase hj)]
  simp only [trace, diag_apply, Finset.sum_mul, ← hrow]
  simp only [hdet ((W t).updateRow _ _), hprod, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Jacobi's formula**: if `W' = A W` at `t`, then `(det W)' = tr A · det W`. -/
theorem hasDerivAt_det_of_linear_ode {W : ℝ → V →L[ℝ] V} {A : V →L[ℝ] V} {t : ℝ}
    (hW : HasDerivAt W (A.comp (W t)) t) :
    HasDerivAt (fun s => (W s).det) (LinearMap.trace ℝ V A * (W t).det) t := by
  classical
  set b := Module.finBasis ℝ V
  have hmat : ∀ i j, HasDerivAt (fun s => LinearMap.toMatrix b b (W s).toLinearMap i j)
      ((LinearMap.toMatrix b b A.toLinearMap * LinearMap.toMatrix b b (W t).toLinearMap) i j)
      t := by
    intro i j
    rw [← LinearMap.toMatrix_comp b b b]
    simp only [LinearMap.toMatrix_apply]
    have h := hW.clm_apply (hasDerivAt_const t (b j))
    rw [map_zero, add_zero] at h
    exact ((LinearMap.toContinuousLinearMap (b.coord i)).hasFDerivAt).comp_hasDerivAt t h
  have h := hasDerivAt_det_of_matrix_ode (W := fun s => LinearMap.toMatrix b b (W s).toLinearMap)
    hmat
  rw [← LinearMap.trace_eq_matrix_trace ℝ b] at h
  simp only [LinearMap.det_toMatrix] at h
  exact h

/-- The trace of `J ∘ S` vanishes if `J` is antisymmetric and `S` is symmetric. -/
theorem trace_antisymm_comp_symm {J : StrongDual ℝ V →L[ℝ] V} {S : V →L[ℝ] StrongDual ℝ V}
    (hJ : ∀ α β : StrongDual ℝ V, α (J β) = -β (J α)) (hS : ∀ v w, S v w = S w v) :
    LinearMap.trace ℝ V (J.comp S).toLinearMap = 0 := by
  classical
  set b := Module.finBasis ℝ V
  set β : Fin (Module.finrank ℝ V) → StrongDual ℝ V := fun i =>
    LinearMap.toContinuousLinearMap (b.coord i) with hβ
  have expand : ∀ α : StrongDual ℝ V, α = ∑ j, α (b j) • β j := by
    intro α
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, hβ,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
    conv_lhs => rw [← b.sum_repr v, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have htr : LinearMap.trace ℝ V (J.comp S).toLinearMap
      = ∑ i, ∑ j, S (b i) (b j) * β i (J (β j)) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b]
    refine Finset.sum_congr rfl fun i _ => ?_
    change LinearMap.toMatrix b b (J.comp S).toLinearMap i i = _
    rw [LinearMap.toMatrix_apply]
    change β i (J (S (b i))) = _
    conv_lhs => rw [expand (S (b i))]
    simp
  have hanti : (∑ i, ∑ j, S (b i) (b j) * β i (J (β j)))
      = -∑ i, ∑ j, S (b i) (b j) * β i (J (β j)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hS, hJ, mul_neg]
  rw [htr]
  linarith

end PhysicsMath.Mathematics
