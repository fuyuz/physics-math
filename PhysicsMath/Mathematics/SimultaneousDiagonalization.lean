module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Simultaneous diagonalization of two symmetric bilinear forms

If `M` is a symmetric positive definite and `K` a symmetric bilinear form on a finite-dimensional
real space, there is a basis that is orthonormal for `M` and orthogonal for `K`. Pure linear
algebra; no physical assumption is used.

## Main results
- `exists_basis_diagonal`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- **Simultaneous diagonalization**: there are a basis `b` with `M (bᵢ, bⱼ) = δᵢⱼ` and numbers
`μᵢ` with `K (bᵢ, bⱼ) = μᵢ δᵢⱼ`. -/
theorem exists_basis_diagonal (M K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hM : ∀ v w, M v w = M w v)
    (hMpos : ∀ v, v ≠ 0 → 0 < M v v) (hK : ∀ v w, K v w = K w v) :
    ∃ (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) (μ : Fin (Module.finrank ℝ V) → ℝ),
      (∀ i j, M (b i) (b j) = if i = j then 1 else 0) ∧
      (∀ i j, K (b i) (b j) = if i = j then μ i else 0) := by
  -- `M` is an inner product on `V`
  have hnonneg : ∀ v, 0 ≤ M v v := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (hMpos v hv).le
  let core : InnerProductSpace.Core ℝ V :=
    { inner := fun v w => M v w
      conj_inner_symm := fun v w => by simpa using hM w v
      re_inner_nonneg := fun v => by simpa using hnonneg v
      add_left := fun u v w => by simp
      smul_left := fun u v c => by simp
      definite := fun v h => by
        by_contra hv
        exact (hMpos v hv).ne' h }
  let _ : NormedAddCommGroup V := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore
  -- the operator `A = M⁻¹ K`
  have hinj : Function.Injective M := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    exact (hMpos v hne).ne' (by rw [hv]; rfl)
  let e : V ≃ₗ[ℝ] Module.Dual ℝ V :=
    LinearEquiv.ofInjectiveOfFinrankEq M hinj Subspace.dual_finrank_eq.symm
  let A : V →ₗ[ℝ] V := e.symm.toLinearMap.comp K
  have hA : ∀ v w, M (A v) w = K v w := fun v w => by
    have : e (A v) = K v := e.apply_symm_apply (K v)
    exact LinearMap.congr_fun this w
  have hsymm : A.IsSymmetric := fun v w => by
    change M (A v) w = M v (A w)
    rw [hA, hM, hA, hK]
  let b := hsymm.eigenvectorBasis rfl
  have horth : ∀ i j, M (b i) (b j) = if i = j then 1 else 0 := fun i j =>
    orthonormal_iff_ite.1 b.orthonormal i j
  refine ⟨b.toBasis, hsymm.eigenvalues rfl, fun i j => ?_, fun i j => ?_⟩
  · simpa using horth i j
  · have happ : A (b i) = hsymm.eigenvalues rfl i • b i :=
      hsymm.apply_eigenvectorBasis rfl i
    simp only [OrthonormalBasis.coe_toBasis]
    rw [← hA, happ, map_smul, LinearMap.smul_apply, horth, smul_eq_mul, mul_ite, mul_one, mul_zero]

end PhysicsMath.Mathematics
