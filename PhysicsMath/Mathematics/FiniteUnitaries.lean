module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Unitary operators on a finite register

Ways to build linear isometric equivalences of `ℂ^ι` for a finite set `ι`, and of a Hilbert space
from an orthogonal projection.

## Main definitions
- `unitaryOfOrthonormal v`: the unitary operator that maps the basis vector `i` to `v i`
- `diagonalUnitary c`: multiplication of the component `i` by a number `c i` of modulus one
- `unitaryOnFirst U`: the operator `U ⊗ 1` on `ℂ^(α × β)`
- `reflectionOfStarProjection P`: the operator `1 - 2 P` for an orthogonal projection `P`
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.Mathematics

variable {ι α β : Type*} [Fintype ι] [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β]

/-- The inner product on `ℂ^ι` in components. -/
theorem inner_toLp_toLp (v w : ι → ℂ) :
    ⟪WithLp.toLp 2 v, WithLp.toLp 2 w⟫_ℂ = ∑ i, conj (v i) * w i := by
  simp [PiLp.inner_apply, mul_comm]

/-- The orthonormal basis of `ℂ^ι` formed by an orthonormal family with `ι` members. -/
noncomputable def basisOfOrthonormalFamily (v : ι → EuclideanSpace ℂ ι) (hv : Orthonormal ℂ v) :
    OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι) :=
  OrthonormalBasis.mk hv (by
    rw [hv.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)])

/-- The unitary operator that maps the basis vector `i` to `v i`, for an orthonormal family `v`. -/
noncomputable def unitaryOfOrthonormal (v : ι → EuclideanSpace ℂ ι) (hv : Orthonormal ℂ v) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  (basisOfOrthonormalFamily v hv).repr.symm

variable {v : ι → EuclideanSpace ℂ ι} (hv : Orthonormal ℂ v)

/-- The components of `U ψ`. -/
theorem unitaryOfOrthonormal_apply_apply (ψ : EuclideanSpace ℂ ι) (j : ι) :
    unitaryOfOrthonormal v hv ψ j = ∑ i, ψ i * v i j := by
  rw [unitaryOfOrthonormal, ← OrthonormalBasis.sum_repr_symm]
  simp [basisOfOrthonormalFamily]

/-- `U` maps the basis vector `i` to `v i`. -/
theorem unitaryOfOrthonormal_single [DecidableEq ι] (i : ι) :
    unitaryOfOrthonormal v hv (EuclideanSpace.single i 1) = v i := by
  rw [unitaryOfOrthonormal, OrthonormalBasis.repr_symm_single]
  simp [basisOfOrthonormalFamily]

/-- The components of `U† ψ` are the inner products with the vectors `v i`. -/
theorem unitaryOfOrthonormal_symm_apply (ψ : EuclideanSpace ℂ ι) (i : ι) :
    (unitaryOfOrthonormal v hv).symm ψ i = ⟪v i, ψ⟫_ℂ := by
  rw [unitaryOfOrthonormal, LinearIsometryEquiv.symm_symm, OrthonormalBasis.repr_apply_apply]
  simp [basisOfOrthonormalFamily]

/-- The diagonal family `c i |i⟩` is orthonormal if all `c i` have modulus one. -/
theorem orthonormal_diagonal [DecidableEq ι] (c : ι → ℂ) (hc : ∀ i, ‖c i‖ = 1) :
    Orthonormal ℂ fun i => c i • EuclideanSpace.single i (1 : ℂ) := by
  have h := (EuclideanSpace.basisFun ι ℂ).orthonormal
  refine ⟨fun i => by simp [norm_smul, hc], fun i j hij => ?_⟩
  have h0 := h.2 hij
  simp only [EuclideanSpace.basisFun_apply] at h0
  simp [inner_smul_left, inner_smul_right, h0]

/-- The unitary operator that multiplies the component `i` by the phase `c i`. -/
noncomputable def diagonalUnitary [DecidableEq ι] (c : ι → ℂ) (hc : ∀ i, ‖c i‖ = 1) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  unitaryOfOrthonormal _ (orthonormal_diagonal c hc)

/-- The components of `diagonalUnitary c ψ`. -/
theorem diagonalUnitary_apply [DecidableEq ι] (c : ι → ℂ) (hc : ∀ i, ‖c i‖ = 1)
    (ψ : EuclideanSpace ℂ ι)
    (j : ι) : diagonalUnitary c hc ψ j = c j * ψ j := by
  rw [diagonalUnitary, unitaryOfOrthonormal_apply_apply, Finset.sum_eq_single j]
  · simp [mul_comm]
  · intro i _ hij
    simp [hij.symm]
  · simp

/-- The vectors `U |a⟩ ⊗ |b⟩` are orthonormal. -/
theorem orthonormal_onFirst (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    Orthonormal ℂ fun p : α × β => WithLp.toLp 2 fun q : α × β =>
      if q.2 = p.2 then U (EuclideanSpace.single p.1 1) q.1 else 0 := by
  rw [orthonormal_iff_ite]
  rintro ⟨a, b⟩ ⟨a', b'⟩
  have h : ⟪U (EuclideanSpace.single a 1), U (EuclideanSpace.single a' 1)⟫_ℂ
      = if a = a' then 1 else 0 := by
    rw [U.inner_map_map]
    simp [EuclideanSpace.inner_single_left, PiLp.single_apply]
  simp only [PiLp.inner_apply, RCLike.inner_apply] at h
  rw [inner_toLp_toLp, Fintype.sum_prod_type_right]
  by_cases hb : b = b'
  · subst hb
    rw [Finset.sum_eq_single b]
    · simpa [mul_comm] using h
    · intro c _ hc
      simp [hc]
    · simp
  · rw [Finset.sum_eq_zero, ite_eq_right (by simp [hb])]
    intro c _
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hc : c = b
    · subst hc
      simp [hb]
    · simp [hc]

/-- The operator `U ⊗ 1` on the register `ℂ^(α × β)`. -/
noncomputable def unitaryOnFirst (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    EuclideanSpace ℂ (α × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × β) :=
  unitaryOfOrthonormal _ (orthonormal_onFirst U)

/-- `U ⊗ 1` applies `U` to each slice with a fixed value of the second register. -/
theorem unitaryOnFirst_apply (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (ψ : EuclideanSpace ℂ (α × β)) (a : α) (b : β) :
    unitaryOnFirst U ψ (a, b) = U (WithLp.toLp 2 fun a' => ψ (a', b)) a := by
  have hdec : (WithLp.toLp 2 fun a' => ψ (a', b) : EuclideanSpace ℂ α)
      = ∑ a', ψ (a', b) • EuclideanSpace.single a' (1 : ℂ) := by
    ext x
    simp [Pi.single_apply]
  rw [unitaryOnFirst, unitaryOfOrthonormal_apply_apply, Fintype.sum_prod_type, hdec, map_sum]
  simp [map_smul, mul_ite]

section Reflection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `1 - 2 P` preserves norms for an orthogonal projection `P`. -/
theorem norm_sub_two_smul_starProjection {P : H →L[ℂ] H} (hP : IsStarProjection P) (v : H) :
    ‖v - (2 : ℂ) • P v‖ = ‖v‖ := by
  have hsymm : ∀ x y : H, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ := fun x y =>
    hP.isSelfAdjoint.isSymmetric x y
  have hidem : P (P v) = P v := by
    rw [← mul_apply_eq_comp, hP.isIdempotentElem.eq]
  have h : ⟪v, P v⟫_ℂ = ⟪P v, P v⟫_ℂ := by
    rw [hsymm, hidem]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [@norm_sub_sq ℂ, inner_smul_right, h, inner_self_eq_norm_sq_to_K, norm_smul]
  norm_num [← Complex.ofReal_pow]
  ring

/-- The unitary operator `1 - 2 P`: it changes the sign of the vectors in the range of the
orthogonal projection `P` and leaves those orthogonal to it. -/
noncomputable def reflectionOfStarProjection (P : H →L[ℂ] H) (hP : IsStarProjection P) :
    H ≃ₗᵢ[ℂ] H where
  toFun v := v - (2 : ℂ) • P v
  map_add' x y := by
    simp only [map_add, smul_add]
    abel
  map_smul' c x := by
    simp only [map_smul, RingHom.id_apply, smul_sub, smul_comm c]
  invFun v := v - (2 : ℂ) • P v
  left_inv v := by
    have hidem : P (P v) = P v := by
      rw [← mul_apply_eq_comp, hP.isIdempotentElem.eq]
    simp only [map_sub, map_smul, hidem]
    module
  right_inv v := by
    have hidem : P (P v) = P v := by
      rw [← mul_apply_eq_comp, hP.isIdempotentElem.eq]
    simp only [map_sub, map_smul, hidem]
    module
  norm_map' := norm_sub_two_smul_starProjection hP

/-- The action of `1 - 2 P`. -/
theorem reflectionOfStarProjection_apply (P : H →L[ℂ] H) (hP : IsStarProjection P) (v : H) :
    reflectionOfStarProjection P hP v = v - (2 : ℂ) • P v := rfl

end Reflection

end PhysicsMath.Mathematics
