module

public import PhysicsMath.GaugeTheory.YangMills.Basic

/-!
# Why there is a gauge field

A gauge transformation multiplies a matter field by a matrix `U(x)` that depends on the event. The
ordinary derivative `∂_μ ψ` then transforms like `ψ` only if `U` is constant. The covariant
derivative `D_μ ψ = ∂_μ ψ + A_μ ψ` transforms like `ψ`, for every `ψ`, exactly if the potential
transforms as `A_μ → U A_μ U⁻¹ - (∂_μ U) U⁻¹`. So a theory whose laws involve derivatives of `ψ`
and are to be invariant under such transformations needs a field `A` with this transformation law.

This is a statement about the definitions; nothing is assumed about nature.

## Main results
- `forall_partialDeriv_gauge_iff`: `∂(Uψ) = U ∂ψ` for every `ψ` ↔ `∂U = 0`
- `forall_covDeriv_gauge_iff`: `D'(Uψ) = U Dψ` for every `ψ` ↔ `A' = gaugeTransform U A`
- `gaugeTransform_one`, `gaugeTransform_mul`, `gaugeTransform_inv_cancel`: the transformations
  compose like the group
- `gaugeTransform_takesValues`: for a compatible `G` and `𝔤`, the transformed potential is again
  `𝔤`-valued

## References
- C. N. Yang, R. L. Mills, *Conservation of isotopic spin and isotopic gauge invariance*, Phys. Rev.
  96 (1954) 191
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §15.1
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open scoped ContDiff Matrix.Norms.Operator

namespace PhysicsMath.GaugeTheory.YangMills

variable {n : ℕ} {G : Subgroup (unitaryGroup (Fin n) ℂ)} {m : ℕ∞ω} {U V : FourVector → G}
  {A A' : Potential n} {𝔤 : GaugeAlgebra n}

/-- `∂_μ (U ψ) = (∂_μ U) ψ + U ∂_μ ψ`. -/
theorem partialDeriv_gauge_matter {ψ : MatterField n} {x : FourVector}
    (hU : DifferentiableAt ℝ (mat U) x) (hψ : DifferentiableAt ℝ ψ x) (μ : Fin 4) :
    partialDeriv μ (fun y => mat U y *ᵥ ψ y) x
      = partialDeriv μ (mat U) x *ᵥ ψ x + mat U x *ᵥ partialDeriv μ ψ x :=
  partialDeriv_mulVec hU hψ

/-- A matrix that annihilates every value of every differentiable matter field at `x` is zero. -/
theorem matrix_eq_zero_of_forall_mulVec {M : CMatrix n} {x : FourVector}
    (h : ∀ ψ : MatterField n, Differentiable ℝ ψ → M *ᵥ ψ x = 0) : M = 0 :=
  Matrix.ext_of_mulVec_single fun i => by
    rw [zero_mulVec]
    exact h (fun _ => Pi.single i 1) (differentiable_const _)

/-- **The ordinary derivative is not covariant**: `∂_μ (U ψ) = U ∂_μ ψ` holds for every `ψ` only if
`U` is constant. -/
theorem forall_partialDeriv_gauge_iff (hU : Differentiable ℝ (mat U)) :
    (∀ ψ : MatterField n, Differentiable ℝ ψ → ∀ x μ,
        partialDeriv μ (fun y => mat U y *ᵥ ψ y) x = mat U x *ᵥ partialDeriv μ ψ x)
      ↔ ∀ x μ, partialDeriv μ (mat U) x = 0 := by
  constructor
  · intro h x μ
    refine matrix_eq_zero_of_forall_mulVec (x := x) fun ψ hψ => ?_
    have := h ψ hψ x μ
    rwa [partialDeriv_gauge_matter (hU x) (hψ x), add_eq_right] at this
  · intro h ψ hψ x μ
    rw [partialDeriv_gauge_matter (hU x) (hψ x), h, zero_mulVec, zero_add]

/-- The covariant derivative of `U ψ` with the transformed potential is `U` times that of `ψ`. -/
theorem covDeriv_gaugeTransform {ψ : MatterField n} {x : FourVector}
    (hU : DifferentiableAt ℝ (mat U) x) (hψ : DifferentiableAt ℝ ψ x) (A : Potential n)
    (μ : Fin 4) :
    covDeriv (gaugeTransform U A) (fun y => mat U y *ᵥ ψ y) x μ = mat U x *ᵥ covDeriv A ψ x μ := by
  have h : gaugeTransform U A x μ * mat U x
      = mat U x * A x μ - partialDeriv μ (mat U) x := by
    simp only [gaugeTransform, Matrix.sub_mul, Matrix.mul_assoc, star_mul_mat, Matrix.mul_one]
  simp only [covDeriv, partialDeriv_gauge_matter hU hψ, mulVec_add, mulVec_mulVec, h, sub_mulVec]
  abel

/-- **The gauge potential**: the covariant derivative with `A'` of `U ψ` is `U` times the covariant
derivative with `A` of `ψ`, for every `ψ`, if and only if
`A'_μ = U A_μ U⁻¹ - (∂_μ U) U⁻¹`. -/
theorem forall_covDeriv_gauge_iff (hU : Differentiable ℝ (mat U)) :
    (∀ ψ : MatterField n, Differentiable ℝ ψ → ∀ x μ,
        covDeriv A' (fun y => mat U y *ᵥ ψ y) x μ = mat U x *ᵥ covDeriv A ψ x μ)
      ↔ A' = gaugeTransform U A := by
  constructor
  · intro h
    funext x μ
    have h0 : (A' x μ - gaugeTransform U A x μ) * mat U x = 0 := by
      refine matrix_eq_zero_of_forall_mulVec (x := x) fun ψ hψ => ?_
      have h1 := h ψ hψ x μ
      rw [← covDeriv_gaugeTransform (hU x) (hψ x) A] at h1
      simp only [covDeriv, add_right_inj] at h1
      rw [← mulVec_mulVec, sub_mulVec, h1, sub_self]
    have h2 := congrArg (· * star (mat U x)) h0
    simp only [Matrix.mul_assoc, mat_mul_star, Matrix.mul_one, Matrix.zero_mul] at h2
    exact sub_eq_zero.1 h2
  · rintro rfl ψ hψ x μ
    exact covDeriv_gaugeTransform (hU x) (hψ x) A μ

/-- The constant transformation `1` does nothing. -/
@[simp]
theorem gaugeTransform_one (A : Potential n) : gaugeTransform (1 : FourVector → G) A = A := by
  funext x μ
  have h : mat (1 : FourVector → G) = fun _ => (1 : CMatrix n) := rfl
  simp [gaugeTransform, h]

/-- **Gauge transformations compose like the group**: transforming with `V` and then with `U` is
transforming with `U V`. -/
theorem gaugeTransform_mul (hU : Differentiable ℝ (mat U)) (hV : Differentiable ℝ (mat V))
    (A : Potential n) :
    gaugeTransform (U * V) A = gaugeTransform U (gaugeTransform V A) := by
  funext x μ
  have h : mat (U * V) = fun y => mat U y * mat V y := rfl
  simp only [gaugeTransform, h, partialDeriv_matrix_mul (hU x) (hV x), star_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc, mat_mul_star_assoc]
  abel

theorem differentiable_mat_inv (hU : Differentiable ℝ (mat U)) : Differentiable ℝ (mat U⁻¹) :=
  fun x => differentiableAt_star (hU x)

theorem contDiff_mat_inv (hU : ContDiff ℝ m (mat U)) : ContDiff ℝ m (mat U⁻¹) :=
  contDiff_star hU

/-- Transforming with `U` and then with `U⁻¹` restores the potential. -/
theorem gaugeTransform_inv_cancel (hU : Differentiable ℝ (mat U)) (A : Potential n) :
    gaugeTransform U⁻¹ (gaugeTransform U A) = A := by
  rw [← gaugeTransform_mul (differentiable_mat_inv hU) hU, inv_mul_cancel, gaugeTransform_one]

/-- A `Cᵐ⁺¹` gauge transformation of a `Cᵐ` potential is `Cᵐ`. -/
theorem contDiff_gaugeTransform (hU : ContDiff ℝ (m + 1) (mat U)) (hA : ContDiff ℝ m A) :
    ContDiff ℝ m (gaugeTransform U A) := by
  refine contDiff_pi.2 fun μ => ?_
  have hU' : ContDiff ℝ m (mat U) := hU.of_le le_self_add
  exact ((hU'.mul (contDiff_component hA μ)).mul (contDiff_star hU')).sub
    ((contDiff_partialDeriv hU).mul (contDiff_star hU'))

/-- For a compatible `G` and `𝔤`, the transform of a `𝔤`-valued potential is `𝔤`-valued. -/
theorem gaugeTransform_takesValues (hc : IsCompatible G 𝔤) (hU : Differentiable ℝ (mat U))
    (hA : TakesValues 𝔤 A) : TakesValues 𝔤 (gaugeTransform U A) := fun x μ =>
  sub_mem (hc.conj_mem _ (U x).2 _ (hA x μ)) (hc.deriv_mem U hU x μ)

end PhysicsMath.GaugeTheory.YangMills
