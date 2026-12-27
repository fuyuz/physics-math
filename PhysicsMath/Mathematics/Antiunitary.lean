module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Antiunitary operators

An antiunitary operator is a conjugate-linear isometric bijection `Θ` of a complex inner product
space. Pure mathematics; no physical assumption is used.

## Main definitions
- `antiConj Θ X`: the linear operator `Θ X Θ⁻¹`

## Main results
- `inner_antiunitary`: `⟪Θx, Θy⟫ = ⟪y, x⟫`
- `trace_antiConj`: `Tr (Θ X Θ⁻¹) = conj (Tr X)`
- `antiConj_exp`: `Θ (exp X) Θ⁻¹ = exp (Θ X Θ⁻¹)`
-/

@[expose] public section

open NormedSpace
open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (Θ : H ≃ₗᵢ⋆[ℂ] H)

/-- `⟪Θx, Θy⟫ = ⟪y, x⟫`: an antiunitary operator conjugates inner products. -/
theorem inner_antiunitary (x y : H) : ⟪Θ x, Θ y⟫_ℂ = ⟪y, x⟫_ℂ := by
  have hI : Complex.I • Θ y = Θ (-(Complex.I • y)) := by
    rw [map_neg, Θ.map_smulₛₗ, Complex.conj_I, neg_smul, neg_neg]
  have h1 : ‖Θ x + Θ y‖ = ‖x + y‖ := by rw [← map_add, Θ.norm_map]
  have h2 : ‖Θ x - Θ y‖ = ‖x - y‖ := by rw [← map_sub, Θ.norm_map]
  have h3 : ‖Θ x - Complex.I • Θ y‖ = ‖x + Complex.I • y‖ := by
    rw [hI, ← map_sub, Θ.norm_map, sub_neg_eq_add]
  have h4 : ‖Θ x + Complex.I • Θ y‖ = ‖x - Complex.I • y‖ := by
    rw [hI, ← map_add, Θ.norm_map, ← sub_eq_add_neg]
  rw [← inner_conj_symm y x, inner_eq_sum_norm_sq_div_four (Θ x), inner_eq_sum_norm_sq_div_four x]
  simp only [RCLike.I_to_complex, h1, h2, h3, h4, map_div₀, map_add, map_sub, map_mul, map_pow,
    Complex.conj_I, map_ofNat]
  simp only [RCLike.conj_ofReal]
  ring

/-- The linear operator `Θ X Θ⁻¹`. -/
noncomputable def antiConj (X : H →L[ℂ] H) : H →L[ℂ] H :=
  ((Θ.toContinuousLinearEquiv : H →SL[starRingEnd ℂ] H).comp X).comp
    (Θ.symm.toContinuousLinearEquiv : H →SL[starRingEnd ℂ] H)

theorem antiConj_apply (X : H →L[ℂ] H) (v : H) : antiConj Θ X v = Θ (X (Θ.symm v)) := rfl

/-- `Θ X Θ⁻¹ = Y` if `Θ X = Y Θ`. -/
theorem antiConj_eq {X Y : H →L[ℂ] H} (h : ∀ x, Θ (X x) = Y (Θ x)) : antiConj Θ X = Y :=
  ContinuousLinearMap.ext fun v => by rw [antiConj_apply, h, Θ.apply_symm_apply]

theorem antiConj_mul (X Y : H →L[ℂ] H) : antiConj Θ (X * Y) = antiConj Θ X * antiConj Θ Y :=
  ContinuousLinearMap.ext fun v => by
    simp only [antiConj_apply, mul_apply_eq_comp, Θ.symm_apply_apply]

theorem antiConj_sub (X Y : H →L[ℂ] H) : antiConj Θ (X - Y) = antiConj Θ X - antiConj Θ Y :=
  ContinuousLinearMap.ext fun v => by simp [antiConj_apply]

/-- `Θ (c X) Θ⁻¹ = c̄ Θ X Θ⁻¹`. -/
theorem antiConj_smul (c : ℂ) (X : H →L[ℂ] H) : antiConj Θ (c • X) = conj c • antiConj Θ X :=
  ContinuousLinearMap.ext fun v => by
    simp only [antiConj_apply, smul_apply, Θ.map_smulₛₗ]

/-- Conjugation by `Θ` as a ring homomorphism. -/
noncomputable def antiConjHom : (H →L[ℂ] H) →+* (H →L[ℂ] H) where
  toFun := antiConj Θ
  map_one' := ContinuousLinearMap.ext fun v => by simp [antiConj_apply]
  map_mul' := antiConj_mul Θ
  map_zero' := ContinuousLinearMap.ext fun v => by simp [antiConj_apply]
  map_add' X Y := ContinuousLinearMap.ext fun v => by simp [antiConj_apply]

theorem continuous_antiConj : Continuous (antiConj Θ) := by
  refine AddMonoidHomClass.continuous_of_bound (antiConjHom Θ) 1 fun X => ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X) fun v => ?_
  change ‖Θ (X (Θ.symm v))‖ ≤ _
  rw [Θ.norm_map]
  refine (X.le_opNorm _).trans_eq ?_
  rw [Θ.symm.norm_map]

/-- `Θ (exp X) Θ⁻¹ = exp (Θ X Θ⁻¹)`. -/
theorem antiConj_exp [CompleteSpace H] (X : H →L[ℂ] H) :
    antiConj Θ (exp X) = exp (antiConj Θ X) := by
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  exact map_exp (antiConjHom Θ) (continuous_antiConj Θ) X

/-- `Tr (Θ X Θ⁻¹)` is the complex conjugate of `Tr X`. -/
theorem trace_antiConj [FiniteDimensional ℂ H] (X : H →L[ℂ] H) :
    LinearMap.trace ℂ H (antiConj Θ X : H →ₗ[ℂ] H)
      = conj (LinearMap.trace ℂ H (X : H →ₗ[ℂ] H)) := by
  set b := stdOrthonormalBasis ℂ H
  have horth : Orthonormal ℂ fun i => Θ (b i) := by
    refine ⟨fun i => by rw [Θ.norm_map, b.norm_eq_one], fun i j hij => ?_⟩
    simp only [inner_antiunitary]
    exact b.inner_eq_zero hij.symm
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range fun i => Θ (b i)) := by
    rw [horth.linearIndependent.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin])]
  set c := OrthonormalBasis.mk horth hspan with hc
  rw [LinearMap.trace_eq_sum_inner (antiConj Θ X : H →ₗ[ℂ] H) c,
    LinearMap.trace_eq_sum_inner (X : H →ₗ[ℂ] H) b, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hc, OrthonormalBasis.coe_mk, ContinuousLinearMap.coe_coe, antiConj_apply,
    Θ.symm_apply_apply, inner_antiunitary]
  rw [inner_conj_symm]

end PhysicsMath.Mathematics
