module

public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.Basic

/-!
# A branch of simple roots of an equation with a parameter

If `F (0, σ₀) = 0` and `∂F/∂σ ≠ 0` there, then there is a root `σ(k)` near `σ₀` for every small
complex `k`, with `σ'(0) = -(∂F/∂k)/(∂F/∂σ)`. Pure analysis; no physical assumption is used.

## Main results
- `exists_root_branch`
-/

@[expose] public section

open Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- **The implicit function theorem** for one complex equation in two complex variables. -/
theorem exists_root_branch {F : ℂ × ℂ → ℂ} {a d σ₀ : ℂ}
    (hF : HasStrictFDerivAt F
      (a • ContinuousLinearMap.fst ℂ ℂ ℂ + d • ContinuousLinearMap.snd ℂ ℂ ℂ) (0, σ₀))
    (h0 : F (0, σ₀) = 0) (hd : d ≠ 0) :
    ∃ σ : ℂ → ℂ, σ 0 = σ₀ ∧ HasDerivAt σ (-a / d) 0 ∧ ∀ᶠ k in 𝓝 0, F (k, σ k) = 0 := by
  set L := a • ContinuousLinearMap.fst ℂ ℂ ℂ + d • ContinuousLinearMap.snd ℂ ℂ ℂ with hL
  have hr : L.comp (ContinuousLinearMap.inr ℂ ℂ ℂ)
      = (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 d hd) : ℂ →L[ℂ] ℂ) := by
    refine ContinuousLinearMap.ext_ring ?_
    simp [hL]
  have hi : (L.comp (ContinuousLinearMap.inr ℂ ℂ ℂ)).IsInvertible := ⟨_, hr.symm⟩
  set σ := hF.implicitFunctionOfProdDomain hi with hσ
  have h00 : σ 0 = σ₀ :=
    ((hF.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi).self_of_nhds).1 rfl
  refine ⟨σ, h00, ?_, ?_⟩
  · have h := (hF.hasStrictFDerivAt_implicitFunctionOfProdDomain hi).hasFDerivAt.hasDerivAt
    refine h.congr_deriv ?_
    have hinv : (L.comp (ContinuousLinearMap.inr ℂ ℂ ℂ)).inverse (a : ℂ) = a / d := by
      rw [hr, ContinuousLinearMap.inverse_equiv]
      simp [ContinuousLinearEquiv.unitsEquivAut, div_eq_mul_inv]
    have e : L.comp (ContinuousLinearMap.inl ℂ ℂ ℂ) 1 = a := by simp [hL]
    rw [neg_apply, ContinuousLinearMap.comp_apply, e, hinv, neg_div]
  · exact (hF.eventually_apply_implicitFunctionOfProdDomain hi).mono fun k hk => hk.trans h0

end PhysicsMath.Mathematics
