module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Solutions of linear systems that depend on parameters

The solution of `A y (v y) = b y` in a finite-dimensional space is differentiable in the parameter
`y` if `A` and `b` are and `A y` is injective near by. Pure analysis; no physical assumption is used.

## Main results
- `differentiableAt_of_apply_eq`
-/

@[expose] public section

open Filter
open scoped Topology

namespace PhysicsMath.Mathematics

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {x : E}

/-- **The solution of `A y (v y) = b y`** with injective, differentiable operators and a
differentiable right-hand side is differentiable. -/
theorem differentiableAt_of_apply_eq {A : E → F →L[ℝ] F} {v b : E → F}
    (hA : DifferentiableAt ℝ A x) (hb : DifferentiableAt ℝ b x)
    (hinj : ∀ᶠ y in 𝓝 x, Function.Injective (A y)) (h : ∀ᶠ y in 𝓝 x, A y (v y) = b y) :
    DifferentiableAt ℝ v x := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have hunit : ∀ᶠ y in 𝓝 x, IsUnit (A y) := hinj.mono fun y hy =>
    ContinuousLinearMap.isUnit_iff_bijective.mpr
      ⟨hy, LinearMap.surjective_of_injective (f := (A y).toLinearMap) hy⟩
  have hd := ((differentiableAt_inverse (𝕜 := ℝ) hunit.self_of_nhds).comp x hA).clm_apply hb
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hunit, h] with y hy hy'
  have e : Ring.inverse (A y) (A y (v y)) = v y := by
    rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hy, one_apply_eq_self]
  rw [Function.comp_apply, ← hy', e]

end PhysicsMath.Mathematics
