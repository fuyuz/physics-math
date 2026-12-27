module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import PhysicsMath.Electromagnetism.Maxwell.Postulates

/-!
# The first variation of the action

Differentiates `∫ (ℒ(A + ε a) - ℒ(A)) d⁴x` with respect to `ε`. No physical assumption is used.
Since `ℒ` is quadratic in `A`, the change of the action is a polynomial of degree two in `ε`, so no
differentiation under the integral sign is needed.

## Main results
- `hasDerivAt_actionChange`: the derivative at `ε = 0` is
  `∫ (-½ F^μν(A) F_μν(a) - J^μ a_μ) d⁴x`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §30
-/

@[expose] public section

open MeasureTheory PhysicsMath.SpaceTime.Minkowski
open scoped ContDiff

namespace PhysicsMath.Electromagnetism.Maxwell

variable {A a : Potential} {J : Current}

/-- The field strength is linear in the potential. -/
theorem fieldStrength_add_smul (hA : Differentiable ℝ A) (ha : Differentiable ℝ a) (ε : ℝ)
    (x : FourVector) (μ ν : Fin 4) :
    fieldStrength (A + ε • a) x μ ν = fieldStrength A x μ ν + ε * fieldStrength a x μ ν := by
  have h : ∀ α β : Fin 4, partialDeriv α (fun y => (A + ε • a) y β) x
      = partialDeriv α (fun y => A y β) x + ε * partialDeriv α (fun y => a y β) x := by
    intro α β
    have hAβ : DifferentiableAt ℝ (fun y => A y β) x := differentiableAt_pi.1 (hA x) β
    have haβ : DifferentiableAt ℝ (fun y => a y β) x := differentiableAt_pi.1 (ha x) β
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [partialDeriv_add hAβ (haβ.const_mul ε), partialDeriv_const_mul ε haβ]
  simp only [fieldStrength, h]
  ring

/-- The coefficient of `ε` in `ℒ(A + ε a) - ℒ(A)`. -/
noncomputable def linearVariation (A a : Potential) (J : Current) (x : FourVector) : ℝ :=
  -(1 / 2) * ∑ μ, ∑ ν, fieldStrengthUp A x μ ν * fieldStrength a x μ ν - ∑ μ, J x μ * a x μ

/-- The coefficient of `ε²` in `ℒ(A + ε a) - ℒ(A)`. -/
noncomputable def quadraticVariation (a : Potential) (x : FourVector) : ℝ :=
  -(1 / 4) * ∑ μ, ∑ ν, fieldStrength a x μ ν * fieldStrengthUp a x μ ν

theorem lagrangianDensity_add_smul_sub (hA : Differentiable ℝ A) (ha : Differentiable ℝ a)
    (ε : ℝ) (x : FourVector) :
    lagrangianDensity (A + ε • a) J x - lagrangianDensity A J x
      = ε * linearVariation A a J x + ε ^ 2 * quadraticVariation a x := by
  simp only [lagrangianDensity, linearVariation, quadraticVariation, fieldStrengthUp,
    fieldStrength_add_smul hA ha, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_four]
  ring

/-- A continuous function times a compactly supported continuous function is integrable. -/
theorem integrable_mul_of_hasCompactSupport {f g : FourVector → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hgs : HasCompactSupport g) : Integrable fun x => f x * g x :=
  (hf.mul hg).integrable_of_hasCompactSupport hgs.mul_left

theorem hasCompactSupport_fieldStrength (ha : HasCompactSupport a) (μ ν : Fin 4) :
    HasCompactSupport fun x => fieldStrength a x μ ν := by
  have h : ∀ β : Fin 4, HasCompactSupport fun x => a x β := fun β =>
    ha.comp_left (g := fun v : Fin 4 → ℝ => v β) rfl
  exact (hasCompactSupport_partialDeriv (h ν)).sub (hasCompactSupport_partialDeriv (h μ))

theorem integrable_linearVariation (hA : ContDiff ℝ 2 A) (hJ : Continuous J)
    (ha : ContDiff ℝ 1 a) (has : HasCompactSupport a) : Integrable (linearVariation A a J) := by
  refine ((integrable_finsetSum _ fun μ _ => integrable_finsetSum _ fun ν _ => ?_).const_mul
    _).sub (integrable_finsetSum _ fun μ _ => ?_)
  · exact integrable_mul_of_hasCompactSupport
      (contDiff_fieldStrengthUp (n := 1) hA μ ν).continuous
      (contDiff_fieldStrength (n := 0) ha μ ν).continuous (hasCompactSupport_fieldStrength has μ ν)
  · exact integrable_mul_of_hasCompactSupport ((continuous_apply μ).comp hJ)
      ((continuous_apply μ).comp ha.continuous)
      (has.comp_left (g := fun v : Fin 4 → ℝ => v μ) rfl)

theorem integrable_quadraticVariation (ha : ContDiff ℝ 1 a) (has : HasCompactSupport a) :
    Integrable (quadraticVariation a) := by
  refine (integrable_finsetSum _ fun μ _ => integrable_finsetSum _ fun ν _ => ?_).const_mul _
  have hsupp : HasCompactSupport fun x => fieldStrengthUp a x μ ν :=
    (hasCompactSupport_fieldStrength has μ ν).mul_left
  exact integrable_mul_of_hasCompactSupport (contDiff_fieldStrength (n := 0) ha μ ν).continuous
    (contDiff_fieldStrengthUp (n := 0) ha μ ν).continuous hsupp

/-- **First variation of the action**: the derivative of `ε ↦ ∫ (ℒ(A + ε a) - ℒ(A))` at `ε = 0`
is the integral of the term of `ℒ(A + ε a) - ℒ(A)` that is linear in `ε`. -/
theorem hasDerivAt_actionChange (hA : ContDiff ℝ 2 A) (hJ : Continuous J) (ha : ContDiff ℝ 1 a)
    (has : HasCompactSupport a) :
    HasDerivAt (fun ε : ℝ => ∫ x, (lagrangianDensity (A + ε • a) J x - lagrangianDensity A J x))
      (∫ x, linearVariation A a J x) 0 := by
  have h1 := integrable_linearVariation hA hJ ha has
  have h2 := integrable_quadraticVariation ha has
  have hfun : (fun ε : ℝ => ∫ x, (lagrangianDensity (A + ε • a) J x - lagrangianDensity A J x))
      = fun ε => ε * (∫ x, linearVariation A a J x) + ε ^ 2 * ∫ x, quadraticVariation a x := by
    funext ε
    simp only [lagrangianDensity_add_smul_sub (hA.differentiable two_ne_zero)
      (ha.differentiable one_ne_zero)]
    rw [integral_add (h1.const_mul ε) (h2.const_mul (ε ^ 2)), integral_const_mul,
      integral_const_mul]
  rw [hfun]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (∫ x, linearVariation A a J x)).fun_add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (∫ x, quadraticVariation a x))

end PhysicsMath.Electromagnetism.Maxwell
