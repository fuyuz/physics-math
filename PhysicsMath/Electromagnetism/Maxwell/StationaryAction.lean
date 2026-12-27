module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Measure.OpenPos
public import PhysicsMath.Electromagnetism.Maxwell.FieldEquations
public import PhysicsMath.Electromagnetism.Maxwell.FirstVariation

/-!
# Stationary action is equivalent to the inhomogeneous Maxwell equations

## Physical assumptions
- The principle of stationary action, `IsStationary` (from `Maxwell/Postulates.lean`).

## Main results
- `IsStationary.solvesMaxwell`: a stationary potential satisfies `∂_μ F^μν = J^ν`
- `SolvesMaxwell.isStationary`: a solution of `∂_μ F^μν = J^ν` is stationary
- `isStationary_iff_solvesMaxwell`: the two conditions are equivalent

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §30
-/

@[expose] public section

open MeasureTheory PhysicsMath.SpaceTime.Minkowski
open scoped ContDiff

namespace PhysicsMath.Electromagnetism.Maxwell

variable {A a : Potential} {J : Current}

/-- **Fundamental lemma of the calculus of variations** on spacetime: a continuous function `g` is
zero if `∫ φ g = 0` for every smooth compactly supported `φ`. -/
theorem eq_zero_of_integral_mul_eq_zero {g : FourVector → ℝ} (hg : Continuous g)
    (h : ∀ φ : FourVector → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, φ x * g x = 0)
    (x : FourVector) : g x = 0 := by
  have hae : ∀ᵐ y ∂volume, g y = 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero hg.locallyIntegrable
      fun φ hφ hφs => by simpa only [smul_eq_mul] using h φ hφ hφs
  exact congrFun (Measure.eq_of_ae_eq (g := fun _ => 0) hae hg continuous_const) x

/-- Integration by parts on spacetime: `∫ f ∂_μ g = -∫ (∂_μ f) g` for `C¹` functions `f` and `g`,
if `g` has compact support. -/
theorem integral_mul_partialDeriv {f g : FourVector → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g) (μ : Fin 4) :
    ∫ x, f x * partialDeriv μ g x = -∫ x, partialDeriv μ f x * g x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (integrable_mul_of_hasCompactSupport (continuous_partialDeriv hf) hg.continuous hgs)
    (integrable_mul_of_hasCompactSupport hf.continuous (continuous_partialDeriv hg)
      (hasCompactSupport_partialDeriv hgs))
    (integrable_mul_of_hasCompactSupport hf.continuous hg.continuous hgs)
    (fun x _ => hf.differentiable one_ne_zero x) (fun x _ => hg.differentiable one_ne_zero x)

/-- The integral of a total derivative `∂_μ g` of a compactly supported `C¹` function is zero. -/
theorem integral_partialDeriv_eq_zero {g : FourVector → ℝ} (hg : ContDiff ℝ 1 g)
    (hgs : HasCompactSupport g) (μ : Fin 4) : ∫ x, partialDeriv μ g x = 0 := by
  simpa using integral_mul_partialDeriv (f := fun _ => 1) contDiff_const hg hgs μ

/-- Contracting with the antisymmetric `F^μν` turns `-½ F^μν (∂_μ a_ν - ∂_ν a_μ)` into
`-F^μν ∂_μ a_ν`. -/
theorem linearVariation_eq_sum (A a : Potential) (J : Current) (x : FourVector) :
    linearVariation A a J x
      = ∑ ν, (-(∑ μ, fieldStrengthUp A x μ ν * partialDeriv μ (fun y => a y ν) x)
          - J x ν * a x ν) := by
  have h : ∑ μ, ∑ ν, fieldStrengthUp A x μ ν * fieldStrength a x μ ν
      = 2 * ∑ ν, ∑ μ, fieldStrengthUp A x μ ν * partialDeriv μ (fun y => a y ν) x := by
    have hswap : ∑ μ, ∑ ν, fieldStrengthUp A x μ ν * partialDeriv ν (fun y => a y μ) x
        = -∑ μ, ∑ ν, fieldStrengthUp A x μ ν * partialDeriv μ (fun y => a y ν) x := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      rw [fieldStrengthUp_antisymm, neg_mul]
    rw [Finset.sum_comm (f := fun ν μ => fieldStrengthUp A x μ ν
      * partialDeriv μ (fun y => a y ν) x)]
    simp only [fieldStrength, mul_sub, Finset.sum_sub_distrib]
    rw [hswap]
    ring
  rw [linearVariation, h, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

/-- The first variation after integration by parts:
`∫ (∂_μ F^μν - J^ν) a_ν d⁴x`. -/
theorem integral_linearVariation (hA : ContDiff ℝ 2 A) (hJ : Continuous J) (ha : ContDiff ℝ 1 a)
    (has : HasCompactSupport a) :
    ∫ x, linearVariation A a J x
      = ∑ ν, ∫ x, ((∑ μ, partialDeriv μ (fun y => fieldStrengthUp A y μ ν) x) - J x ν)
          * a x ν := by
  have hF : ∀ μ ν, ContDiff ℝ 1 fun x => fieldStrengthUp A x μ ν :=
    contDiff_fieldStrengthUp (n := 1) hA
  have haν : ∀ ν, ContDiff ℝ 1 fun x => a x ν := fun ν => contDiff_pi.1 ha ν
  have hasν : ∀ ν, HasCompactSupport fun x => a x ν := fun ν =>
    has.comp_left (g := fun v : Fin 4 → ℝ => v ν) rfl
  have hFda : ∀ μ ν, Integrable fun x =>
      fieldStrengthUp A x μ ν * partialDeriv μ (fun y => a y ν) x := fun μ ν =>
    integrable_mul_of_hasCompactSupport (hF μ ν).continuous (continuous_partialDeriv (haν ν))
      (hasCompactSupport_partialDeriv (hasν ν))
  have hdFa : ∀ μ ν, Integrable fun x =>
      partialDeriv μ (fun y => fieldStrengthUp A y μ ν) x * a x ν := fun μ ν =>
    integrable_mul_of_hasCompactSupport (continuous_partialDeriv (hF μ ν)) (haν ν).continuous
      (hasν ν)
  have hJa : ∀ ν, Integrable fun x => J x ν * a x ν := fun ν =>
    integrable_mul_of_hasCompactSupport ((continuous_apply ν).comp hJ) (haν ν).continuous (hasν ν)
  have hsum : ∀ ν, Integrable fun x =>
      ∑ μ, fieldStrengthUp A x μ ν * partialDeriv μ (fun y => a y ν) x := fun ν =>
    integrable_finsetSum _ fun μ _ => hFda μ ν
  have hdsum : ∀ ν, Integrable fun x =>
      ∑ μ, partialDeriv μ (fun y => fieldStrengthUp A y μ ν) x * a x ν := fun ν =>
    integrable_finsetSum _ fun μ _ => hdFa μ ν
  have hterm : ∀ ν, Integrable fun x =>
      -(∑ μ, fieldStrengthUp A x μ ν * partialDeriv μ (fun y => a y ν) x) - J x ν * a x ν :=
    fun ν => (hsum ν).fun_neg.sub (hJa ν)
  simp only [linearVariation_eq_sum, sub_mul, Finset.sum_mul]
  rw [integral_finsetSum _ fun ν _ => hterm ν]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [integral_sub (hsum ν).fun_neg (hJa ν), integral_sub (hdsum ν) (hJa ν), integral_neg,
    integral_finsetSum _ fun μ _ => hFda μ ν, integral_finsetSum _ fun μ _ => hdFa μ ν]
  simp only [integral_mul_partialDeriv (hF _ ν) (haν ν) (hasν ν), Finset.sum_neg_distrib,
    neg_neg]

/-- **Maxwell's equations from stationary action**: a potential making the action stationary
satisfies `∂_μ F^μν = J^ν`. -/
theorem IsStationary.solvesMaxwell (h : IsStationary J A) : SolvesMaxwell J A := by
  refine ⟨h.contDiff, fun x κ => sub_eq_zero.1 ?_⟩
  have hcont : Continuous fun y =>
      (∑ μ, partialDeriv μ (fun z => fieldStrengthUp A z μ κ) y) - J y κ :=
    (continuous_finsetSum _ fun μ _ =>
        continuous_partialDeriv (contDiff_fieldStrengthUp (n := 1) h.contDiff μ κ)).sub
      ((continuous_apply κ).comp h.continuous_current)
  refine eq_zero_of_integral_mul_eq_zero hcont (fun φ hφ hφs => ?_) x
  -- vary only the component `a_κ`
  set a : Potential := fun y => Pi.single κ (φ y) with ha_def
  have ha : ContDiff ℝ ∞ a := by
    refine contDiff_pi.2 fun ν => ?_
    rcases eq_or_ne ν κ with rfl | hν
    · simpa [ha_def] using hφ
    · simpa [ha_def, hν] using contDiff_const
  have has : HasCompactSupport a :=
    hφs.comp_left (g := fun t : ℝ => (Pi.single κ t : Fin 4 → ℝ)) (Pi.single_zero κ)
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by exact_mod_cast le_top)
  have h0 := (h.stationary a ha has).unique
    (hasDerivAt_actionChange h.contDiff h.continuous_current ha1 has)
  rw [integral_linearVariation h.contDiff h.continuous_current ha1 has,
    Finset.sum_eq_single κ] at h0
  · rw [h0]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [ha_def, Pi.single_eq_same, mul_comm]
  · intro ν _ hν
    simp [ha_def, hν]
  · simp

/-- A solution of `∂_μ F^μν = J^ν` makes the action stationary. -/
theorem SolvesMaxwell.isStationary (h : SolvesMaxwell J A) : IsStationary J A := by
  refine ⟨h.contDiff, h.continuous_current, fun a ha has => ?_⟩
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by exact_mod_cast le_top)
  have hd := hasDerivAt_actionChange h.contDiff h.continuous_current ha1 has
  rw [integral_linearVariation h.contDiff h.continuous_current ha1 has] at hd
  simpa only [h.equation, sub_self, zero_mul, integral_zero, Finset.sum_const_zero] using hd

/-- The action with current `J` is stationary at `A` if and only if `A` solves
`∂_μ F^μν = J^ν`. -/
theorem isStationary_iff_solvesMaxwell : IsStationary J A ↔ SolvesMaxwell J A :=
  ⟨IsStationary.solvesMaxwell, SolvesMaxwell.isStationary⟩

end PhysicsMath.Electromagnetism.Maxwell
