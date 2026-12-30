module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import PhysicsMath.Mathematics.PartialDeriv

/-!
# Integration by parts for compactly supported functions

What the variational principles of the field theories use: integration by parts on `Fin d → ℝ`
without boundary terms, and the fundamental lemma of the calculus of variations. Pure analysis; no
physical assumption is used.

## Main results
- `integral_mul_partialDeriv`: `∫ f ∂_i g = -∫ (∂_i f) g` if `g` has compact support
- `integral_mul_sum_partialDeriv_partialDeriv`: `∫ f Δg = ∫ (Δf) g` (Green's second identity)
- `eq_zero_of_integral_mul_eq_zero`: a continuous function whose integral against every smooth
  compactly supported function is zero vanishes
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace PhysicsMath.Mathematics

variable {d : ℕ}

/-- A continuous function times a compactly supported continuous function is integrable. -/
theorem integrable_mul_of_hasCompactSupport {f g : (Fin d → ℝ) → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hgs : HasCompactSupport g) : Integrable fun x => f x * g x :=
  (hf.mul hg).integrable_of_hasCompactSupport hgs.mul_left

/-- **Fundamental lemma of the calculus of variations**: a continuous function `g` is zero if
`∫ φ g = 0` for every smooth compactly supported `φ`. -/
theorem eq_zero_of_integral_mul_eq_zero {g : (Fin d → ℝ) → ℝ} (hg : Continuous g)
    (h : ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, φ x * g x = 0)
    (x : Fin d → ℝ) : g x = 0 := by
  have hae : ∀ᵐ y ∂volume, g y = 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero hg.locallyIntegrable
      fun φ hφ hφs => by simpa only [smul_eq_mul] using h φ hφ hφs
  exact congrFun (Measure.eq_of_ae_eq (g := fun _ => 0) hae hg continuous_const) x

/-- **Integration by parts**: `∫ f ∂_i g = -∫ (∂_i f) g` for `C¹` functions `f` and `g`, if `g` has
compact support. -/
theorem integral_mul_partialDeriv {f g : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g) (i : Fin d) :
    ∫ x, f x * partialDeriv i g x = -∫ x, partialDeriv i f x * g x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (integrable_mul_of_hasCompactSupport (continuous_partialDeriv hf) hg.continuous hgs)
    (integrable_mul_of_hasCompactSupport hf.continuous (continuous_partialDeriv hg)
      (hasCompactSupport_partialDeriv hgs))
    (integrable_mul_of_hasCompactSupport hf.continuous hg.continuous hgs)
    (fun x _ => hf.differentiable one_ne_zero x) (fun x _ => hg.differentiable one_ne_zero x)

/-- The integral of a total derivative `∂_i g` of a compactly supported `C¹` function is zero. -/
theorem integral_partialDeriv_eq_zero {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ 1 g)
    (hgs : HasCompactSupport g) (i : Fin d) : ∫ x, partialDeriv i g x = 0 := by
  simpa using integral_mul_partialDeriv (f := fun _ => 1) contDiff_const hg hgs i

/-- **Green's second identity** for the Laplacian: `∫ f Δg = ∫ (Δf) g` for `C²` functions, if `g`
has compact support. -/
theorem integral_mul_sum_partialDeriv_partialDeriv {f g : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (hgs : HasCompactSupport g) :
    ∫ x, f x * ∑ i, partialDeriv i (partialDeriv i g) x
      = ∫ x, (∑ i, partialDeriv i (partialDeriv i f) x) * g x := by
  have hd : ∀ {g : (Fin d → ℝ) → ℝ}, ContDiff ℝ 2 g → ∀ i, ContDiff ℝ 1 (partialDeriv i g) :=
    fun hg i => contDiff_partialDeriv (n := 1) hg
  have c2 : ∀ {g : (Fin d → ℝ) → ℝ}, ContDiff ℝ 2 g → ∀ i,
      Continuous (partialDeriv i (partialDeriv i g)) :=
    fun hg i => continuous_partialDeriv (hd hg i)
  have i1 : ∀ i, Integrable fun x => f x * partialDeriv i (partialDeriv i g) x := fun i =>
    integrable_mul_of_hasCompactSupport hf.continuous (c2 hg i)
      (hasCompactSupport_partialDeriv (hasCompactSupport_partialDeriv hgs))
  have i2 : ∀ i, Integrable fun x => partialDeriv i (partialDeriv i f) x * g x := fun i =>
    integrable_mul_of_hasCompactSupport (c2 hf i) hg.continuous hgs
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => i1 i, integral_finsetSum _ fun i _ => i2 i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_partialDeriv (hf.of_le one_le_two) (hd hg i)
      (hasCompactSupport_partialDeriv hgs),
    integral_mul_partialDeriv (hd hf i) (hg.of_le one_le_two) hgs, neg_neg]

end PhysicsMath.Mathematics
