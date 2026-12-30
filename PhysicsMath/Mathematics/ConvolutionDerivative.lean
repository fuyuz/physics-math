module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PhysicsMath.Mathematics.VectorLaplacian

/-!
# Derivatives of a convolution

For a compactly supported smooth `f` and a locally integrable `g` on `ℝᵈ`, the partial
derivatives and the Laplacian of `f ⋆ g` fall on `f`. Pure analysis; no physical assumption is
used.

## Main results
- `partialDeriv_convolution_left`: `∂_i (f ⋆ g) = (∂_i f) ⋆ g`
- `vecLaplacian_convolution_left`: `Δ (f ⋆ g)(x) = ∫ Δf(t) g(x - t) dt`
-/

@[expose] public section

open MeasureTheory
open scoped Convolution

namespace PhysicsMath.Mathematics

variable {d : ℕ} {f h : (Fin d → ℝ) → ℂ}

/-- **The derivative of a convolution** falls on the factor with compact support. -/
theorem partialDeriv_convolution_left (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f)
    (hh : LocallyIntegrable h) (i : Fin d) :
    partialDeriv i (f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] h)
      = partialDeriv i f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] h := by
  funext x
  have d' := hfs.hasFDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℂ) (μ := volume) hf hh x
  have hex : ConvolutionExistsAt (fderiv ℝ f) h x
      ((ContinuousLinearMap.mul ℝ ℂ).precompL (Fin d → ℝ)) volume :=
    (hfs.fderiv ℝ).convolutionExists_left _ (hf.continuous_fderiv one_ne_zero) hh x
  rw [partialDeriv, d'.fderiv, convolution_def, ContinuousLinearMap.integral_apply hex,
    convolution_def]
  rfl

/-- **The Laplacian of a convolution** falls on the factor with compact support. -/
theorem vecLaplacian_convolution_left (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f)
    (hh : LocallyIntegrable h) (x : Fin d → ℝ) :
    vecLaplacian (f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] h) x
      = ∫ t, vecLaplacian f t * h (x - t) := by
  have d2 : ∀ i, partialDeriv i (partialDeriv i (f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] h))
      = partialDeriv i (partialDeriv i f) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] h := fun i => by
    rw [partialDeriv_convolution_left (hf.of_le one_le_two) hfs hh,
      partialDeriv_convolution_left (contDiff_partialDeriv (n := 1) hf)
        (hasCompactSupport_partialDeriv hfs) hh]
  have hex : ∀ i : Fin d, Integrable fun t => partialDeriv i (partialDeriv i f) t * h (x - t) :=
    fun i => (hasCompactSupport_partialDeriv (hasCompactSupport_partialDeriv hfs)
      ).convolutionExists_left (ContinuousLinearMap.mul ℝ ℂ)
      (continuous_partialDeriv (contDiff_partialDeriv (n := 1) hf)) hh x
  simp only [vecLaplacian, d2, convolution_def, ContinuousLinearMap.mul_apply', Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => hex i]

end PhysicsMath.Mathematics
