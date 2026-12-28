module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Velocity and acceleration of a `C²` curve

A curve that is `C²` on an open set of times has a velocity and an acceleration at each of these
times. Pure analysis; no physical assumption is used.

## Main results
- `hasDerivAt_of_contDiffOn`, `hasDerivAt_deriv_of_contDiffOn`
- `differentiableAt_of_contDiffOn`, `differentiableAt_deriv_of_contDiffOn`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

/-- A curve that is `C²` on an open set has a velocity there. -/
theorem hasDerivAt_of_contDiffOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {x : ℝ → F} {s : Set ℝ} {t : ℝ} (hs : IsOpen s) (hx : ContDiffOn ℝ 2 x s)
    (ht : t ∈ s) :
    HasDerivAt x (deriv x t) t :=
  ((hx.contDiffAt (hs.mem_nhds ht)).differentiableAt two_ne_zero).hasDerivAt

/-- A curve that is `C²` on an open set has an acceleration there. -/
theorem hasDerivAt_deriv_of_contDiffOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {x : ℝ → F} {s : Set ℝ} {t : ℝ} (hs : IsOpen s) (hx : ContDiffOn ℝ 2 x s)
    (ht : t ∈ s) :
    HasDerivAt (deriv x) (deriv (deriv x) t) t := by
  have hv : ContDiffOn ℝ 1 (deriv x) s := hx.deriv_of_isOpen hs (by norm_num)
  exact ((hv.contDiffAt (hs.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt

theorem differentiableAt_of_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {s : Set ℝ} {t : ℝ} (hs : IsOpen s) (hf : ContDiffOn ℝ 2 f s) (ht : t ∈ s) :
    DifferentiableAt ℝ f t :=
  (hf.contDiffAt (hs.mem_nhds ht)).differentiableAt two_ne_zero

theorem differentiableAt_deriv_of_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {s : Set ℝ} {t : ℝ} (hs : IsOpen s) (hf : ContDiffOn ℝ 2 f s) (ht : t ∈ s) :
    DifferentiableAt ℝ (deriv f) t := by
  have h : ContDiffOn ℝ 1 (deriv f) s := hf.deriv_of_isOpen hs (by norm_num)
  exact (h.contDiffAt (hs.mem_nhds ht)).differentiableAt one_ne_zero

end PhysicsMath.Mathematics
