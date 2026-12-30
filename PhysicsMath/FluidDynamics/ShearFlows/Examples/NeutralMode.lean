module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.FluidDynamics.ShearFlows.Rayleigh

/-!
# Example: a neutral mode of a cosine profile

For `V = cos(μx₃)` with `μ² = k² + (π/h)²` the function `φ = sin(πx₃/h)` solves Rayleigh's equation
with `c = 0`. So `IsRayleighSolution` is satisfiable by a mode that is not zero. This mode neither
grows nor decays; the criteria of `Rayleigh.lean` speak about modes with `Im c ≠ 0`, and no
example of such a mode is given here.

## Physical assumptions
Those of `IsRayleighSolution`.

## Main results
- `isRayleighSolution_cos`
-/

@[expose] public section

open Real Complex

namespace PhysicsMath.FluidDynamics.ShearFlows

/-- A neutral mode: `V = cos(μx₃)`, `φ = sin(πx₃/h)`, `c = 0`, `μ² = k² + (π/h)²`. -/
theorem isRayleighSolution_cos {h k μ : ℝ} (hh : 0 < h) (hμ : μ ^ 2 = k ^ 2 + (π / h) ^ 2) :
    IsRayleighSolution h k 0 (fun z => Real.cos (μ * z)) fun z => (Real.sin (π / h * z) : ℝ) := by
  have lin : ∀ a z : ℝ, HasDerivAt (fun z : ℝ => a * z) a z := fun a z => by
    simpa using (hasDerivAt_id' z).const_mul a
  have dV : deriv (fun z => Real.cos (μ * z)) = fun z => -μ * Real.sin (μ * z) := funext fun z => by
    rw [(lin μ z).cos.deriv]
    ring
  have ddV : deriv (deriv fun z => Real.cos (μ * z)) = fun z => -μ ^ 2 * Real.cos (μ * z) := by
    rw [dV]
    funext z
    rw [((lin μ z).sin.const_mul (-μ)).deriv]
    ring
  have dφ : deriv (fun z => ((Real.sin (π / h * z) : ℝ) : ℂ))
      = fun z => ((π / h * Real.cos (π / h * z) : ℝ) : ℂ) := funext fun z => by
    rw [(lin _ z).sin.ofReal_comp.deriv, mul_comm]
  have ddφ : deriv (deriv fun z => ((Real.sin (π / h * z) : ℝ) : ℂ))
      = fun z => ((-(π / h) ^ 2 * Real.sin (π / h * z) : ℝ) : ℂ) := by
    rw [dφ]
    funext z
    rw [((lin _ z).cos.const_mul (π / h)).ofReal_comp.deriv]
    push_cast
    ring
  refine
    { height_pos := hh
      contDiff_profile := (contDiff_const.mul contDiff_id).cos
      contDiff_amplitude := ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id).sin
      eq := fun z _ => ?_
      lower := by simp
      upper := by rw [div_mul_cancel₀ _ hh.ne', Real.sin_pi, ofReal_zero] }
  have hμ' : (μ : ℂ) ^ 2 = (k : ℂ) ^ 2 + ((π / h : ℝ) : ℂ) ^ 2 := by exact_mod_cast hμ
  rw [ddφ, ddV]
  simp only [ofReal_mul, ofReal_neg, ofReal_pow, sub_zero]
  linear_combination ((Real.cos (μ * z) : ℝ) : ℂ) * ((Real.sin (π / h * z) : ℝ) : ℂ) * hμ'

end PhysicsMath.FluidDynamics.ShearFlows
