module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.StatisticalMechanics.SelfOrganization.AmplitudeEquations.Equation

/-!
# Disturbances of one wave number of a plane wave

The equation linearized at a plane wave does not mix the wave numbers: a disturbance
`w = W₁(t) cos kx + W₂(t) sin kx` with complex `W₁`, `W₂` solves it exactly if `W₁`, `W₂` obey a
system of two ordinary differential equations.

## Physical assumptions
None.

## Main results
- `isLinearizedGinzburgLandau_mode_iff`

## References
- I. S. Aranson, L. Kramer, *The world of the complex Ginzburg-Landau equation*,
  Rev. Mod. Phys. **74**, 99 (2002), doi 10.1103/RevModPhys.74.99
-/

@[expose] public section

open Complex
open scoped ComplexConjugate

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

variable {b c q R k : ℝ} {W₁ W₂ : ℝ → ℂ}

/-- The disturbance `W₁(t) cos kx + W₂(t) sin kx` of the wave number `k`. -/
noncomputable def disturbanceMode (k : ℝ) (W₁ W₂ : ℝ → ℂ) (t x : ℝ) : ℂ :=
  W₁ t * (Real.cos (k * x) : ℝ) + W₂ t * (Real.sin (k * x) : ℝ)

private theorem hasDerivAt_cos_sin (k : ℝ) (a d : ℂ) (x : ℝ) :
    HasDerivAt (fun y => a * (Real.cos (k * y) : ℝ) + d * (Real.sin (k * y) : ℝ))
      (k * d * (Real.cos (k * x) : ℝ) + -(k * a) * (Real.sin (k * x) : ℝ)) x := by
  have u : HasDerivAt (fun y => k * y) k x := by simpa using (hasDerivAt_id x).const_mul k
  refine ((u.cos.ofReal_comp.const_mul a).fun_add
    (u.sin.ofReal_comp.const_mul d)).congr_deriv ?_
  push_cast
  ring

theorem contDiff_disturbanceMode (k : ℝ) (W₁ W₂ : ℝ → ℂ) (t : ℝ) :
    ContDiff ℝ 2 (disturbanceMode k W₁ W₂ t) :=
  (contDiff_const.mul (ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id).cos)).add
    (contDiff_const.mul (ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id).sin))

theorem deriv_disturbanceMode (k : ℝ) (W₁ W₂ : ℝ → ℂ) (t x : ℝ) :
    deriv (disturbanceMode k W₁ W₂ t) x
      = k * W₂ t * (Real.cos (k * x) : ℝ) + -(k * W₁ t) * (Real.sin (k * x) : ℝ) :=
  (hasDerivAt_cos_sin k (W₁ t) (W₂ t) x).deriv

theorem iteratedDeriv_two_disturbanceMode (k : ℝ) (W₁ W₂ : ℝ → ℂ) (t x : ℝ) :
    iteratedDeriv 2 (disturbanceMode k W₁ W₂ t) x = -k ^ 2 * disturbanceMode k W₁ W₂ t x := by
  have e : deriv (disturbanceMode k W₁ W₂ t) = fun y => k * W₂ t * (Real.cos (k * y) : ℝ)
      + -(k * W₁ t) * (Real.sin (k * y) : ℝ) := funext (deriv_disturbanceMode k W₁ W₂ t)
  rw [iteratedDeriv_succ, iteratedDeriv_one, e, (hasDerivAt_cos_sin k _ _ x).deriv,
    disturbanceMode]
  ring

/-- **Disturbances of one wave number**: `W₁ cos kx + W₂ sin kx` with `k ≠ 0` solves the
linearized equation exactly if
`W₁' = (1 + ib)(-k² W₁ + 2iqk W₂) - (1 + ic) R² (W₁ + W̄₁)` and
`W₂' = (1 + ib)(-k² W₂ - 2iqk W₁) - (1 + ic) R² (W₂ + W̄₂)`. -/
theorem isLinearizedGinzburgLandau_mode_iff (hk : k ≠ 0) :
    IsLinearizedGinzburgLandau b c q R (disturbanceMode k W₁ W₂) ↔
      ∀ t, HasDerivAt W₁ ((1 + I * b) * (-k ^ 2 * W₁ t + 2 * I * q * k * W₂ t)
          - (1 + I * c) * R ^ 2 * (W₁ t + conj (W₁ t))) t ∧
        HasDerivAt W₂ ((1 + I * b) * (-k ^ 2 * W₂ t - 2 * I * q * k * W₁ t)
          - (1 + I * c) * R ^ 2 * (W₂ t + conj (W₂ t))) t := by
  have rhs : ∀ t x, (1 + I * b) * (iteratedDeriv 2 (disturbanceMode k W₁ W₂ t) x
        + 2 * I * q * deriv (disturbanceMode k W₁ W₂ t) x)
      - (1 + I * c) * R ^ 2 * (disturbanceMode k W₁ W₂ t x
        + conj (disturbanceMode k W₁ W₂ t x))
      = ((1 + I * b) * (-k ^ 2 * W₁ t + 2 * I * q * k * W₂ t)
          - (1 + I * c) * R ^ 2 * (W₁ t + conj (W₁ t))) * (Real.cos (k * x) : ℝ)
        + ((1 + I * b) * (-k ^ 2 * W₂ t - 2 * I * q * k * W₁ t)
          - (1 + I * c) * R ^ 2 * (W₂ t + conj (W₂ t))) * (Real.sin (k * x) : ℝ) := by
    intro t x
    rw [iteratedDeriv_two_disturbanceMode, deriv_disturbanceMode]
    simp only [disturbanceMode, map_add, map_mul, conj_ofReal]
    ring
  constructor
  · intro h t
    have hx : k * (Real.pi / 2 / k) = Real.pi / 2 := by field_simp
    have h0 := h.equation t 0
    have h1 := h.equation t (Real.pi / 2 / k)
    rw [rhs] at h0 h1
    simp only [disturbanceMode, mul_zero, Real.cos_zero, Real.sin_zero, ofReal_one, ofReal_zero,
      mul_one, add_zero] at h0
    simp only [disturbanceMode, hx, Real.cos_pi_div_two, Real.sin_pi_div_two, ofReal_one,
      ofReal_zero, mul_one, mul_zero, zero_add] at h1
    exact ⟨h0, h1⟩
  · intro h
    refine ⟨contDiff_disturbanceMode k W₁ W₂, fun t x => ?_⟩
    rw [rhs]
    exact ((h t).1.mul_const _).fun_add ((h t).2.mul_const _)

end PhysicsMath.StatisticalMechanics.SelfOrganization
