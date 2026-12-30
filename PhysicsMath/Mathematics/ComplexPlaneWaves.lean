module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.Mathematics.PlaneWaveDerivatives

/-!
# Derivatives of complex plane waves

The function `e^{i(k·x − ωt)}` on spacetime `(t, x₁, x₂, x₃)`. Pure analysis; no physical
assumption is used.

## Main definitions
- `complexWave k ω`

## Main results
- `partialDeriv_complexWave`: `∂_κ (a e) = a (i κ_κ) e` with `κ = (−ω, k)`
-/

@[expose] public section

open Complex

namespace PhysicsMath.Mathematics

/-- The complex plane wave `e^{i(k·x − ωt)}`. -/
noncomputable def complexWave (k : Fin 3 → ℝ) (ω : ℝ) : (Fin 4 → ℝ) → ℂ :=
  fun x => exp (I * (wavePhase k ω x : ℂ))

variable {k : Fin 3 → ℝ} {ω : ℝ}

theorem complexWave_ne_zero (x : Fin 4 → ℝ) : complexWave k ω x ≠ 0 := exp_ne_zero _

theorem contDiff_complexWave {n : WithTop ℕ∞} : ContDiff ℝ n (complexWave k ω) :=
  (contDiff_const.mul (ofRealCLM.contDiff.comp contDiff_wavePhase)).cexp

theorem partialDeriv_complexWave (a : ℂ) (κ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv κ (fun y => a * complexWave k ω y) x
      = a * (I * (((Matrix.vecCons (-ω) k : Fin 4 → ℝ) κ : ℝ) : ℂ) * complexWave k ω x) := by
  have h : HasFDerivAt (complexWave k ω)
      (complexWave k ω x • (I • ofRealCLM.comp (wavePhase k ω))) x :=
    ((ofRealCLM.comp (wavePhase k ω)).hasFDerivAt.const_mul I).cexp
  rw [partialDeriv, (h.const_mul a).fderiv]
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, ofRealCLM_apply,
    wavePhase_single, smul_eq_mul]
  ring

end PhysicsMath.Mathematics
