module

public import PhysicsMath.CondensedMatter.QuantumHall.Basic
public import PhysicsMath.QuantumMechanics.HarmonicOscillator.Eigenfunctions

/-!
# The Landau gauge

In the gauge `A = (-By, 0)` the Hamiltonian does not depend on `x`. For a plane wave
`e^{ikx} φ(y)` it is the Hamiltonian of a harmonic oscillator of the cyclotron frequency, acting on
`φ`, centred at `y_k = -ℓ²k`.

## Physical assumptions
Those of `Basic.lean`.

## Main definitions
- `planeWave k φ`, `landauOscillator`, `guidingCentre`, `landauState`

## Main results
- `hamiltonianAt_planeWave`: the reduction to one variable
- `hamiltonianAt_landauState`: `e^{ikx} φₙ(y + ℓ²k)` has the energy `ħω_c (n + 1/2)` for every
  wave number `k`

## References
- L. Landau, *Diamagnetismus der Metalle*, Z. Phys. **64**, 629 (1930)
-/

@[expose] public section

open Complex SchwartzMap
open scoped SchwartzMap ContDiff

namespace PhysicsMath.CondensedMatter.QuantumHall

open PhysicsMath.QuantumMechanics.HarmonicOscillator

variable (p : ChargedParticle)

/-- The plane wave `e^{ikx} φ(y)`. -/
noncomputable def planeWave (k : ℝ) (φ : ℝ → ℂ) (r : ℝ × ℝ) : ℂ :=
  exp (I * (k * r.1 : ℝ)) * φ r.2

theorem hasFDerivAt_planeWave (k : ℝ) {φ : ℝ → ℂ} {r : ℝ × ℝ} (hφ : DifferentiableAt ℝ φ r.2) :
    HasFDerivAt (planeWave k φ)
      (exp (I * (k * r.1 : ℝ)) • (deriv φ r.2 • ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
        + φ r.2 • exp (I * (k * r.1 : ℝ))
          • (I • ofRealCLM.comp (k • ContinuousLinearMap.fst ℝ ℝ ℝ))) r := by
  have h1 : HasFDerivAt (fun r : ℝ × ℝ => ((k * r.1 : ℝ) : ℂ))
      (ofRealCLM.comp (k • ContinuousLinearMap.fst ℝ ℝ ℝ)) r :=
    ofRealCLM.hasFDerivAt.comp r (hasFDerivAt_fst.const_mul k)
  have h2 : HasFDerivAt (fun r : ℝ × ℝ => φ r.2)
      (deriv φ r.2 • ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) r := by
    refine (hφ.hasDerivAt.hasFDerivAt.comp r hasFDerivAt_snd).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp [mul_comm]
  exact (h1.const_mul I).cexp.mul h2

/-- `π_x` on a plane wave multiplies by `ħk + qBy`. -/
theorem kineticX_planeWave (k : ℝ) {φ : ℝ → ℂ} (hφ : Differentiable ℝ φ) :
    kineticX p (linearGauge p 0).toFun (planeWave k φ)
      = planeWave k fun y => (p.hbar * k + p.charge * p.field * y : ℝ) * φ y := by
  funext r
  rw [kineticX, partialX, (hasFDerivAt_planeWave k (hφ r.2)).fderiv]
  simp only [linearGauge_apply, planeWave, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ofRealCLM_apply, smul_eq_mul, mul_one, ofReal_zero, mul_zero,
    zero_add]
  push_cast
  linear_combination (-(p.hbar : ℂ) * φ r.2 * exp (I * (k * r.1)) * k) * I_sq

/-- `π_y` on a plane wave is the momentum of the second variable. -/
theorem kineticY_planeWave (k : ℝ) {φ : ℝ → ℂ} (hφ : Differentiable ℝ φ) :
    kineticY p (linearGauge p 0).toFun (planeWave k φ)
      = planeWave k fun y => -(I * p.hbar) * deriv φ y := by
  funext r
  rw [kineticY, partialY, (hasFDerivAt_planeWave k (hφ r.2)).fderiv]
  simp only [linearGauge_apply, planeWave, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ofRealCLM_apply, smul_eq_mul, ofReal_zero, ofReal_one, mul_one,
    mul_zero, add_zero, zero_mul, sub_zero]
  ring

/-- **The reduction to one variable**: for a plane wave the Hamiltonian is
`-(ħ²/2m) d²/dy² + (ħk + qBy)²/2m`. -/
theorem hamiltonianAt_planeWave (k : ℝ) {φ : ℝ → ℂ} (hφ : Differentiable ℝ φ)
    (hφ' : Differentiable ℝ (deriv φ)) :
    hamiltonianAt p (linearGauge p 0).toFun (planeWave k φ)
      = planeWave k fun y => (-(p.hbar : ℂ) ^ 2 * deriv (deriv φ) y
          + (p.hbar * k + p.charge * p.field * y : ℝ) ^ 2 * φ y) / (2 * p.mass) := by
  have h1 : Differentiable ℝ fun y : ℝ => ((p.hbar * k + p.charge * p.field * y : ℝ) : ℂ) * φ y :=
    (ofRealCLM.differentiable.comp
      ((differentiable_const _).add (differentiable_id.const_mul _))).mul hφ
  have h2 : Differentiable ℝ fun y => -(I * p.hbar) * deriv φ y := hφ'.const_mul _
  funext r
  rw [hamiltonianAt, kineticX_planeWave p k hφ, kineticY_planeWave p k hφ,
    kineticX_planeWave p k h1, kineticY_planeWave p k h2]
  simp only [planeWave, deriv_const_mul_field]
  push_cast
  linear_combination (exp (I * (k * r.1)) * (p.hbar : ℂ) ^ 2 * deriv (deriv φ) r.2
    / (2 * p.mass)) * I_sq

/-- The harmonic oscillator of the cyclotron motion. -/
noncomputable def landauOscillator : Oscillator where
  mass := p.mass
  freq := p.cyclotronFreq
  hbar := p.hbar
  mass_pos := p.mass_pos
  freq_pos := p.cyclotronFreq_pos
  hbar_pos := p.hbar_pos

/-- The centre `y_k = -ℓ²k` of the states of wave number `k`. -/
noncomputable def guidingCentre (k : ℝ) : ℝ := -(p.magneticLength ^ 2 * k)

/-- `ħk + qBy = qB (y - y_k)`. -/
theorem hbar_mul_add_eq (k y : ℝ) :
    p.hbar * k + p.charge * p.field * y
      = p.charge * p.field * (y - guidingCentre p k) := by
  rw [guidingCentre, p.magneticLength_sq]
  have := p.charge_ne_zero
  have := p.field_ne_zero
  field_simp
  ring

/-- The **Landau state** `e^{ikx} φₙ(y - y_k)`. -/
noncomputable def landauState (k : ℝ) (n : ℕ) : ℝ × ℝ → ℂ :=
  planeWave k fun y => eigenfunction (landauOscillator p) n (y - guidingCentre p k)

/-- A shifted Hermite function satisfies the equation of the shifted oscillator. -/
theorem deriv_deriv_eigenfunction_shift (n : ℕ) (c y : ℝ) :
    -(p.hbar : ℂ) ^ 2 / (2 * p.mass)
        * deriv (deriv fun y => eigenfunction (landauOscillator p) n (y - c)) y
      + p.mass * p.cyclotronFreq ^ 2 / 2 * ((y - c : ℝ) : ℂ) ^ 2
        * eigenfunction (landauOscillator p) n (y - c)
      = (p.hbar * p.cyclotronFreq * (n + 1 / 2) : ℝ)
        * eigenfunction (landauOscillator p) n (y - c) := by
  set φ := eigenfunction (landauOscillator p) n with hφ
  have h := congrArg (fun f : 𝓢(ℝ, ℂ) => f (y - c))
    (hamiltonianOp_eigenfunction (landauOscillator p) n)
  have hd : deriv (deriv fun y => φ (y - c)) y = deriv (deriv φ) (y - c) := by
    have h1 : (deriv fun y => φ (y - c)) = fun y => deriv φ (y - c) :=
      funext fun x => deriv_comp_sub_const (f := φ) (x := x) c
    rw [h1]
    exact deriv_comp_sub_const (f := deriv φ) (x := y) c
  have hD : derivOp (derivOp φ) (y - c) = deriv (deriv φ) (y - c) := rfl
  simp only [hamiltonianOp, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    add_apply, smul_apply, positionOp_apply, hD, smul_eq_mul, energy, ← hφ] at h
  rw [hd]
  simp only [landauOscillator] at h
  linear_combination h

/-- **The energies in the Landau gauge**: `H e^{ikx} φₙ(y - y_k) = ħω_c (n + 1/2) e^{ikx}
φₙ(y - y_k)`, independently of `k`. -/
theorem hamiltonianAt_landauState (k : ℝ) (n : ℕ) (r : ℝ × ℝ) :
    hamiltonianAt p (linearGauge p 0).toFun (landauState p k n) r
      = (p.hbar * p.cyclotronFreq * (n + 1 / 2) : ℝ) * landauState p k n r := by
  set φ := eigenfunction (landauOscillator p) n with hφ
  have h1 : Differentiable ℝ fun y => φ (y - guidingCentre p k) :=
    φ.differentiable.comp (differentiable_id.sub_const _)
  have h2 : Differentiable ℝ (deriv fun y => φ (y - guidingCentre p k)) := by
    have : (deriv fun y => φ (y - guidingCentre p k))
        = fun y => derivOp φ (y - guidingCentre p k) :=
      funext fun y => deriv_comp_sub_const (f := φ) (x := y) _
    rw [this]
    exact (derivOp φ).differentiable.comp (differentiable_id.sub_const _)
  rw [landauState, ← hφ, hamiltonianAt_planeWave p k h1 h2]
  have h := deriv_deriv_eigenfunction_shift p n (guidingCentre p k) r.2
  rw [← hφ] at h
  simp only [planeWave]
  rw [hbar_mul_add_eq]
  have hm : (p.mass : ℂ) ≠ 0 := ofReal_ne_zero.2 p.mass_pos.ne'
  have hw : ((p.charge * p.field : ℝ) : ℂ) = p.mass * p.cyclotronFreq := by
    rw [ChargedParticle.cyclotronFreq]
    push_cast
    field_simp
  rw [ofReal_mul (p.charge * p.field), hw]
  rw [mul_left_comm ((p.hbar * p.cyclotronFreq * (n + 1 / 2) : ℝ) : ℂ), ← h]
  field_simp

end PhysicsMath.CondensedMatter.QuantumHall
