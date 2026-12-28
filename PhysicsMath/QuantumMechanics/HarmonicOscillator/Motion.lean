module

public import PhysicsMath.QuantumMechanics.HarmonicOscillator.Moments
public import PhysicsMath.QuantumMechanics.HarmonicOscillator.Spectrum

/-!
# The mean position and momentum follow the classical motion

For a finite superposition `f` of stationary states, the evolved state `U(t) f` is again a Schwartz
function, `⟨a⟩` turns with the phase `e^{-iωt}`, and hence
`⟨x⟩(t) = ⟨x⟩ cos ωt + ⟨p⟩ sin ωt / (mω)`, `⟨p⟩(t) = ⟨p⟩ cos ωt - mω ⟨x⟩ sin ωt`.

## Physical input
The oscillator of `HarmonicOscillator/Basic.lean` and the Schrödinger equation.

## Main results
- `exists_evolution`: the evolution of finite superpositions
- `ladder_mean_eq`, `position_mean_eq`, `momentum_mean_eq`

## Not covered
The same for general states of the domain. Coherent states are treated in
`Optics/QuantumOptics/CoherentMotion.lean`.

## References
- J. J. Sakurai, *Modern Quantum Mechanics*, §2.3
-/

@[expose] public section

open MeasureTheory SchwartzMap
open scoped InnerProductSpace ComplexConjugate SchwartzMap

namespace PhysicsMath.QuantumMechanics.HarmonicOscillator

open Unbounded

variable (o : Oscillator)

/-- The phases of neighbouring levels differ by `e^{-iωt}`. -/
theorem phase_energy_succ (t : ℝ) (n : ℕ) :
    phase (energy o) o.hbar t (n + 1)
      = Complex.exp (-(Complex.I * o.freq * t)) * phase (energy o) o.hbar t n := by
  have hh : (o.hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr o.hbar_pos.ne'
  rw [phase, phase, ← Complex.exp_add]
  congr 1
  simp only [energy]
  push_cast
  field_simp
  ring

private theorem propagator_eigenfunction (t : ℝ) (n : ℕ) :
    propagator (eigenbasis o) (energy o) o.hbar t (toL2 (eigenfunction o n))
      = phase (energy o) o.hbar t n • toL2 (eigenfunction o n) := by
  rw [← eigenbasis_apply, propagator_basis]

/-- **Evolution of a finite superposition** `f` of stationary states: `U(t) f` is a Schwartz
function `g`, and `a g = e^{-iωt} U(t) (a f)`. -/
theorem exists_evolution (t : ℝ) {f : 𝓢(ℝ, ℂ)}
    (hf : f ∈ Submodule.span ℂ (Set.range (eigenfunction o))) :
    ∃ g : 𝓢(ℝ, ℂ), toL2 g = propagator (eigenbasis o) (energy o) o.hbar t (toL2 f)
      ∧ toL2 (loweringOp o g) = Complex.exp (-(Complex.I * o.freq * t))
          • propagator (eigenbasis o) (energy o) o.hbar t (toL2 (loweringOp o f)) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨n, rfl⟩ := hf
    refine ⟨phase (energy o) o.hbar t n • eigenfunction o n, ?_, ?_⟩
    · rw [map_smul, propagator_eigenfunction]
    · cases n with
      | zero => simp [loweringOp_eigenfunction_zero]
      | succ n =>
        simp only [map_smul, loweringOp_eigenfunction_succ, propagator_eigenfunction,
          phase_energy_succ, smul_smul]
        congr 1
        ring
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨g, hg, hg'⟩ := hx
    obtain ⟨k, hk, hk'⟩ := hy
    refine ⟨g + k, ?_, ?_⟩
    · simp only [map_add, hg, hk]
    · simp only [map_add, hg', hk', smul_add]
  | smul c x _ hx =>
    obtain ⟨g, hg, hg'⟩ := hx
    refine ⟨c • g, ?_, ?_⟩
    · simp only [map_smul, hg]
    · simp only [map_smul, hg', smul_comm c]

/-- `⟨x⟩ = √2 ℓ Re ⟨a⟩`. -/
theorem re_inner_positionOp (f : 𝓢(ℝ, ℂ)) :
    (⟪toL2 f, toL2 (positionOp f)⟫_ℂ).re
      = Real.sqrt 2 * o.length * (⟪toL2 f, toL2 (loweringOp o f)⟫_ℂ).re := by
  have h : ⟪toL2 f, toL2 (raisingOp o f)⟫_ℂ = conj ⟪toL2 f, toL2 (loweringOp o f)⟫_ℂ := by
    rw [← inner_loweringOp, inner_conj_symm]
  have hc : ((o.length : ℂ) / Real.sqrt 2) = ((o.length / Real.sqrt 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [positionOp_eq_ladder o, map_smul, map_add, inner_smul_right, inner_add_right, h, hc,
    Complex.re_ofReal_mul, Complex.add_re, Complex.conj_re]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  field_simp
  rw [Real.sq_sqrt zero_le_two]
  ring

/-- `⟨p⟩ = √2 (ħ/ℓ) Im ⟨a⟩`. -/
theorem re_inner_momentumOp (f : 𝓢(ℝ, ℂ)) :
    (⟪toL2 f, toL2 (momentumOp o f)⟫_ℂ).re
      = Real.sqrt 2 * (o.hbar / o.length) * (⟪toL2 f, toL2 (loweringOp o f)⟫_ℂ).im := by
  have h : ⟪toL2 f, toL2 (raisingOp o f)⟫_ℂ = conj ⟪toL2 f, toL2 (loweringOp o f)⟫_ℂ := by
    rw [← inner_loweringOp, inner_conj_symm]
  have hc : Complex.I * o.hbar / (Real.sqrt 2 * o.length)
      = ((o.hbar / (Real.sqrt 2 * o.length) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [momentumOp_eq_ladder, map_smul, map_sub, inner_smul_right, inner_sub_right, h, hc,
    mul_assoc, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.sub_im, Complex.conj_im]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have := o.length_pos.ne'
  field_simp
  rw [sq, h2]
  ring

/-- **`⟨a⟩` turns with the phase `e^{-iωt}`**, where `g` is the state at time `t`. -/
theorem ladder_mean_eq (t : ℝ) {f g : 𝓢(ℝ, ℂ)}
    (hf : f ∈ Submodule.span ℂ (Set.range (eigenfunction o)))
    (hg : toL2 g = propagator (eigenbasis o) (energy o) o.hbar t (toL2 f)) :
    ⟪toL2 g, toL2 (loweringOp o g)⟫_ℂ
      = Complex.exp (-(Complex.I * o.freq * t)) * ⟪toL2 f, toL2 (loweringOp o f)⟫_ℂ := by
  obtain ⟨g', hg', ha⟩ := exists_evolution o t hf
  obtain rfl : g = g' := toL2_injective (hg.trans hg'.symm)
  rw [ha, inner_smul_right, hg, LinearIsometryEquiv.inner_map_map]

private theorem exp_neg_I_mul (t : ℝ) :
    (Complex.exp (-(Complex.I * o.freq * t))).re = Real.cos (o.freq * t)
      ∧ (Complex.exp (-(Complex.I * o.freq * t))).im = -Real.sin (o.freq * t) := by
  have h : -(Complex.I * o.freq * t) = ((-(o.freq * t) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  exact ⟨rfl, rfl⟩

/-- **The mean position follows the classical motion**:
`⟨x⟩(t) = ⟨x⟩ cos ωt + ⟨p⟩ sin ωt / (mω)`. -/
theorem position_mean_eq (t : ℝ) {f g : 𝓢(ℝ, ℂ)}
    (hf : f ∈ Submodule.span ℂ (Set.range (eigenfunction o)))
    (hg : toL2 g = propagator (eigenbasis o) (energy o) o.hbar t (toL2 f)) :
    (⟪toL2 g, toL2 (positionOp g)⟫_ℂ).re
      = (⟪toL2 f, toL2 (positionOp f)⟫_ℂ).re * Real.cos (o.freq * t)
        + (⟪toL2 f, toL2 (momentumOp o f)⟫_ℂ).re / (o.mass * o.freq)
          * Real.sin (o.freq * t) := by
  have hm := o.mass_pos.ne'
  have hw := o.freq_pos.ne'
  have hl := o.length_pos.ne'
  have hh : o.hbar = o.length ^ 2 * (o.mass * o.freq) := by
    rw [o.length_sq]
    field_simp
  rw [re_inner_positionOp o, re_inner_positionOp o, re_inner_momentumOp,
    ladder_mean_eq o t hf hg, Complex.mul_re, (exp_neg_I_mul o t).1, (exp_neg_I_mul o t).2, hh]
  field_simp
  ring

/-- **The mean momentum follows the classical motion**:
`⟨p⟩(t) = ⟨p⟩ cos ωt - mω ⟨x⟩ sin ωt`. -/
theorem momentum_mean_eq (t : ℝ) {f g : 𝓢(ℝ, ℂ)}
    (hf : f ∈ Submodule.span ℂ (Set.range (eigenfunction o)))
    (hg : toL2 g = propagator (eigenbasis o) (energy o) o.hbar t (toL2 f)) :
    (⟪toL2 g, toL2 (momentumOp o g)⟫_ℂ).re
      = (⟪toL2 f, toL2 (momentumOp o f)⟫_ℂ).re * Real.cos (o.freq * t)
        - o.mass * o.freq * (⟪toL2 f, toL2 (positionOp f)⟫_ℂ).re * Real.sin (o.freq * t) := by
  have hm := o.mass_pos.ne'
  have hw := o.freq_pos.ne'
  have hl := o.length_pos.ne'
  have hh : o.hbar = o.length ^ 2 * (o.mass * o.freq) := by
    rw [o.length_sq]
    field_simp
  rw [re_inner_momentumOp, re_inner_momentumOp, re_inner_positionOp o,
    ladder_mean_eq o t hf hg, Complex.mul_im, (exp_neg_I_mul o t).1, (exp_neg_I_mul o t).2, hh]
  field_simp
  ring

end PhysicsMath.QuantumMechanics.HarmonicOscillator
