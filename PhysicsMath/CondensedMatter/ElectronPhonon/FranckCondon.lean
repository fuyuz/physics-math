module

public import PhysicsMath.Mathematics.PoissonMoments
public import PhysicsMath.Optics.QuantumOptics.CoherentStates

/-!
# Franck–Condon factors of a displaced oscillator

An electron that changes its state exerts another force on a mode of the lattice, and the
equilibrium position of the mode moves by `x₀`. The mode is described by the oscillator of
`QuantumMechanics/HarmonicOscillator/`, with the energies and states of the old equilibrium.

The ground state of the oscillator with the moved equilibrium is the coherent state with
`α = x₀/(√2 ℓ)`, so the probabilities of finding `n` quanta of the old oscillator in it are those of
Poisson with the mean `S = m ω x₀²/(2ħ)`, the factor of Huang and Rhys. In a spectrum of light this
is a series of lines with these weights (Franck–Condon factors), the line without quanta having the
weight `e^{-S}`. The mean energy of the quanta is `S ħω = m ω² x₀²/2`, the classical potential
energy at the old equilibrium.

## Physical input
One harmonic mode, and the sudden approximation (the electronic transition is much faster than the
oscillation). They are inputs that describe the system, approximations. The statements about the
oscillator are exact. No new postulate.

## Main definitions
- `shiftedHamiltonianOp o x₀`: `p²/(2m) + mω²(x - x₀)²/2`
- `displacement o x₀`: `α = x₀/(√2 ℓ)`
- `huangRhys o x₀`: `S = m ω x₀²/(2ħ)`

## Main results
- `shiftedHamiltonianOp_apply`: the values of the shifted Hamiltonian
- `shiftedHamiltonianOp_coherentState`, `isLeast_shiftedHamiltonianOp`,
  `energy_shifted_eq_iff`: the ground state is the coherent state, up to a factor
- `coherentState_displacement_apply`: it is the ground state moved by `x₀`
- `norm_sq_inner_franckCondon`: **the weights of the lines are those of Poisson**
- `norm_sq_inner_franckCondon_zero`: the line without quanta has the weight `e^{-S}`
- `hasSum_franckCondon_energy`: the mean energy is `S ħω`
- `huangRhys_mul_quantum`: `S ħω = mω²x₀²/2`

## Not covered
Several modes (their weights multiply), the matrix elements between two excited states, the
dependence of the dipole moment on the position (Herzberg–Teller).

## References
- K. Huang, A. Rhys, *Theory of light absorption and non-radiative transitions in F-centres*, Proc.
  R. Soc. Lond. A 204, 406 (1950)
-/

@[expose] public section

open MeasureTheory SchwartzMap
open scoped InnerProductSpace ComplexConjugate SchwartzMap NNReal

namespace PhysicsMath.CondensedMatter.ElectronPhonon

open QuantumMechanics.HarmonicOscillator Optics.QuantumOptics

variable (o : Oscillator) (x₀ : ℝ)

/-- The amplitude `α = x₀/(√2 ℓ)` of a displacement by `x₀`. -/
noncomputable def displacement : ℝ := x₀ / (Real.sqrt 2 * o.length)

/-- The **factor of Huang and Rhys** `S = m ω x₀²/(2ħ)`. -/
noncomputable def huangRhys : ℝ := o.mass * o.freq * x₀ ^ 2 / (2 * o.hbar)

/-- `S = α²`. -/
theorem displacement_sq : displacement o x₀ ^ 2 = huangRhys o x₀ := by
  have h1 := o.mass_pos.ne'
  have h2 := o.freq_pos.ne'
  have h3 := o.hbar_pos.ne'
  rw [displacement, huangRhys, div_pow, mul_pow, Real.sq_sqrt zero_le_two, o.length_sq]
  field_simp

/-- `S ħω = m ω² x₀²/2`: the quanta carry the potential energy at the old equilibrium. -/
theorem huangRhys_mul_quantum :
    huangRhys o x₀ * (o.hbar * o.freq) = o.mass * o.freq ^ 2 * x₀ ^ 2 / 2 := by
  have h := o.hbar_pos.ne'
  rw [huangRhys]
  field_simp

/-- The Hamiltonian `p²/(2m) + mω²(x - x₀)²/2` of the oscillator whose equilibrium is at `x₀`. -/
noncomputable def shiftedHamiltonianOp : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) :=
  hamiltonianOp o - ((o.mass : ℂ) * o.freq ^ 2 * x₀) • positionOp
    + ((o.mass : ℂ) * o.freq ^ 2 * x₀ ^ 2 / 2) • LinearMap.id

/-- The shifted Hamiltonian is `-(ħ²/2m) d²/dx² + mω²(x - x₀)²/2`. -/
theorem shiftedHamiltonianOp_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    shiftedHamiltonianOp o x₀ f x
      = -((o.hbar : ℂ) ^ 2 / (2 * o.mass)) * deriv (deriv f) x
        + (o.mass : ℂ) * o.freq ^ 2 * ((x : ℂ) - x₀) ^ 2 / 2 * f x := by
  have h : derivOp (derivOp f) x = deriv (deriv f) x := by
    rw [derivOp_apply]
    exact congrArg (fun g => deriv g x) (funext (derivOp_apply f))
  simp only [shiftedHamiltonianOp, hamiltonianOp, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply, add_apply, sub_apply,
    smul_apply, positionOp_apply, smul_eq_mul, h]
  ring

private theorem loweringOp_add_raisingOp (f : 𝓢(ℝ, ℂ)) :
    loweringOp o f + raisingOp o f = (Real.sqrt 2 / o.length : ℂ) • positionOp f := by
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 zero_lt_two)
  have hl := ofReal_length_ne_zero o
  have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]
  simp only [loweringOp, raisingOp, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply]
  match_scalars
  · field_simp
    rw [hs2]
    ring
  · ring

/-- The shifted Hamiltonian is `ħω (b†b + 1/2)` with `b = a - α`. -/
theorem shiftedHamiltonianOp_eq (f : 𝓢(ℝ, ℂ)) :
    shiftedHamiltonianOp o x₀ f = ((o.hbar : ℂ) * o.freq)
      • (raisingOp o (loweringOp o f - (displacement o x₀ : ℂ) • f)
        - (displacement o x₀ : ℂ) • (loweringOp o f - (displacement o x₀ : ℂ) • f)
        + (1 / 2 : ℂ) • f) := by
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 zero_lt_two)
  have hl := ofReal_length_ne_zero o
  have hm : (o.mass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 o.mass_pos.ne'
  have hw : (o.freq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 o.freq_pos.ne'
  have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]
  have hh : (o.hbar : ℂ) = (o.length : ℂ) ^ 2 * (o.mass * o.freq) := by
    have hl2 : (o.length : ℂ) ^ 2 = o.hbar / (o.mass * o.freq) := by exact_mod_cast o.length_sq
    rw [hl2]
    field_simp
  have hsum : raisingOp o f = (Real.sqrt 2 / o.length : ℂ) • positionOp f - loweringOp o f := by
    rw [← loweringOp_add_raisingOp, add_sub_cancel_left]
  have hα : (displacement o x₀ : ℂ) = x₀ / (Real.sqrt 2 * o.length) := by
    rw [displacement]
    push_cast
    rfl
  simp only [shiftedHamiltonianOp, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, hamiltonianOp_eq, map_sub, map_smul]
  rw [hsum, hα, hh]
  match_scalars <;> field_simp <;> (try simp only [hs2]) <;> ring

/-- **The ground state**: the coherent state `α` is an eigenvector with the energy `ħω/2`. -/
theorem shiftedHamiltonianOp_coherentState :
    shiftedHamiltonianOp o x₀ (coherentState o (displacement o x₀))
      = ((o.hbar * o.freq / 2 : ℝ) : ℂ) • coherentState o (displacement o x₀) := by
  rw [shiftedHamiltonianOp_eq, loweringOp_coherentState, sub_self, map_zero, smul_zero,
    sub_zero, zero_add, smul_smul]
  congr 1
  push_cast
  ring

/-- The energy of a Schwartz function is `ħω (‖b f‖² + ‖f‖²/2)`. -/
theorem re_inner_shiftedHamiltonianOp (f : 𝓢(ℝ, ℂ)) :
    (⟪toL2 f, toL2 (shiftedHamiltonianOp o x₀ f)⟫_ℂ).re
      = o.hbar * o.freq * (‖toL2 (loweringOp o f - (displacement o x₀ : ℂ) • f)‖ ^ 2
        + ‖toL2 f‖ ^ 2 / 2) := by
  set α : ℂ := (displacement o x₀ : ℂ) with hα
  set g := loweringOp o f - α • f with hg
  have h : ⟪toL2 f, toL2 (raisingOp o g - α • g)⟫_ℂ = ⟪toL2 g, toL2 g⟫_ℂ := by
    have h1 : ⟪toL2 f, toL2 (raisingOp o g)⟫_ℂ = ⟪toL2 (loweringOp o f), toL2 g⟫_ℂ :=
      (inner_loweringOp o f g).symm
    have h2 : ⟪toL2 g, toL2 g⟫_ℂ
        = ⟪toL2 (loweringOp o f), toL2 g⟫_ℂ - α * ⟪toL2 f, toL2 g⟫_ℂ := by
      conv_lhs => arg 2; rw [hg, map_sub, map_smul]
      rw [inner_sub_left, inner_smul_left, hα, Complex.conj_ofReal]
    rw [map_sub, map_smul, inner_sub_right, inner_smul_right, h1, h2]
  have h3 : ((o.hbar : ℂ) * o.freq) = ((o.hbar * o.freq : ℝ) : ℂ) := by push_cast; rfl
  rw [shiftedHamiltonianOp_eq, ← hα, ← hg, map_smul, inner_smul_right, map_add, inner_add_right,
    h, map_smul, inner_smul_right, h3, Complex.re_ofReal_mul, Complex.add_re,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  have h4 : (‖toL2 g‖ : ℂ) ^ 2 = ((‖toL2 g‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have h5 : (1 / 2 : ℂ) * (‖toL2 f‖ : ℂ) ^ 2 = ((‖toL2 f‖ ^ 2 / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  simp only [RCLike.ofReal_eq_complex_ofReal]
  rw [h4, h5, Complex.ofReal_re, Complex.ofReal_re]

/-- **The lowest energy** of the shifted oscillator is `ħω/2`. -/
theorem isLeast_shiftedHamiltonianOp :
    IsLeast ((fun f : 𝓢(ℝ, ℂ) => (⟪toL2 f, toL2 (shiftedHamiltonianOp o x₀ f)⟫_ℂ).re) ''
      {f | ‖toL2 f‖ = 1}) (o.hbar * o.freq / 2) := by
  constructor
  · refine ⟨coherentState o (displacement o x₀), norm_toL2_coherentState o _, ?_⟩
    simp only [shiftedHamiltonianOp_coherentState, map_smul, inner_smul_right,
      inner_self_eq_norm_sq_to_K, norm_toL2_coherentState, map_one, one_pow, mul_one,
      Complex.ofReal_re]
  · rintro _ ⟨f, hf, rfl⟩
    simp only [re_inner_shiftedHamiltonianOp, show ‖toL2 f‖ = 1 from hf, one_pow]
    have h := mul_pos o.hbar_pos o.freq_pos
    have h2 := mul_nonneg h.le
      (sq_nonneg ‖toL2 (loweringOp o f - (displacement o x₀ : ℂ) • f)‖)
    linarith

/-- **The ground state is unique** up to a factor: the energy `ħω/2 ‖f‖²` is reached only by the
multiples of the coherent state. -/
theorem energy_shifted_eq_iff (f : 𝓢(ℝ, ℂ)) :
    (⟪toL2 f, toL2 (shiftedHamiltonianOp o x₀ f)⟫_ℂ).re = o.hbar * o.freq / 2 * ‖toL2 f‖ ^ 2
      ↔ ∃ k : ℂ, f = k • coherentState o (displacement o x₀) := by
  have h := (mul_pos o.hbar_pos o.freq_pos).ne'
  have key : (⟪toL2 f, toL2 (shiftedHamiltonianOp o x₀ f)⟫_ℂ).re
      = o.hbar * o.freq / 2 * ‖toL2 f‖ ^ 2
      ↔ loweringOp o f = (displacement o x₀ : ℂ) • f := by
    have e : o.hbar * o.freq / 2 * ‖toL2 f‖ ^ 2 = o.hbar * o.freq * (0 + ‖toL2 f‖ ^ 2 / 2) := by
      ring
    rw [re_inner_shiftedHamiltonianOp, e, mul_right_inj' h, add_left_inj, sq_eq_zero_iff,
      norm_eq_zero, ← map_zero toL2, toL2_injective.eq_iff, sub_eq_zero]
  rw [key]
  constructor
  · exact exists_eq_smul_coherentState o
  · rintro ⟨k, rfl⟩
    rw [map_smul, loweringOp_coherentState, smul_comm]

/-- The coherent state is the ground state moved by `x₀`. -/
theorem coherentState_displacement_apply (x : ℝ) :
    coherentState o (displacement o x₀) x = groundState o (x - x₀) := by
  have hl := ofReal_length_ne_zero o
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 zero_lt_two)
  have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]
  rw [coherentState_apply, groundState_apply, gaussianNorm, mul_assoc, ← Complex.exp_add,
    Complex.ofReal_re, displacement]
  congr 2
  push_cast
  field_simp
  rw [hs2]
  ring

private theorem norm_sq_displacement : ‖(displacement o x₀ : ℂ)‖ ^ 2 = huangRhys o x₀ := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, displacement_sq]

/-- **Franck–Condon factors**: the probability to find `n` quanta of the old oscillator in the
ground state of the shifted one is `e^{-S} Sⁿ/n!`. -/
theorem norm_sq_inner_franckCondon (n : ℕ) :
    ‖⟪eigenbasis o n, toL2 (coherentState o (displacement o x₀))⟫_ℂ‖ ^ 2
      = Real.exp (-huangRhys o x₀) * huangRhys o x₀ ^ n / n.factorial := by
  rw [norm_sq_inner_eigenbasis_coherentState, norm_sq_displacement]

/-- The line without quanta has the weight `e^{-S}`. -/
theorem norm_sq_inner_franckCondon_zero :
    ‖⟪eigenbasis o 0, toL2 (coherentState o (displacement o x₀))⟫_ℂ‖ ^ 2
      = Real.exp (-huangRhys o x₀) := by
  rw [norm_sq_inner_franckCondon, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]

/-- **The mean energy of the quanta** is `S ħω`. -/
theorem hasSum_franckCondon_energy :
    HasSum (fun n : ℕ => ‖⟪eigenbasis o n, toL2 (coherentState o (displacement o x₀))⟫_ℂ‖ ^ 2
      * (n * (o.hbar * o.freq))) (huangRhys o x₀ * (o.hbar * o.freq)) := by
  have h := (PhysicsMath.Mathematics.hasSum_mul_pow_div_factorial (huangRhys o x₀)).mul_left
    (Real.exp (-huangRhys o x₀) * (o.hbar * o.freq))
  have e : Real.exp (-huangRhys o x₀) * (o.hbar * o.freq)
      * (huangRhys o x₀ * Real.exp (huangRhys o x₀)) = huangRhys o x₀ * (o.hbar * o.freq) := by
    have h1 : Real.exp (-huangRhys o x₀) * Real.exp (huangRhys o x₀) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination huangRhys o x₀ * (o.hbar * o.freq) * h1
  rw [e] at h
  refine h.congr_fun fun n => ?_
  rw [norm_sq_inner_franckCondon]
  ring

end PhysicsMath.CondensedMatter.ElectronPhonon
