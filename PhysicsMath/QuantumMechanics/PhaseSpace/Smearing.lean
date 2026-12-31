module

public import PhysicsMath.QuantumMechanics.PhaseSpace.Examples
public import PhysicsMath.QuantumMechanics.PhaseSpace.Moyal

/-!
# Smearing Wigner's function with the ground state

Wigner's function can be negative, but its average with the Gaussian function of the ground state
of an oscillator, moved to `(a, b)`, is `|⟨φ_{a,b}, ψ⟩|²/(2πħ) ≥ 0`, where `φ_{a,b}` is the
ground state displaced to `(a, b)` (a coherent state). The integral of this density over the phase
space is `‖ψ‖²`: the coherent states are complete.

## Physical input
The oscillator of `HarmonicOscillator`, whose length sets the widths.

## Main results
- `integral_wigner_mul_smear`: **the smeared function** is `|⟨φ_{a,b}, ψ⟩|²/(2πħ)`
- `smear_nonneg`
- `integral_integral_overlap`: **completeness of the coherent states**

## Not covered
The `L²` closure of the statements, and smearing with other widths than those of a state.

## References
- E. Wigner, *On the Quantum Correction For Thermodynamic Equilibrium*, Phys. Rev. 40, 749 (1932),
  doi 10.1103/PhysRev.40.749
- J. E. Moyal, *Quantum mechanics as a statistical theory*, Math. Proc. Camb. Philos. Soc. 45, 99
  (1949), doi 10.1017/S0305004100000487
-/

@[expose] public section

open MeasureTheory SchwartzMap FourierTransform
open scoped ComplexConjugate SchwartzMap Real InnerProductSpace

namespace PhysicsMath.QuantumMechanics.PhaseSpace

open Mathematics HarmonicOscillator

variable (o : Oscillator) (ψ : 𝓢(ℝ, ℂ))

/-- **The smeared Wigner function**: the average of `W_ψ` with the function of the ground state at
`(a, b)` is `|⟨φ_{a,b}, ψ⟩|²/(2πħ)`. -/
theorem integral_wigner_mul_smear (a b : ℝ) :
    ∫ x, ∫ p, wigner o.hbar ψ x p * wigner o.hbar (groundState o) (x - a) (p - b)
      = ‖⟪toL2 (displace o.hbar a b (groundState o)), toL2 ψ⟫_ℂ‖ ^ 2 / (2 * π * o.hbar) := by
  simp only [← wigner_displace]
  rw [moyal ψ _ o.hbar_pos, norm_inner_symm]

/-- The smeared function is not negative. -/
theorem smear_nonneg (a b : ℝ) :
    0 ≤ ∫ x, ∫ p, wigner o.hbar ψ x p * wigner o.hbar (groundState o) (x - a) (p - b) := by
  have := o.hbar_pos
  rw [integral_wigner_mul_smear]
  positivity

/-- The product `conj φ₀(x − a) ψ(x)`. -/
private noncomputable def window (a : ℝ) : 𝓢(ℝ, ℂ) :=
  smulLeftCLM ℂ (compSubConstCLM ℂ a (conjSchwartz (groundState o))) ψ

private theorem window_apply (a x : ℝ) :
    window o ψ a x = conj (groundState o (x - a)) * ψ x := by
  rw [window, smulLeftCLM_apply_apply (SchwartzMap.hasTemperateGrowth _), compSubConstCLM_apply,
    conjSchwartz_apply, smul_eq_mul]

/-- The overlap with a displaced ground state is, up to a phase, the momentum wave function of
`conj φ₀(x − a) ψ(x)`. -/
private theorem norm_inner_displace (a b : ℝ) :
    ‖⟪toL2 (displace o.hbar a b (groundState o)), toL2 ψ⟫_ℂ‖
      = ‖momentumWave o.hbar (window o ψ a) b‖ := by
  have h : ⟪toL2 (displace o.hbar a b (groundState o)), toL2 ψ⟫_ℂ
      = Complex.exp ((b * a / 2 / o.hbar : ℝ) * Complex.I)
        * momentumWave o.hbar (window o ψ a) b := by
    rw [inner_toL2, momentumWave, ← integral_const_mul]
    congr 1
    funext x
    rw [displace_apply, window_apply, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    have e : Complex.exp (((b * (x - a / 2) / o.hbar : ℝ) : ℂ) * -Complex.I)
        = Complex.exp ((b * a / 2 / o.hbar : ℝ) * Complex.I)
          * Complex.exp ((-(b * x / o.hbar) : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [e]
    ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Plancherel's theorem for the momentum wave function. -/
theorem integral_norm_sq_momentumWave {ħ : ℝ} (hħ : 0 < ħ) (f : 𝓢(ℝ, ℂ)) :
    ∫ p, ‖momentumWave ħ f p‖ ^ 2 = 2 * π * ħ * ∫ x, ‖f x‖ ^ 2 := by
  have ha : 0 < 2 * π * ħ := by positivity
  simp only [momentumWave_eq_fourier]
  rw [Measure.integral_comp_div (fun k => ‖(𝓕 f : 𝓢(ℝ, ℂ)) k‖ ^ 2), abs_of_pos ha, smul_eq_mul,
    SchwartzMap.integral_norm_sq_fourier]

private theorem integrable_window_product :
    Integrable (Function.uncurry fun a x : ℝ => ‖groundState o (x - a)‖ ^ 2 * ‖ψ x‖ ^ 2)
      (volume.prod volume) := by
  have h := (integrable_norm_sq ψ).convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
    (integrable_norm_sq (groundState o))
  refine h.congr (ae_of_all _ fun q => ?_)
  -- the ground state is even
  have e : ‖groundState o (q.1 - q.2)‖ = ‖groundState o (q.2 - q.1)‖ := by
    have h2 : (q.1 - q.2) ^ 2 = (q.2 - q.1) ^ 2 := by ring
    rw [groundState_apply, groundState_apply, h2]
  simp only [ContinuousLinearMap.mul_apply', Function.uncurry, e, mul_comm]

/-- **Completeness of the coherent states**: the integral of `|⟨φ_{a,b}, ψ⟩|²/(2πħ)` over the
phase space is `‖ψ‖²`. -/
theorem integral_integral_overlap :
    ∫ a, ∫ b, ‖⟪toL2 (displace o.hbar a b (groundState o)), toL2 ψ⟫_ℂ‖ ^ 2 / (2 * π * o.hbar)
      = ‖toL2 ψ‖ ^ 2 := by
  have hħ := o.hbar_pos
  have ha : (2 * π * o.hbar) ≠ 0 := by positivity
  have h1 : ∀ a, ∫ b, ‖⟪toL2 (displace o.hbar a b (groundState o)), toL2 ψ⟫_ℂ‖ ^ 2
        / (2 * π * o.hbar)
      = ∫ x, ‖groundState o (x - a)‖ ^ 2 * ‖ψ x‖ ^ 2 := by
    intro a
    simp only [norm_inner_displace]
    rw [integral_div, integral_norm_sq_momentumWave hħ, mul_div_cancel_left₀ _ ha]
    congr 1
    funext x
    rw [window_apply, norm_mul, RCLike.norm_conj, mul_pow]
  have h2 : ∀ x, ∫ a, ‖groundState o (x - a)‖ ^ 2 * ‖ψ x‖ ^ 2 = ‖ψ x‖ ^ 2 := by
    intro x
    rw [integral_mul_const, integral_sub_left_eq_self (fun y => ‖groundState o y‖ ^ 2) volume x,
      ← norm_sq_toL2, norm_toL2_groundState, one_pow, one_mul]
  simp only [h1]
  rw [integral_integral_swap (integrable_window_product o ψ), norm_sq_toL2]
  simp only [h2]

end PhysicsMath.QuantumMechanics.PhaseSpace
