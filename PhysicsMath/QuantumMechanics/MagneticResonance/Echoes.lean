module

public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PhysicsMath.Mathematics.LorentzianFourier
public import PhysicsMath.Mathematics.PauliMatrices
public import PhysicsMath.QuantumMechanics.MagneticResonance.Pulses

/-!
# Free induction and Hahn's echo

The detunings `Δ` of the spins of a sample are distributed by a probability measure `μ` (a static
inhomogeneity of the field). The transverse magnetization is the complex number `u + iv`; a single
spin turns it by `e^{iΔt}` and damps it by `e^{-t/T₂}`. So the free induction signal is
`e^{-t/T₂}` times the characteristic function of `μ`: it decays although no single spin does.

A turn by `π` at the time `τ` replaces `u + iv` by its conjugate: at `2τ` all spins are in phase
again, whatever `μ` is. For a second pulse of any angle `θ` the part `sin² (θ/2)` is refocused.

## Physical assumptions
Lindblad's equation, through `Bloch.lean`.

## Inputs
The distribution `μ` of the detunings; short pulses as in `Pulses.lean`.

## Main definitions
- `Magnetization.transverse`: `u + iv`

## Main results
- `integral_transverse_freeEvolution`: **the free induction signal is the characteristic function**
- `tendsto_charFun_of_absolutelyContinuous`: it tends to `0` if `μ` has a density
- `charFun_lorentzian`, `charFun_normal`: `e^{-Γ|t|}` and `e^{-σ²t²/2}`
- `hahn_propagator`: the unitary of "free, turn, free" does not depend on the frequency
- `transverse_hahnEcho`, `integral_transverse_hahnEcho`: **the echo** with the signal `e^{-2τ/T₂}`
- `integral_transverse_echo`: the exact signal for a second pulse of the angle `θ`

## References
- E. L. Hahn, *Spin Echoes*, Phys. Rev. **80**, 580 (1950)
- F. Bloch, *Nuclear Induction*, Phys. Rev. **70**, 460 (1946)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Matrix Real
open scoped Topology ComplexConjugate NNReal FourierTransform

namespace PhysicsMath.QuantumMechanics.MagneticResonance

open Mathematics

variable {Δ T₁ T₂ w₀ θ t τ : ℝ}

/-- The transverse magnetization `u + iv`. -/
def Magnetization.transverse (m : Magnetization) : ℂ := m.u + m.v * Complex.I

/-- A free spin turns the transverse magnetization by `e^{iΔt}` and damps it by `e^{-t/T₂}`. -/
theorem transverse_freeEvolution (m : Magnetization) :
    (freeEvolution Δ T₁ T₂ w₀ t m).transverse
      = Real.exp (-t / T₂) * Complex.exp (t * Δ * Complex.I) * m.transverse := by
  have h : ((t : ℂ) * Δ) = ((Δ * t : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Magnetization.transverse, freeEvolution]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring

/-- A pulse of the angle `θ` in terms of the transverse magnetization. -/
theorem transverse_rfPulse (θ : ℝ) (m : Magnetization) :
    (rfPulse θ m).transverse = (Real.cos (θ / 2) ^ 2 : ℝ) * m.transverse
      + (Real.sin (θ / 2) ^ 2 : ℝ) * conj m.transverse
      - Complex.I * (Real.sin θ * m.w) := by
  have hc : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    rw [← cos_two_mul', mul_div_cancel₀ θ two_ne_zero]
  have h1 := Real.cos_sq_add_sin_sq (θ / 2)
  simp only [Magnetization.transverse, rfPulse]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
  · linear_combination (-m.u) * h1
  · rw [hc]
    ring

/-- A turn by `π` conjugates the transverse magnetization. -/
theorem transverse_rfPulse_pi (m : Magnetization) :
    (rfPulse π m).transverse = conj m.transverse := by
  simp [transverse_rfPulse, cos_pi_div_two, sin_pi_div_two, sin_pi]

/-! ### The free induction signal -/

variable {μ : Measure ℝ}

private theorem charFun_eq_integral (μ : Measure ℝ) (t : ℝ) :
    charFun μ t = ∫ Δ : ℝ, Complex.exp (t * Δ * Complex.I) ∂μ :=
  charFun_apply_real t

/-- **The free induction signal** of spins with detunings distributed by `μ` is `e^{-t/T₂}` times
the characteristic function of `μ`. -/
theorem integral_transverse_freeEvolution (m : Magnetization) :
    ∫ Δ, (freeEvolution Δ T₁ T₂ w₀ t m).transverse ∂μ
      = Real.exp (-t / T₂) * charFun μ t * m.transverse := by
  simp only [transverse_freeEvolution]
  rw [integral_mul_const, integral_const_mul, ← charFun_eq_integral]

/-- **The free induction signal tends to zero** if the distribution of the detunings has a density
(Riemann and Lebesgue). -/
theorem tendsto_charFun_of_absolutelyContinuous [IsFiniteMeasure μ] (hμ : μ ≪ volume) :
    Tendsto (charFun μ) (cocompact ℝ) (𝓝 0) := by
  set f : ℝ → ℂ := fun x => ((μ.rnDeriv volume x).toReal : ℂ) with hf
  have h : ∀ t, charFun μ t = ∫ v : ℝ, 𝐞 (-(v * (-(2 * π)⁻¹ * t))) • f v := fun t => by
    rw [charFun_eq_integral]
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ volume hμ]
    rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
      (Measure.rnDeriv_lt_top _ _)]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    have e : 2 * π * (-(v * (-(2 * π)⁻¹ * t))) = t * v := by
      field_simp
    simp only [hf, Circle.smul_def, Real.fourierChar_apply, e, smul_eq_mul, Complex.real_smul]
    push_cast
    ring
  rw [funext h]
  refine (Real.tendsto_integral_exp_smul_cocompact f).comp ?_
  exact (Homeomorph.mulLeft₀ (-(2 * π)⁻¹) (by simp [pi_ne_zero])).isClosedEmbedding
    |>.tendsto_cocompact

/-- For the Lorentz distribution of the half width `Γ` the signal is `e^{-Γ|t|}`. -/
theorem charFun_lorentzian {Γ : ℝ} (hΓ : 0 < Γ) (t : ℝ) :
    charFun (volume.withDensity fun v => ENNReal.ofReal (lorentzian Γ v)) t
      = Real.exp (-Γ * |t|) := by
  have h := integral_exp_mul_lorentzian hΓ (-t)
  rw [abs_neg] at h
  rw [charFun_eq_integral, integral_withDensity_eq_integral_toReal_smul
    (continuous_lorentzian hΓ.ne').measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← h]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [ENNReal.toReal_ofReal (lorentzian_nonneg hΓ.le v), Complex.real_smul]
  have e : -(Complex.I * ((-t : ℝ) : ℂ) * v) = t * v * Complex.I := by
    push_cast
    ring
  rw [e, mul_comm]

/-- For the normal distribution with the variance `σ²` the signal is `e^{-σ²t²/2}`. -/
theorem charFun_normal (v : ℝ≥0) (t : ℝ) :
    charFun (gaussianReal 0 v) t = Real.exp (-(v * t ^ 2 / 2)) := by
  rw [charFun_gaussianReal, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-! ### Echoes -/

/-- "Free for the time `τ`, a pulse of the angle `θ`, free for the time `τ`". -/
noncomputable def echoSequence (θ Δ T₁ T₂ w₀ τ : ℝ) (m : Magnetization) : Magnetization :=
  freeEvolution Δ T₁ T₂ w₀ τ (rfPulse θ (freeEvolution Δ T₁ T₂ w₀ τ m))

/-- **Hahn's echo**: after a turn by `π` at the time `τ` every spin has at `2τ` the same phase,
whatever its detuning. -/
theorem transverse_hahnEcho (m : Magnetization) :
    (echoSequence π Δ T₁ T₂ w₀ τ m).transverse
      = Real.exp (-(2 * τ) / T₂) * conj m.transverse := by
  have h : Complex.exp (τ * Δ * Complex.I) * Complex.exp (-(τ * Δ * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have he : Real.exp (-(2 * τ) / T₂) = Real.exp (-τ / T₂) * Real.exp (-τ / T₂) := by
    rw [← Real.exp_add]
    ring_nf
  rw [echoSequence, transverse_freeEvolution, transverse_rfPulse_pi, transverse_freeEvolution,
    map_mul, map_mul, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [he]
  generalize Real.exp (-τ / T₂) = r
  rw [Complex.ofReal_mul]
  linear_combination (r : ℂ) * r * conj m.transverse * h

/-- The signal of the echo is `e^{-2τ/T₂}` for every distribution of the detunings. -/
theorem integral_transverse_hahnEcho [IsProbabilityMeasure μ] (m : Magnetization) :
    ∫ Δ, (echoSequence π Δ T₁ T₂ w₀ τ m).transverse ∂μ
      = Real.exp (-(2 * τ) / T₂) * conj m.transverse := by
  simp [transverse_hahnEcho]

private theorem transverse_echoSequence (m : Magnetization) :
    (echoSequence θ Δ T₁ T₂ w₀ τ m).transverse
      = (Real.exp (-τ / T₂) ^ 2 * Real.cos (θ / 2) ^ 2 * m.transverse)
          * Complex.exp ((2 * τ : ℝ) * Δ * Complex.I)
        + Real.exp (-τ / T₂) ^ 2 * Real.sin (θ / 2) ^ 2 * conj m.transverse
        - (Complex.I * Real.sin θ * Real.exp (-τ / T₂) * (w₀ + (m.w - w₀) * Real.exp (-τ / T₁)))
          * Complex.exp (τ * Δ * Complex.I) := by
  have h : Complex.exp (τ * Δ * Complex.I) * Complex.exp (-(τ * Δ * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h2 : Complex.exp ((2 * τ : ℝ) * Δ * Complex.I)
      = Complex.exp (τ * Δ * Complex.I) * Complex.exp (τ * Δ * Complex.I) := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  have hw : (freeEvolution Δ T₁ T₂ w₀ τ m).w = w₀ + (m.w - w₀) * Real.exp (-τ / T₁) := rfl
  rw [echoSequence, transverse_freeEvolution, transverse_rfPulse, transverse_freeEvolution, hw,
    map_mul, map_mul, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [h2]
  generalize Real.exp (-τ / T₂) = r
  generalize Real.exp (-τ / T₁) = r₁
  generalize Real.sin (θ / 2) = s
  generalize Real.cos (θ / 2) = c
  generalize Real.sin θ = s'
  push_cast
  linear_combination (r : ℂ) ^ 2 * (s : ℂ) ^ 2 * conj m.transverse * h

/-- **The echo for a second pulse of the angle `θ`**: the part `sin² (θ/2)` is refocused, the
other two parts are values of the characteristic function at `2τ` and `τ`. -/
theorem integral_transverse_echo [IsProbabilityMeasure μ] (m : Magnetization) :
    ∫ Δ, (echoSequence θ Δ T₁ T₂ w₀ τ m).transverse ∂μ
      = Real.exp (-τ / T₂) ^ 2 * Real.cos (θ / 2) ^ 2 * m.transverse * charFun μ (2 * τ)
        + Real.exp (-τ / T₂) ^ 2 * Real.sin (θ / 2) ^ 2 * conj m.transverse
        - Complex.I * Real.sin θ * Real.exp (-τ / T₂) * (w₀ + (m.w - w₀) * Real.exp (-τ / T₁))
          * charFun μ τ := by
  have hi : ∀ s : ℝ, Integrable (fun Δ : ℝ => Complex.exp (s * Δ * Complex.I)) μ := fun s => by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun Δ => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  simp only [transverse_echoSequence]
  rw [integral_sub, integral_add ((hi _).const_mul _) (integrable_const _), integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, one_smul, integral_const_mul,
    ← charFun_eq_integral,
    ← charFun_eq_integral]
  · exact ((hi _).const_mul _).add (integrable_const _)
  · exact (hi _).const_mul _

/-! ### The unitary of the echo -/

/-- The propagator `e^{-i Δ τ σ_z/2}` of a free spin. -/
noncomputable def freePropagator (Δ τ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp ((-(Complex.I * (Δ * τ / 2 : ℝ))) • pauliSigma 2)

/-- **The unitary of "free, turn by `π`, free"** is the turn alone: it does not depend on the
detuning. (The turn by `π` about the first axis is `-i σ_x`.) -/
theorem hahn_propagator (Δ τ : ℝ) :
    freePropagator Δ τ * (-Complex.I • pauliSigma 0) * freePropagator Δ τ
      = -Complex.I • pauliSigma 0 := by
  set a : ℂ := -(Complex.I * (Δ * τ / 2 : ℝ)) with ha
  have h : freePropagator Δ τ = diagonal ![Complex.exp a, Complex.exp (-a)] := by
    have e : a • pauliSigma 2 = diagonal ![a, -a] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pauliSigma]
    rw [freePropagator, ← ha, e, Matrix.exp_diagonal]
    congr 1
    funext i
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
    fin_cases i <;> rfl
  have h1 : Complex.exp a * Complex.exp (-a) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliSigma, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination Complex.I * h1
  · linear_combination Complex.I * h1

end PhysicsMath.QuantumMechanics.MagneticResonance
