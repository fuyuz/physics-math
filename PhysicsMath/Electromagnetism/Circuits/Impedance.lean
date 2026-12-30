module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Electromagnetism.Circuits.Loop

/-!
# Alternating currents

For the source `U(t) = Re (U₀ e^(-iωt))` the loop has the motion with the current
`I = Re (I₀ e^(-iωt))`, where `Z I₀ = U₀` with the impedance `Z = R - iωL + i/(ωC)`. For `R > 0`
every motion approaches it. The mean power is `|I₀|² R/2`, and the amplitude of the current is
largest at the resonance `ω² = 1/(LC)`.

## Physical assumptions
- The loop of `Loop.lean` (concentrated elements, an input) and a given harmonic source.

## Main definitions
- `impedance L R C ω`, `phasor A ω t = Re (A e^(-iωt))`

## Main results
- `isLoopMotion_phasor`, `tendsto_sub_phasor`
- `mean_power`
- `norm_le_norm_impedance`, `norm_impedance_eq_iff`: the resonance

## References
- J. D. Jackson, *Classical Electrodynamics*, §6.9
-/

@[expose] public section

open Filter MeasureTheory
open scoped Real Topology ComplexConjugate

namespace PhysicsMath.Electromagnetism.Circuits

variable {L R C ω : ℝ} {q I : ℝ → ℝ} {U₀ I₀ : ℂ}

/-- The impedance `R - iωL + i/(ωC)` for the time dependence `e^(-iωt)`. -/
noncomputable def impedance (L R C ω : ℝ) : ℂ :=
  R - Complex.I * ω * L + Complex.I / (ω * C)

/-- The real oscillation `Re (A e^(-iωt))` with the complex amplitude `A`. -/
noncomputable def phasor (A : ℂ) (ω t : ℝ) : ℝ :=
  (A * Complex.exp (-(Complex.I * ω * t))).re

theorem hasDerivAt_phasor (A : ℂ) (ω t : ℝ) :
    HasDerivAt (phasor A ω) (phasor (-(Complex.I * ω) * A) ω t) t := by
  have h : HasDerivAt (fun t : ℝ => A * Complex.exp (-(Complex.I * ω * t)))
      (A * (Complex.exp (-(Complex.I * ω * t)) * -(Complex.I * ω))) t := by
    have h1 : HasDerivAt (fun t : ℝ => -(Complex.I * ω * t)) (-(Complex.I * ω)) t := by
      have := (hasDerivAt_id' t).ofReal_comp.const_mul (-(Complex.I * ω))
      simpa only [Complex.ofReal_one, mul_one, neg_mul] using this
    exact h1.cexp.const_mul A
  have h2 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h)
  refine h2.congr_deriv ?_
  simp only [Complex.reCLM_apply, phasor]
  congr 1
  ring

/-- **The forced oscillation**: if `Z I₀ = U₀`, the loop with the source `Re (U₀ e^(-iωt))` has
the motion with the current `Re (I₀ e^(-iωt))`. -/
theorem isLoopMotion_phasor (hL : L ≠ 0) (hC : C ≠ 0) (hω : ω ≠ 0)
    (h : impedance L R C ω * I₀ = U₀) :
    IsLoopMotion L R C (phasor U₀ ω) (phasor (Complex.I / ω * I₀) ω) (phasor I₀ ω) := by
  have hω' : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hω
  have hC' : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hC
  refine ⟨fun t => (hasDerivAt_phasor _ ω t).congr_deriv ?_,
    fun t => (hasDerivAt_phasor _ ω t).congr_deriv ?_⟩
  · have : -(Complex.I * ω) * (Complex.I / ω * I₀) = I₀ := by
      field_simp
      rw [Complex.I_sq]
      ring
    rw [this]
  · rw [eq_div_iff hL]
    have key : (L : ℂ) * (-(Complex.I * ω) * I₀)
        = U₀ - R * I₀ - (C : ℂ)⁻¹ * (Complex.I / ω * I₀) := by
      rw [← h, impedance]
      field_simp
      ring
    have h2 := congrArg (fun z : ℂ => (z * Complex.exp (-(Complex.I * ω * t))).re) key
    simp only [mul_assoc (L : ℂ), sub_mul, mul_assoc (R : ℂ), Complex.sub_re, ← Complex.ofReal_inv,
      Complex.re_ofReal_mul] at h2
    simp only [phasor]
    rw [mul_comm, h2, div_eq_inv_mul _ C, mul_assoc ((C⁻¹ : ℝ) : ℂ), Complex.re_ofReal_mul]

private theorem tendsto_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => Real.exp (-(a * t))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)

/-- Every discharge dies out if `R > 0`. -/
theorem tendsto_discharge (hL : 0 < L) (hR : 0 < R) (hC : 0 < C)
    (h : IsLoopMotion L R C 0 q I) : Tendsto q atTop (𝓝 0) := by
  set γ := R / (2 * L) with hγ
  have hγ0 : 0 < γ := div_pos hR (mul_pos two_pos hL)
  have hsol : ∀ q' I' : ℝ → ℝ, IsLoopMotion L R C 0 q' I' → q' 0 = q 0 → I' 0 = I 0 → q = q' :=
    fun q' I' h' hq hI => (h.unique h' hq.symm hI.symm).1
  rcases lt_trichotomy (γ ^ 2) (1 / (L * C)) with hlt | heq | hgt
  · set w := √(1 / (L * C) - γ ^ 2) with hw
    have hw0 : 0 < w := Real.sqrt_pos.2 (sub_pos.2 hlt)
    obtain ⟨q', I', h', h0, h1, hf⟩ := isLoopMotion_underdamped hL.ne' (q 0) (I 0) hγ hw0.ne'
      (Real.sq_sqrt (sub_pos.2 hlt).le) hC.ne'
    rw [hsol q' I' h' h0 h1, funext hf]
    refine squeeze_zero_norm (a := fun t => Real.exp (-(γ * t))
      * (|q 0| + |(I 0 + γ * q 0) / w|)) (fun t => ?_)
      (by simpa using (tendsto_exp_neg_mul hγ0).mul_const _)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_))
      (Real.exp_pos _).le
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  · obtain ⟨q', I', h', h0, h1, hf⟩ := isLoopMotion_critical hL.ne' hC.ne' (q 0) (I 0) hγ heq
    rw [hsol q' I' h' h0 h1, funext hf]
    have ht : Tendsto (fun t => t * Real.exp (-(γ * t))) atTop (𝓝 0) := by
      have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop hγ0)
      have h3 := h2.const_mul γ⁻¹
      rw [mul_zero] at h3
      refine h3.congr fun t => ?_
      simp only [Function.comp_apply, id_eq, pow_one]
      rw [← mul_assoc, inv_mul_cancel_left₀ hγ0.ne']
    have h4 := ((tendsto_exp_neg_mul hγ0).const_mul (q 0)).add
      (ht.const_mul (I 0 + γ * q 0))
    rw [mul_zero, mul_zero, add_zero] at h4
    exact h4.congr fun t => by ring
  · set w := √(γ ^ 2 - 1 / (L * C)) with hw
    have hw0 : 0 < w := Real.sqrt_pos.2 (sub_pos.2 hgt)
    have hw2 : w ^ 2 = γ ^ 2 - 1 / (L * C) := Real.sq_sqrt (sub_pos.2 hgt).le
    have hwγ : w < γ := by
      have : 0 < 1 / (L * C) := by positivity
      exact (sq_lt_sq₀ hw0.le hγ0.le).1 (by linarith)
    obtain ⟨q', I', h', h0, h1, hf⟩ := isLoopMotion_overdamped hL.ne' hC.ne' (q 0) (I 0) hγ
      hw0.ne' hw2
    rw [hsol q' I' h' h0 h1, funext hf]
    have h2 := ((tendsto_exp_neg_mul (sub_pos.2 hwγ)).const_mul
      ((q 0 + (I 0 + γ * q 0) / w) / 2)).add
      ((tendsto_exp_neg_mul (add_pos hγ0 hw0)).const_mul
        ((q 0 - (I 0 + γ * q 0) / w) / 2))
    rw [mul_zero, mul_zero, add_zero] at h2
    refine h2.congr fun t => ?_
    have e1 : Real.exp (-((γ - w) * t)) = Real.exp (-(γ * t)) * Real.exp (w * t) := by
      rw [← Real.exp_add]
      ring_nf
    have e2 : Real.exp (-((γ + w) * t)) = Real.exp (-(γ * t)) * Real.exp (-(w * t)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [e1, e2, Real.cosh_eq, Real.sinh_eq]
    ring

/-- **The steady state**: for `R > 0` every motion with a harmonic source approaches the forced
oscillation. -/
theorem tendsto_sub_phasor (hL : 0 < L) (hR : 0 < R) (hC : 0 < C) (hω : ω ≠ 0)
    (h : impedance L R C ω * I₀ = U₀) (hm : IsLoopMotion L R C (phasor U₀ ω) q I) :
    Tendsto (fun t => q t - phasor (Complex.I / ω * I₀) ω t) atTop (𝓝 0) := by
  have hd := hm.sub (isLoopMotion_phasor hL.ne' hC.ne' hω h)
  simp only [sub_self] at hd
  exact tendsto_discharge hL hR hC hd

/-- **The mean power** of the source over a period is `|I₀|² R/2`: all of it becomes heat. -/
theorem mean_power (hω : ω ≠ 0) (h : impedance L R C ω * I₀ = U₀) :
    (ω / (2 * π)) * ∫ t in (0 : ℝ)..2 * π / ω, phasor U₀ ω t * phasor I₀ ω t
      = ‖I₀‖ ^ 2 * R / 2 := by
  have hre : ∀ A : ℂ, ∀ t, phasor A ω t = A.re * Real.cos (ω * t) + A.im * Real.sin (ω * t) := by
    intro A t
    have e : -(Complex.I * ω * t) = ((-(ω * t) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [phasor, e, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_neg, Real.sin_neg]
    ring
  have key : ∫ t in (0 : ℝ)..2 * π / ω, phasor U₀ ω t * phasor I₀ ω t
      = (U₀.re * I₀.re + U₀.im * I₀.im) * (π / ω) := by
    have e : ∀ t, phasor U₀ ω t * phasor I₀ ω t
        = (fun x => (U₀.re * I₀.re) * Real.cos x ^ 2
          + (U₀.im * I₀.im) * Real.sin x ^ 2
          + (U₀.re * I₀.im + U₀.im * I₀.re) * (Real.sin x * Real.cos x)) (ω * t) := fun t => by
      rw [hre, hre]
      ring
    simp only [e]
    rw [intervalIntegral.integral_comp_mul_left
      (fun x => (U₀.re * I₀.re) * Real.cos x ^ 2 + (U₀.im * I₀.im) * Real.sin x ^ 2
        + (U₀.re * I₀.im + U₀.im * I₀.re) * (Real.sin x * Real.cos x)) hω,
      mul_zero, mul_div_cancel₀ _ hω,
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_sq,
      integral_sin_mul_cos₁]
    simp only [Real.sin_two_pi, Real.sin_zero, Real.cos_two_pi, Real.cos_zero, smul_eq_mul]
    field_simp
    ring
  have hRe : U₀.re * I₀.re + U₀.im * I₀.im = ‖I₀‖ ^ 2 * R := by
    have hz : (impedance L R C ω).re = R := by
      have : impedance L R C ω = R + ((1 / (ω * C) - ω * L : ℝ) : ℂ) * Complex.I := by
        rw [impedance]
        push_cast
        ring
      rw [this]
      simp
    rw [← h, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, hz]
    ring
  rw [key, hRe]
  have := Real.pi_ne_zero
  field_simp

theorem impedance_eq (L R C ω : ℝ) :
    impedance L R C ω = R + ((1 / (ω * C) - ω * L : ℝ) : ℂ) * Complex.I := by
  rw [impedance]
  push_cast
  ring

theorem sq_norm_impedance (L R C ω : ℝ) :
    ‖impedance L R C ω‖ ^ 2 = R ^ 2 + (1 / (ω * C) - ω * L) ^ 2 := by
  rw [impedance_eq, Complex.sq_norm, Complex.normSq_add_mul_I]

/-- The impedance is at least the resistance. -/
theorem norm_le_norm_impedance (L R C ω : ℝ) : |R| ≤ ‖impedance L R C ω‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [sq_norm_impedance]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **Resonance**: the impedance takes its smallest value `|R|`, and the current its largest
amplitude, exactly at `ω² = 1/(LC)`. -/
theorem norm_impedance_eq_iff (hC : C ≠ 0) (hω : ω ≠ 0) :
    ‖impedance L R C ω‖ = |R| ↔ ω ^ 2 * (L * C) = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_norm_impedance, sq_abs, add_eq_left,
    sq_eq_zero_iff, sub_eq_zero, div_eq_iff (mul_ne_zero hω hC)]
  constructor <;> intro h <;> linear_combination -h

end PhysicsMath.Electromagnetism.Circuits
