module

public import PhysicsMath.Mathematics.ScaledDerivatives
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import PhysicsMath.ClassicalMechanics.ForcedMotion.Oscillator
public import PhysicsMath.Mathematics.CauchySchlomilch
public import PhysicsMath.Mathematics.PeriodicAsymptotics

/-!
# The periodically driven oscillator and resonance

`x'' + 2γ x' + ω₀² x = f cos ωt` with friction `γ > 0`: the steady oscillation, that every motion
tends to it, and the power that the force puts in.

## Physical assumptions
Those of `Oscillator.lean` (Newton's second law; spring, friction and force are inputs). The force
is a cosine, and the particle has unit mass, so that `f` is an acceleration and the powers are per
unit mass.

## Main definitions
- `cosineDrive`, `steadyPosition`, `drivenAmplitude`, `phaseShift`, `absorbedPower`

## Main results
- `steadyPosition_eq_amplitude`: `A cos(ωt - δ)` with `A = f/√((ω₀² - ω²)² + 4γ²ω²)` and
  `tan δ = 2γω/(ω₀² - ω²)` (`tan_phaseShift`)
- `eq_steady_of_periodic`: the steady oscillation is the only periodic motion
- `tendsto_sub_steady`: every motion tends to it: **the start is forgotten**
- `mean_work_eq`, `mean_friction_loss_eq`, `tendsto_mean_work`: the mean absorbed power
  `P = γf²ω²/((ω₀² - ω²)² + 4γ²ω²)` is the work of the force and equals the loss by friction
- `absorbedPower_le`, `absorbedPower_eq_max_iff`: the maximum `f²/(4γ)` is at `ω = ω₀` exactly
- `absorbedPower_eq_half_iff`: half of it at `√(ω₀² + γ²) ∓ γ`: the width is `2γ`
- `integral_absorbedPower`: `∫₀^∞ P dω = πf²/4`, independent of `γ` and `ω₀`
- `drivenAmplitude_le`, `drivenAmplitude_eq_iff`: the largest amplitude is at
  `ω² = ω₀² - 2γ²` if this is positive, else at `ω = 0`
-/

@[expose] public section

open Real Filter Topology MeasureTheory Set PhysicsMath.Mathematics

namespace PhysicsMath.ClassicalMechanics.ForcedMotion

variable {γ ω₀ ω f : ℝ} {x v : ℝ → ℝ}

/-- The force `f cos ωt`. -/
noncomputable def cosineDrive (f ω : ℝ) (t : ℝ) : ℝ := f * cos (ω * t)

/-- `(ω₀² - ω²)² + 4γ²ω²`. -/
noncomputable def resonanceDenom (γ ω₀ ω : ℝ) : ℝ := (ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * γ * ω) ^ 2

theorem resonanceDenom_pos (hγ : 0 < γ) (hω₀ : 0 < ω₀) (ω : ℝ) :
    0 < resonanceDenom γ ω₀ ω := by
  unfold resonanceDenom
  rcases eq_or_ne ω 0 with rfl | h
  · have : 0 < (ω₀ ^ 2) ^ 2 := by positivity
    simpa using this
  · have : 0 < (2 * γ * ω) ^ 2 := by positivity
    positivity

/-- The **steady oscillation**. -/
noncomputable def steadyPosition (γ ω₀ f ω t : ℝ) : ℝ :=
  f / resonanceDenom γ ω₀ ω * ((ω₀ ^ 2 - ω ^ 2) * cos (ω * t) + 2 * γ * ω * sin (ω * t))

/-- The velocity of the steady oscillation. -/
noncomputable def steadyVelocity (γ ω₀ f ω t : ℝ) : ℝ :=
  f / resonanceDenom γ ω₀ ω * ω
    * (-(ω₀ ^ 2 - ω ^ 2) * sin (ω * t) + 2 * γ * ω * cos (ω * t))

/-- The steady oscillation is a motion. -/
theorem isOscillatorMotion_steady (hγ : 0 < γ) (hω₀ : 0 < ω₀) (f ω : ℝ) :
    IsOscillatorMotion γ ω₀ (cosineDrive f ω) (steadyPosition γ ω₀ f ω)
      (steadyVelocity γ ω₀ f ω) := by
  have hD := (resonanceDenom_pos hγ hω₀ ω).ne'
  refine ⟨fun t => ?_, fun t => ?_⟩
  · refine ((((Mathematics.hasDerivAt_cos_const_mul ω t).const_mul (ω₀ ^ 2 - ω ^ 2)).add
      ((Mathematics.hasDerivAt_sin_const_mul ω t).const_mul (2 * γ * ω))).const_mul
      (f / resonanceDenom γ ω₀ ω)).congr_deriv ?_
    simp only [steadyVelocity]
    ring
  · refine ((((Mathematics.hasDerivAt_sin_const_mul ω t).const_mul (-(ω₀ ^ 2 - ω ^ 2))).add
      ((Mathematics.hasDerivAt_cos_const_mul ω t).const_mul (2 * γ * ω))).const_mul
      (f / resonanceDenom γ ω₀ ω * ω)).congr_deriv ?_
    have e : f * cos (ω * t)
        = f / resonanceDenom γ ω₀ ω * resonanceDenom γ ω₀ ω * cos (ω * t) := by
      rw [div_mul_cancel₀ _ hD]
    simp only [cosineDrive, steadyPosition, steadyVelocity]
    rw [e, resonanceDenom]
    ring

/-! ### Amplitude and phase -/

/-- The amplitude `f/√((ω₀² - ω²)² + 4γ²ω²)`. -/
noncomputable def drivenAmplitude (γ ω₀ f ω : ℝ) : ℝ := f / √(resonanceDenom γ ω₀ ω)

/-- The phase lag `δ`: the argument of `ω₀² - ω² + 2iγω`. -/
noncomputable def phaseShift (γ ω₀ ω : ℝ) : ℝ := Complex.arg ⟨ω₀ ^ 2 - ω ^ 2, 2 * γ * ω⟩

theorem tan_phaseShift (γ ω₀ ω : ℝ) : tan (phaseShift γ ω₀ ω) = 2 * γ * ω / (ω₀ ^ 2 - ω ^ 2) :=
  Complex.tan_arg _

/-- The steady oscillation is `A cos(ωt - δ)`. -/
theorem steadyPosition_eq_amplitude (hγ : 0 < γ) (hω₀ : 0 < ω₀) (f ω t : ℝ) :
    steadyPosition γ ω₀ f ω t
      = drivenAmplitude γ ω₀ f ω * cos (ω * t - phaseShift γ ω₀ ω) := by
  have hD := resonanceDenom_pos hγ hω₀ ω
  set z : ℂ := ⟨ω₀ ^ 2 - ω ^ 2, 2 * γ * ω⟩ with hz
  have hn : ‖z‖ = √(resonanceDenom γ ω₀ ω) := by
    rw [Complex.norm_def, Complex.normSq_apply, resonanceDenom]
    simp only [hz]
    ring_nf
  have hz0 : z ≠ 0 := norm_pos_iff.1 (hn ▸ sqrt_pos.2 hD)
  have hs : √(resonanceDenom γ ω₀ ω) * √(resonanceDenom γ ω₀ ω) = resonanceDenom γ ω₀ ω :=
    mul_self_sqrt hD.le
  have hs0 : √(resonanceDenom γ ω₀ ω) ≠ 0 := (sqrt_pos.2 hD).ne'
  rw [steadyPosition, drivenAmplitude, phaseShift, ← hz, cos_sub, Complex.cos_arg hz0,
    Complex.sin_arg, hn]
  have e : f / resonanceDenom γ ω₀ ω
      = f / √(resonanceDenom γ ω₀ ω) / √(resonanceDenom γ ω₀ ω) := by
    rw [div_div, hs]
  rw [e]
  simp only [hz]
  ring

/-! ### The start is forgotten -/

/-- **Every motion tends to the steady oscillation**, in position and in velocity. -/
theorem tendsto_sub_steady (hγ : 0 < γ) (hω₀ : 0 < ω₀)
    (h : IsOscillatorMotion γ ω₀ (cosineDrive f ω) x v) :
    Tendsto (fun t => x t - steadyPosition γ ω₀ f ω t) atTop (𝓝 0) ∧
      Tendsto (fun t => v t - steadyVelocity γ ω₀ f ω t) atTop (𝓝 0) := by
  have hd := h.sub (isOscillatorMotion_steady hγ hω₀ f ω)
  rw [sub_self] at hd
  exact ⟨hd.tendsto_zero hγ hω₀, hd.tendsto_velocity_zero hγ hω₀⟩

theorem periodic_steadyPosition (hω : ω ≠ 0) :
    Function.Periodic (steadyPosition γ ω₀ f ω) (2 * π / ω) := fun t => by
  simp only [steadyPosition, mul_add, mul_div_cancel₀ _ hω, cos_add_two_pi, sin_add_two_pi]

theorem periodic_steadyVelocity (hω : ω ≠ 0) :
    Function.Periodic (steadyVelocity γ ω₀ f ω) (2 * π / ω) := fun t => by
  simp only [steadyVelocity, mul_add, mul_div_cancel₀ _ hω, cos_add_two_pi, sin_add_two_pi]

/-- **The steady oscillation is the only periodic motion**, whatever the period. -/
theorem eq_steady_of_periodic (hγ : 0 < γ) (hω₀ : 0 < ω₀)
    (h : IsOscillatorMotion γ ω₀ (cosineDrive f ω) x v) {T : ℝ} (hT : 0 < T)
    (hx : Function.Periodic x T) : x = steadyPosition γ ω₀ f ω := by
  obtain ⟨S, hS, hs⟩ : ∃ S > 0, Function.Periodic (steadyPosition γ ω₀ f ω) S := by
    rcases eq_or_ne ω 0 with rfl | hω
    · exact ⟨1, one_pos, fun t => by simp [steadyPosition]⟩
    · refine ⟨|2 * π / ω|, abs_pos.2 (div_ne_zero two_pi_pos.ne' hω), ?_⟩
      rcases abs_choice (2 * π / ω) with e | e <;> rw [e]
      exacts [periodic_steadyPosition hω, (periodic_steadyPosition hω).neg]
  exact eq_of_periodic_of_tendsto_sub hx hs hT hS (tendsto_sub_steady hγ hω₀ h).1

/-! ### The absorbed power -/

/-- The mean absorbed power per unit mass, `γf²ω²/((ω₀² - ω²)² + 4γ²ω²)`. That it is the mean work
of the force is `mean_work_eq`. -/
noncomputable def absorbedPower (γ ω₀ f ω : ℝ) : ℝ := γ * f ^ 2 * ω ^ 2 / resonanceDenom γ ω₀ ω

private theorem integral_quadratic_trig (hω : ω ≠ 0) (p q r : ℝ) :
    ∫ t in (0 : ℝ)..2 * π / ω,
        (p * cos (ω * t) ^ 2 + q * (sin (ω * t) * cos (ω * t)) + r * sin (ω * t) ^ 2)
      = (p + r) * π / ω := by
  rw [intervalIntegral.integral_comp_mul_left (fun s => p * cos s ^ 2 + q * (sin s * cos s)
    + r * sin s ^ 2) hω, mul_zero, mul_div_cancel₀ _ hω]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_mul_cos₁,
    integral_sin_sq]
  · simp only [sin_two_pi, sin_zero, smul_eq_mul]
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- **The mean work of the force** over a period of the steady oscillation is `P`. -/
theorem mean_work_eq (hγ : 0 < γ) (hω₀ : 0 < ω₀) (hω : ω ≠ 0) (f : ℝ) :
    ω / (2 * π) * ∫ t in (0 : ℝ)..2 * π / ω, cosineDrive f ω t * steadyVelocity γ ω₀ f ω t
      = absorbedPower γ ω₀ f ω := by
  have hD := (resonanceDenom_pos hγ hω₀ ω).ne'
  set c := f ^ 2 * ω / resonanceDenom γ ω₀ ω with hc
  have e : ∀ t, cosineDrive f ω t * steadyVelocity γ ω₀ f ω t
      = c * (2 * γ * ω) * cos (ω * t) ^ 2
        + -(c * (ω₀ ^ 2 - ω ^ 2)) * (sin (ω * t) * cos (ω * t)) + 0 * sin (ω * t) ^ 2 :=
    fun t => by
      rw [cosineDrive, steadyVelocity, hc]
      ring
  simp only [e]
  rw [integral_quadratic_trig hω, hc, absorbedPower]
  field_simp
  ring

/-- **The mean loss by friction** `2γ v²` over a period is `P` as well. -/
theorem mean_friction_loss_eq (hγ : 0 < γ) (hω₀ : 0 < ω₀) (hω : ω ≠ 0) (f : ℝ) :
    ω / (2 * π) * ∫ t in (0 : ℝ)..2 * π / ω, 2 * γ * steadyVelocity γ ω₀ f ω t ^ 2
      = absorbedPower γ ω₀ f ω := by
  have hD := (resonanceDenom_pos hγ hω₀ ω).ne'
  set c := 2 * γ * (f / resonanceDenom γ ω₀ ω * ω) ^ 2 with hc
  set a := ω₀ ^ 2 - ω ^ 2 with ha
  set b := 2 * γ * ω with hb
  have e : ∀ t, 2 * γ * steadyVelocity γ ω₀ f ω t ^ 2
      = c * b ^ 2 * cos (ω * t) ^ 2 + -(2 * c * a * b) * (sin (ω * t) * cos (ω * t))
        + c * a ^ 2 * sin (ω * t) ^ 2 := fun t => by
    rw [steadyVelocity, hc, ← ha, ← hb]
    ring
  simp only [e]
  rw [integral_quadratic_trig hω, hc, absorbedPower,
    show resonanceDenom γ ω₀ ω = a ^ 2 + b ^ 2 by rw [ha, hb, resonanceDenom]] at *
  field_simp
  ring

/-- **For every motion** the mean work over one period of the force tends to `P`. -/
theorem tendsto_mean_work (hγ : 0 < γ) (hω₀ : 0 < ω₀) (hω : 0 < ω)
    (h : IsOscillatorMotion γ ω₀ (cosineDrive f ω) x v) :
    Tendsto (fun s => ω / (2 * π) * ∫ t in s..s + 2 * π / ω, cosineDrive f ω t * v t) atTop
      (𝓝 (absorbedPower γ ω₀ f ω)) := by
  set T := 2 * π / ω with hT
  have hT0 : 0 ≤ T := by positivity
  have hv : Continuous v :=
    continuous_iff_continuousAt.2 fun t => (h.hasDerivAt_velocity t).continuousAt
  have hsv : Continuous (steadyVelocity γ ω₀ f ω) := by
    unfold steadyVelocity
    fun_prop
  have hd : Continuous (cosineDrive f ω) := by
    unfold cosineDrive
    fun_prop
  have hper : Function.Periodic (fun t => cosineDrive f ω t * steadyVelocity γ ω₀ f ω t) T :=
    fun t => by
      dsimp only
      rw [periodic_steadyVelocity hω.ne' t]
      simp only [cosineDrive, hT, mul_add, mul_div_cancel₀ _ hω.ne', cos_add_two_pi]
  have hz : Tendsto (fun t => cosineDrive f ω t * (v t - steadyVelocity γ ω₀ f ω t)) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm (a := fun t => |f| * ‖v t - steadyVelocity γ ω₀ f ω t‖)
      (fun t => ?_) ?_
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [cosineDrive, norm_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    · simpa using ((tendsto_sub_steady hγ hω₀ h).2.norm).const_mul |f|
  have := ((tendsto_intervalIntegral_window hz hT0).const_add
    (∫ t in (0 : ℝ)..T, cosineDrive f ω t * steadyVelocity γ ω₀ f ω t)).const_mul (ω / (2 * π))
  rw [add_zero, mean_work_eq hγ hω₀ hω.ne'] at this
  refine this.congr fun s => ?_
  have hp := Function.Periodic.intervalIntegral_add_eq hper s 0
  rw [zero_add] at hp
  rw [← hp, ← intervalIntegral.integral_add]
  · congr 2
    funext t
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-! ### Resonance -/

/-- No frequency absorbs more than `f²/(4γ)`. -/
theorem absorbedPower_le (hγ : 0 < γ) (hω₀ : 0 < ω₀) (f ω : ℝ) :
    absorbedPower γ ω₀ f ω ≤ f ^ 2 / (4 * γ) := by
  rw [absorbedPower, div_le_div_iff₀ (resonanceDenom_pos hγ hω₀ ω) (by positivity),
    resonanceDenom]
  nlinarith [mul_nonneg (sq_nonneg f) (sq_nonneg (ω₀ ^ 2 - ω ^ 2))]

/-- **The maximum of the absorbed power is at `ω = ω₀`** exactly. -/
theorem absorbedPower_eq_max_iff (hγ : 0 < γ) (hω₀ : 0 < ω₀) (hω : 0 < ω) (hf : f ≠ 0) :
    absorbedPower γ ω₀ f ω = f ^ 2 / (4 * γ) ↔ ω = ω₀ := by
  rw [absorbedPower, div_eq_div_iff (resonanceDenom_pos hγ hω₀ ω).ne' (by positivity),
    resonanceDenom]
  refine ⟨fun h => ?_, fun h => by rw [h]; ring⟩
  have h1 : f ^ 2 * (ω₀ ^ 2 - ω ^ 2) ^ 2 = 0 := by linear_combination -h
  have h2 := pow_eq_zero_iff two_ne_zero |>.1
    ((mul_eq_zero.1 h1).resolve_left (pow_ne_zero 2 hf))
  exact ((pow_left_inj₀ hω.le hω₀.le two_ne_zero).1 (sub_eq_zero.1 h2).symm)

/-- **The width of the resonance is `2γ`**: half of the maximum is absorbed exactly at
`√(ω₀² + γ²) - γ` and at `√(ω₀² + γ²) + γ`. -/
theorem absorbedPower_eq_half_iff (hγ : 0 < γ) (hω₀ : 0 < ω₀) (hω : 0 < ω) (hf : f ≠ 0) :
    absorbedPower γ ω₀ f ω = f ^ 2 / (4 * γ) / 2
      ↔ ω = √(ω₀ ^ 2 + γ ^ 2) - γ ∨ ω = √(ω₀ ^ 2 + γ ^ 2) + γ := by
  set s := √(ω₀ ^ 2 + γ ^ 2) with hs
  have hs2 : s ^ 2 = ω₀ ^ 2 + γ ^ 2 := sq_sqrt (by positivity)
  have hsγ : γ < s := by
    rw [hs]
    exact lt_sqrt_of_sq_lt (lt_add_of_pos_left _ (by positivity))
  have key : absorbedPower γ ω₀ f ω = f ^ 2 / (4 * γ) / 2
      ↔ (ω₀ ^ 2 - ω ^ 2) ^ 2 = (2 * γ * ω) ^ 2 := by
    rw [absorbedPower, div_div, div_eq_div_iff (resonanceDenom_pos hγ hω₀ ω).ne' (by positivity),
      resonanceDenom]
    refine ⟨fun h => ?_, fun h => by rw [h]; ring⟩
    have h1 : f ^ 2 * ((ω₀ ^ 2 - ω ^ 2) ^ 2 - (2 * γ * ω) ^ 2) = 0 := by
      linear_combination -h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (pow_ne_zero 2 hf))
  rw [key, sq_eq_sq_iff_eq_or_eq_neg]
  have f1 : ω₀ ^ 2 - ω ^ 2 - 2 * γ * ω = (s - γ - ω) * (ω + s + γ) := by
    linear_combination -hs2
  have f2 : ω₀ ^ 2 - ω ^ 2 - -(2 * γ * ω) = (s + γ - ω) * (ω + s - γ) := by
    linear_combination -hs2
  have n1 : ω + s + γ ≠ 0 := by linarith
  have n2 : ω + s - γ ≠ 0 := by linarith
  rw [← sub_eq_zero, f1, ← sub_eq_zero (b := -(2 * γ * ω)), f2, mul_eq_zero, mul_eq_zero,
    or_iff_left n1, or_iff_left n2, sub_eq_zero, sub_eq_zero, eq_comm, @eq_comm _ (s + γ)]

/-- **The area under the resonance curve** is `πf²/4`, whatever the friction and the frequency of
the oscillator are. -/
theorem integral_absorbedPower (hγ : 0 < γ) (hω₀ : 0 < ω₀) (f : ℝ) :
    ∫ ω in Ioi (0 : ℝ), absorbedPower γ ω₀ f ω = π * f ^ 2 / 4 := by
  set a := (2 * γ)⁻¹ with ha
  set g : ℝ → ℝ := fun u => γ * f ^ 2 * a ^ 2 * (1 + (u * a) ^ 2)⁻¹ with hg
  have ha0 : 0 < a := by positivity
  have hgc : Continuous g :=
    continuous_const.mul ((by fun_prop : Continuous fun u : ℝ => 1 + (u * a) ^ 2).inv₀
      fun u => (by positivity : (0 : ℝ) < 1 + (u * a) ^ 2).ne')
  have hgi : Integrable g := (integrable_inv_one_add_sq.comp_mul_right' ha0.ne').const_mul _
  have key := integral_Ioi_comp_sub_div hgc hgi (fun u => by simp only [hg, neg_mul, neg_sq])
    (pow_pos hω₀ 2)
  have e : EqOn (absorbedPower γ ω₀ f) (fun ω => g (ω - ω₀ ^ 2 / ω)) (Ioi 0) := fun ω hω => by
    have hω' : ω ≠ 0 := ne_of_gt hω
    have h1 : 1 + ((ω - ω₀ ^ 2 / ω) * a) ^ 2
        = resonanceDenom γ ω₀ ω / (2 * γ * ω) ^ 2 := by
      rw [ha, resonanceDenom]
      field_simp
      ring
    simp only [absorbedPower, hg]
    rw [h1, inv_div, ha]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi e, key]
  simp only [hg]
  rw [integral_const_mul, Measure.integral_comp_mul_right (fun u : ℝ => (1 + u ^ 2)⁻¹),
    integral_univ_inv_one_add_sq, smul_eq_mul, abs_of_pos (inv_pos.2 ha0), ha]
  field_simp
  ring

/-! ### The largest amplitude -/

private theorem resonanceDenom_sub (γ ω₀ ω : ℝ) (s : ℝ) (hs : s ^ 2 = max (ω₀ ^ 2 - 2 * γ ^ 2) 0) :
    resonanceDenom γ ω₀ ω - resonanceDenom γ ω₀ s
      = (ω ^ 2 - s ^ 2) ^ 2 + 2 * max (2 * γ ^ 2 - ω₀ ^ 2) 0 * ω ^ 2 := by
  unfold resonanceDenom
  rcases le_total (ω₀ ^ 2) (2 * γ ^ 2) with h | h
  · rw [max_eq_right (sub_nonpos.2 h)] at hs
    rw [max_eq_left (sub_nonneg.2 h), pow_eq_zero_iff two_ne_zero |>.1 hs]
    ring
  · rw [max_eq_left (sub_nonneg.2 h)] at hs
    rw [max_eq_right (sub_nonpos.2 h)]
    linear_combination (norm := ring_nf) (2 * ω ^ 2 - 2 * s ^ 2) * hs

/-- **The largest amplitude** is reached at `ω = √(max (ω₀² - 2γ²) 0)`. -/
theorem drivenAmplitude_le (hγ : 0 < γ) (hω₀ : 0 < ω₀) (hf : 0 ≤ f) (ω : ℝ) :
    drivenAmplitude γ ω₀ f ω ≤ drivenAmplitude γ ω₀ f (√(max (ω₀ ^ 2 - 2 * γ ^ 2) 0)) := by
  refine div_le_div_of_nonneg_left hf (sqrt_pos.2 (resonanceDenom_pos hγ hω₀ _))
    (sqrt_le_sqrt ?_)
  rw [← sub_nonneg, resonanceDenom_sub γ ω₀ ω _ (sq_sqrt (le_max_right _ _))]
  have := le_max_right (2 * γ ^ 2 - ω₀ ^ 2) 0
  positivity

/-- For a positive force the largest amplitude is reached at this frequency only. -/
theorem drivenAmplitude_eq_iff (hγ : 0 < γ) (hω₀ : 0 < ω₀) (hf : 0 < f) (hω : 0 ≤ ω) :
    drivenAmplitude γ ω₀ f ω = drivenAmplitude γ ω₀ f (√(max (ω₀ ^ 2 - 2 * γ ^ 2) 0))
      ↔ ω = √(max (ω₀ ^ 2 - 2 * γ ^ 2) 0) := by
  refine ⟨fun h => ?_, fun h => by rw [← h]⟩
  set s := √(max (ω₀ ^ 2 - 2 * γ ^ 2) 0) with hs
  have hsq : s ^ 2 = max (ω₀ ^ 2 - 2 * γ ^ 2) 0 := sq_sqrt (le_max_right _ _)
  have h1 : resonanceDenom γ ω₀ ω = resonanceDenom γ ω₀ s := by
    unfold drivenAmplitude at h
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_inj' hf.ne', inv_inj,
      sqrt_inj (resonanceDenom_pos hγ hω₀ _).le (resonanceDenom_pos hγ hω₀ _).le] at h
    exact h
  have h2 := resonanceDenom_sub γ ω₀ ω s hsq
  rw [h1, sub_self] at h2
  have h3 : (ω ^ 2 - s ^ 2) ^ 2 = 0 := by
    have := mul_nonneg (mul_nonneg zero_le_two (le_max_right (2 * γ ^ 2 - ω₀ ^ 2) 0))
      (sq_nonneg ω)
    linarith [sq_nonneg (ω ^ 2 - s ^ 2)]
  rw [pow_eq_zero_iff two_ne_zero, sub_eq_zero] at h3
  exact (pow_left_inj₀ hω (sqrt_nonneg _) two_ne_zero).1 h3

end PhysicsMath.ClassicalMechanics.ForcedMotion
