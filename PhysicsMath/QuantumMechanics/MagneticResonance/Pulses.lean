module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import PhysicsMath.QuantumMechanics.MagneticResonance.Stationary

/-!
# Pulses: inversion recovery and Ernst's angle

Without the rotating field Bloch's equations are solved explicitly: the transverse part rotates
with the detuning and decays with `T₂`, the longitudinal part relaxes with `T₁`. A short strong
pulse turns the magnetization about the axis of the field by an angle `θ`.

After a turn by `π` from equilibrium, `w = w₀ (1 - 2 e^{-t/T₁})` (inversion recovery). If pulses of
the angle `θ` are repeated at the distance `T_R` and the transverse part is gone before the next
pulse, the periodic state gives the signal `w₀ sin θ (1 - E)/(1 - E cos θ)`, `E = e^{-T_R/T₁}`, and
every initial state converges to it. It is largest exactly at `cos θ = E` (Ernst's angle), with the
value `w₀ √((1 - E)/(1 + E))`.

## Physical assumptions
Lindblad's equation, through `Bloch.lean`.

## Inputs
The pulses are so short that relaxation and the detuning during a pulse can be neglected; in the
repeated experiment the transverse part has vanished before the next pulse (`T₂ ≪ T_R`, or a
spoiling field gradient).

## Main results
- `solvesBloch_freeEvolution`, `SolvesBloch.eq_freeEvolution`: free evolution
- `inversion_recovery`
- `hasDerivAt_rfPulse`: the turn is the motion under the rotating field alone
- `tendsto_repeatedPulses`: **the periodic state of repeated pulses**
- `ernstSignal_le`, `ernstSignal_eq_iff`: **Ernst's angle**

## References
- F. Bloch, *Nuclear Induction*, Phys. Rev. **70**, 460 (1946)
- R. R. Ernst, W. A. Anderson, *Application of Fourier Transform Spectroscopy to Magnetic
  Resonance*, Rev. Sci. Instrum. **37**, 93 (1966)
-/

@[expose] public section

open Set Real Filter
open scoped Topology

namespace PhysicsMath.QuantumMechanics.MagneticResonance

variable {Δ T₁ T₂ w₀ θ : ℝ}

/-! ### Free evolution -/

/-- **Free evolution** for the time `t`, without the rotating field. -/
noncomputable def freeEvolution (Δ T₁ T₂ w₀ t : ℝ) (m : Magnetization) : Magnetization :=
  ⟨exp (-t / T₂) * (m.u * cos (Δ * t) - m.v * sin (Δ * t)),
    exp (-t / T₂) * (m.u * sin (Δ * t) + m.v * cos (Δ * t)),
    w₀ + (m.w - w₀) * exp (-t / T₁)⟩

@[simp]
theorem freeEvolution_zero (m : Magnetization) : freeEvolution Δ T₁ T₂ w₀ 0 m = m := by
  ext <;> simp [freeEvolution]

theorem solvesBloch_freeEvolution (m : Magnetization) (s : Set ℝ) :
    SolvesBloch Δ 0 T₁ T₂ w₀ (fun t => freeEvolution Δ T₁ T₂ w₀ t m) s := by
  have he : ∀ T t : ℝ, HasDerivAt (fun t => exp (-t / T)) (-(exp (-t / T) / T)) t := fun T t => by
    refine ((hasDerivAt_id t).neg.div_const T).exp.congr_deriv ?_
    simp only [Pi.neg_apply, id]
    ring
  have hc : ∀ t : ℝ, HasDerivAt (fun t => cos (Δ * t)) (-sin (Δ * t) * Δ) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul Δ).cos
  have hs : ∀ t : ℝ, HasDerivAt (fun t => sin (Δ * t)) (cos (Δ * t) * Δ) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul Δ).sin
  refine ⟨fun t _ => ?_, fun t _ => ?_, fun t _ => ?_⟩ <;> refine HasDerivAt.hasDerivWithinAt ?_
  · refine ((he T₂ t).mul (((hc t).const_mul m.u).sub ((hs t).const_mul m.v))).congr_deriv ?_
    simp only [blochRHS, freeEvolution, Pi.sub_apply]
    ring
  · refine ((he T₂ t).mul (((hs t).const_mul m.u).add ((hc t).const_mul m.v))).congr_deriv ?_
    simp only [blochRHS, freeEvolution, Pi.add_apply]
    ring
  · refine (((he T₁ t).const_mul (m.w - w₀)).const_add w₀).congr_deriv ?_
    simp only [blochRHS, freeEvolution]
    ring

/-- Every solution without the rotating field is the free evolution of its initial value. -/
theorem SolvesBloch.eq_freeEvolution {m : ℝ → Magnetization}
    (h : SolvesBloch Δ 0 T₁ T₂ w₀ m (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    m t = freeEvolution Δ T₁ T₂ w₀ t (m 0) :=
  h.eq_of_eq_zero (solvesBloch_freeEvolution (m 0) _) (freeEvolution_zero _).symm ht

/-! ### Pulses -/

/-- A short pulse of the angle `θ`: the rotation about the axis of the rotating field. -/
noncomputable def rfPulse (θ : ℝ) (m : Magnetization) : Magnetization :=
  ⟨m.u, cos θ * m.v - sin θ * m.w, sin θ * m.v + cos θ * m.w⟩

@[simp]
theorem rfPulse_zero (m : Magnetization) : rfPulse 0 m = m := by
  ext <;> simp [rfPulse]

/-- The turn solves the equations of a resonant field without detuning and relaxation,
`du/dθ = 0`, `dv/dθ = -w`, `dw/dθ = v`, where `θ = ω₁ t`. -/
theorem hasDerivAt_rfPulse (m : Magnetization) (θ : ℝ) :
    HasDerivAt (fun x => (rfPulse x m).u) 0 θ
      ∧ HasDerivAt (fun x => (rfPulse x m).v) (-(rfPulse θ m).w) θ
      ∧ HasDerivAt (fun x => (rfPulse x m).w) (rfPulse θ m).v θ := by
  refine ⟨hasDerivAt_const _ _, ?_, ?_⟩
  · refine (((hasDerivAt_cos θ).mul_const m.v).sub ((hasDerivAt_sin θ).mul_const m.w)).congr_deriv
      ?_
    simp only [rfPulse]
    ring
  · refine (((hasDerivAt_sin θ).mul_const m.v).add ((hasDerivAt_cos θ).mul_const m.w)).congr_deriv
      ?_
    simp only [rfPulse]
    ring

/-- **Inversion recovery**: after a turn by `π` from equilibrium, `w = w₀ (1 - 2 e^{-t/T₁})`. -/
theorem inversion_recovery {m : ℝ → Magnetization} (h : SolvesBloch Δ 0 T₁ T₂ w₀ m (Ici 0))
    (h0 : m 0 = rfPulse π ⟨0, 0, w₀⟩) {t : ℝ} (ht : 0 ≤ t) :
    (m t).w = w₀ * (1 - 2 * exp (-t / T₁)) := by
  rw [h.eq_freeEvolution ht, h0]
  simp only [freeEvolution, rfPulse, cos_pi, sin_pi]
  ring

/-! ### Repeated pulses -/

/-- The longitudinal magnetization just before the next pulse, if it was `w` before a pulse of the
angle `θ` and `E = e^{-T_R/T₁}`. -/
noncomputable def recoveryMap (θ E w₀ w : ℝ) : ℝ := w₀ + (cos θ * w - w₀) * E

/-- `recoveryMap` is a pulse followed by free evolution, from a state without transverse part. -/
theorem freeEvolution_rfPulse_w (TR w : ℝ) :
    (freeEvolution Δ T₁ T₂ w₀ TR (rfPulse θ ⟨0, 0, w⟩)).w
      = recoveryMap θ (exp (-TR / T₁)) w₀ w := by
  simp [freeEvolution, rfPulse, recoveryMap]

/-- The longitudinal magnetization before the pulses in the periodic state. -/
noncomputable def periodicValue (θ E w₀ : ℝ) : ℝ := w₀ * (1 - E) / (1 - E * cos θ)

private theorem one_sub_mul_cos_pos {E : ℝ} (h0 : 0 ≤ E) (h1 : E < 1) (θ : ℝ) :
    0 < 1 - E * cos θ := by
  have := mul_le_mul_of_nonneg_left (cos_le_one θ) h0
  linarith

theorem recoveryMap_periodicValue {E : ℝ} (h0 : 0 ≤ E) (h1 : E < 1) :
    recoveryMap θ E w₀ (periodicValue θ E w₀) = periodicValue θ E w₀ := by
  have h : periodicValue θ E w₀ * (1 - E * cos θ) = w₀ * (1 - E) :=
    div_mul_cancel₀ _ (one_sub_mul_cos_pos h0 h1 θ).ne'
  unfold recoveryMap
  linear_combination -h

/-- **Every initial state converges to the periodic state** of the repeated pulses. -/
theorem tendsto_repeatedPulses {E : ℝ} (h0 : 0 ≤ E) (h1 : E < 1) (w : ℝ) :
    Tendsto (fun n => (recoveryMap θ E w₀)^[n] w) atTop (𝓝 (periodicValue θ E w₀)) := by
  have hstep : ∀ x, recoveryMap θ E w₀ x
      = periodicValue θ E w₀ + E * cos θ * (x - periodicValue θ E w₀) := fun x => by
    have h := recoveryMap_periodicValue (θ := θ) (w₀ := w₀) h0 h1
    unfold recoveryMap at h ⊢
    linear_combination h
  have h : ∀ n, (recoveryMap θ E w₀)^[n] w
      = periodicValue θ E w₀ + (E * cos θ) ^ n * (w - periodicValue θ E w₀) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hstep]
      ring
  simp only [h]
  have hq : |E * cos θ| < 1 := by
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_right h0 (abs_cos_le_one θ)).trans_lt h1
  simpa using ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq).mul_const
    (w - periodicValue θ E w₀)).const_add (periodicValue θ E w₀)

/-! ### Ernst's angle -/

/-- The transverse signal of the periodic state for `w₀ = 1`,
`sin θ (1 - E)/(1 - E cos θ)`. -/
noncomputable def ernstSignal (E θ : ℝ) : ℝ := sin θ * periodicValue θ E 1

/-- The signal right after a pulse of the periodic state is `-v = w₀ sin θ (1-E)/(1-E cos θ)`. -/
theorem rfPulse_periodicValue_v (E : ℝ) :
    (rfPulse θ ⟨0, 0, periodicValue θ E w₀⟩).v = -(w₀ * ernstSignal E θ) := by
  simp only [rfPulse, ernstSignal, periodicValue]
  ring

private theorem ernst_identity {E : ℝ} (h0 : 0 ≤ E) (h1 : E < 1) (θ : ℝ) :
    (1 - E) / (1 + E) - ernstSignal E θ ^ 2
      = (1 - E) * (cos θ - E) ^ 2 / ((1 + E) * (1 - E * cos θ) ^ 2) := by
  have := (one_sub_mul_cos_pos h0 h1 θ).ne'
  have : 1 + E ≠ 0 := by positivity
  unfold ernstSignal periodicValue
  rw [one_mul, mul_pow, div_pow, sin_sq]
  field_simp
  ring

/-- The signal is at most `√((1 - E)/(1 + E))`. -/
theorem ernstSignal_le {E : ℝ} (h0 : 0 ≤ E) (h1 : E < 1) (θ : ℝ) :
    |ernstSignal E θ| ≤ √((1 - E) / (1 + E)) := by
  refine abs_le_sqrt (sub_nonneg.1 ?_)
  rw [ernst_identity h0 h1]
  have : 0 ≤ 1 - E := by linarith
  positivity

/-- **Ernst's angle**: for turns between `0` and `π` the signal is largest exactly at
`cos θ = E`. -/
theorem ernstSignal_eq_iff {E : ℝ} (h0 : 0 ≤ E) (h1 : E < 1) (hθ : θ ∈ Icc 0 π) :
    ernstSignal E θ = √((1 - E) / (1 + E)) ↔ cos θ = E := by
  have hE : 0 < 1 - E := by linarith
  have hq : 0 ≤ (1 - E) / (1 + E) := div_nonneg hE.le (by linarith)
  have hsig : 0 ≤ ernstSignal E θ := by
    unfold ernstSignal periodicValue
    rw [one_mul]
    exact mul_nonneg (sin_nonneg_of_mem_Icc hθ) (div_nonneg hE.le (one_sub_mul_cos_pos h0 h1 θ).le)
  rw [eq_comm, sqrt_eq_iff_eq_sq hq hsig, ← sub_eq_zero, ernst_identity h0 h1, div_eq_zero_iff,
    mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  have h2 : (1 + E) * (1 - E * cos θ) ^ 2 ≠ 0 :=
    mul_ne_zero (by positivity) (pow_ne_zero _ (one_sub_mul_cos_pos h0 h1 θ).ne')
  simp [sub_eq_zero, h2, show (1 : ℝ) ≠ E by linarith]

end PhysicsMath.QuantumMechanics.MagneticResonance
