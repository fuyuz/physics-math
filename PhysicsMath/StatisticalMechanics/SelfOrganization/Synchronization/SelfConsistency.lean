module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhysicsMath.Mathematics.PoissonKernelIntegral

/-!
# Infinitely many oscillators: the self-consistent order parameter

In Kuramoto's treatment of the limit `N → ∞` the natural frequencies have a density `g`, and one
looks for a stationary state with an order parameter `r > 0`, seen in the frame that turns with the
mean frequency. With `a = K r`, an oscillator with `|ω| ≤ a` is locked at the phase
`arcsin (ω/a)`, and one with `|ω| > a` drifts and is distributed with the density
`√(ω² - a²) / (2π |ω - a sin θ|)`, inversely proportional to its speed. The order parameter of this
state is `a h(a)` with `h(a) = ∫_{-π/2}^{π/2} cos² θ g(a sin θ) dθ`, so the state is
self-consistent if `1 = K h(K r)`.

## Physical assumptions
None. The stationary state above is a definition (`meanPhasor`): that the oscillators of a large
finite system approach it is **not** proven, nor is its stability.

## Main definitions
- `driftDensity`, `meanPhasor`, `lockingIntegral g`

## Main results
- `integral_driftDensity`, `meanPhasor_of_lt`
- `integral_smul_meanPhasor`: the order parameter of the stationary state is `a h(a)`
- `exists_selfConsistent`: for `K > 2/(π g 0)` there is a solution with `0 < r ≤ 1`
- `not_selfConsistent_of_lt`: for unimodal `g` there is none for `K < 2/(π g 0)`
- `exists_selfConsistent_iff`: for strictly unimodal `g` one exists exactly for `K > 2/(π g 0)`

## References
- Y. Kuramoto, *Self-entrainment of a population of coupled non-linear oscillators*, Lecture Notes
  in Physics **39**, 420 (1975)
- S. H. Strogatz, *From Kuramoto to Crawford*, Physica D **143**, 1 (2000)
-/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

open Mathematics

variable {g : ℝ → ℝ} {a ω K r : ℝ}

/-! ### The stationary state -/

/-- The invariant density of the drifting phase `θ' = ω - a sin θ`, for `|a| < |ω|`. -/
noncomputable def driftDensity (a ω θ : ℝ) : ℝ := √(ω ^ 2 - a ^ 2) / (2 * π * |ω - a * sin θ|)

/-- The mean of `e^{iθ}` of an oscillator with frequency `ω` in the stationary state: locked at
`arcsin (ω/a)` if `|ω| ≤ a`, else averaged over the drift density. -/
noncomputable def meanPhasor (a ω : ℝ) : ℂ :=
  if |ω| ≤ a then Complex.exp (arcsin (ω / a) * Complex.I)
  else ∫ θ in (0 : ℝ)..2 * π, driftDensity a ω θ • Complex.exp (θ * Complex.I)

private theorem drift_ne_zero (h : |a| < |ω|) (θ : ℝ) : ω - a * sin θ ≠ 0 := by
  intro h0
  rw [sub_eq_zero] at h0
  rw [h0, abs_mul] at h
  exact h.not_ge (mul_le_of_le_one_right (abs_nonneg a) (abs_sin_le_one θ))

private theorem abs_drift (h : |a| < |ω|) (θ : ℝ) :
    |ω - a * sin θ| = Real.sign ω * (ω - a * sin θ) := by
  have h1 : |a * sin θ| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg a) (abs_sin_le_one θ)
  have h2 := abs_le.mp h1
  rcases lt_trichotomy ω 0 with h3 | h3 | h3
  · rw [abs_of_neg h3] at h
    rw [Real.sign_of_neg h3, neg_one_mul, abs_of_neg (by linarith [h2.1])]
  · rw [h3, abs_zero] at h
    exact absurd h (abs_nonneg a).not_gt
  · rw [abs_of_pos h3] at h
    rw [Real.sign_of_pos h3, one_mul, abs_of_pos (by linarith [h2.2])]

private theorem integral_one_div_drift (h : |a| < |ω|) :
    ∫ θ in (0 : ℝ)..2 * π, 1 / |ω - a * sin θ| = 2 * π / √(ω ^ 2 - a ^ 2) := by
  rcases lt_trichotomy ω 0 with h3 | h3 | h3
  · have h1 : ∀ θ, |ω - a * sin θ| = -ω - -a * sin θ := fun θ => by
      rw [abs_drift h, Real.sign_of_neg h3]
      ring
    rw [abs_of_neg h3, ← abs_neg] at h
    simp only [h1]
    rw [integral_one_div_sub_mul_sin h, neg_sq, neg_sq]
  · rw [h3, abs_zero] at h
    exact absurd h (abs_nonneg a).not_gt
  · have h1 : ∀ θ, |ω - a * sin θ| = ω - a * sin θ := fun θ => by
      rw [abs_drift h, Real.sign_of_pos h3, one_mul]
    rw [abs_of_pos h3] at h
    simp only [h1]
    exact integral_one_div_sub_mul_sin h

/-- The drift density is normalized. -/
theorem integral_driftDensity (h : |a| < |ω|) :
    ∫ θ in (0 : ℝ)..2 * π, driftDensity a ω θ = 1 := by
  have hd : 0 < ω ^ 2 - a ^ 2 := sub_pos.mpr (sq_lt_sq.mpr h)
  have h1 : ∀ θ, driftDensity a ω θ = √(ω ^ 2 - a ^ 2) / (2 * π) * (1 / |ω - a * sin θ|) :=
    fun θ => by rw [driftDensity, div_mul_div_comm, mul_one]
  simp only [h1]
  rw [intervalIntegral.integral_const_mul, integral_one_div_drift h]
  have := (sqrt_pos.mpr hd).ne'
  field_simp

private theorem continuous_driftDensity (h : |a| < |ω|) : Continuous (driftDensity a ω) :=
  continuous_const.div (continuous_const.mul
    (continuous_const.sub (continuous_const.mul continuous_sin)).abs) fun θ =>
    mul_ne_zero two_pi_pos.ne' (abs_ne_zero.mpr (drift_ne_zero h θ))

private theorem integral_driftDensity_mul_cos (h : |a| < |ω|) :
    ∫ θ in (0 : ℝ)..2 * π, driftDensity a ω θ * cos θ = 0 := by
  rcases eq_or_ne a 0 with ha | ha
  · have h1 : ∀ θ, driftDensity a ω θ * cos θ
        = √(ω ^ 2 - a ^ 2) / (2 * π * |ω|) * cos θ := fun θ => by
      rw [driftDensity, ha, zero_mul, sub_zero]
    simp only [h1]
    rw [intervalIntegral.integral_const_mul, integral_cos, sin_two_pi, sin_zero, sub_self,
      mul_zero]
  set F : ℝ → ℝ := fun θ =>
    -(√(ω ^ 2 - a ^ 2) / (2 * π) * (Real.sign ω / a)) * log (ω - a * sin θ) with hF
  have hd : ∀ θ, HasDerivAt F (driftDensity a ω θ * cos θ) θ := fun θ => by
    have h1 := (((hasDerivAt_sin θ).const_mul a).const_sub ω).log (drift_ne_zero h θ)
    refine (h1.const_mul _).congr_deriv ?_
    have h2 := drift_ne_zero h θ
    have h3 : Real.sign ω ≠ 0 := fun h0 => by
      rw [Real.sign_eq_zero_iff] at h0
      rw [h0, abs_zero] at h
      exact absurd h (abs_nonneg a).not_gt
    have h4 : Real.sign ω * Real.sign ω = 1 := by
      rcases Real.sign_apply_eq_of_ne_zero ω (mt Real.sign_eq_zero_iff.mpr h3) with h5 | h5 <;>
        rw [h5] <;> norm_num
    rw [driftDensity, abs_drift h]
    field_simp
    linear_combination (√(ω ^ 2 - a ^ 2) * cos θ) * h4
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
    (((continuous_driftDensity h).mul continuous_cos).intervalIntegrable _ _), hF]
  simp only [sin_two_pi, sin_zero, sub_self]

private theorem integral_driftDensity_mul_sin (ha : 0 < a) (h : a < |ω|) :
    ∫ θ in (0 : ℝ)..2 * π, driftDensity a ω θ * sin θ
      = (ω - Real.sign ω * √(ω ^ 2 - a ^ 2)) / a := by
  have h' : |a| < |ω| := by rwa [abs_of_pos ha]
  have hω : ω ≠ 0 := abs_pos.mp (ha.trans h)
  have h4 : Real.sign ω * Real.sign ω = 1 := by
    rcases Real.sign_apply_eq_of_ne_zero ω hω with h5 | h5 <;> rw [h5] <;> norm_num
  have h1 : ∀ θ, driftDensity a ω θ * sin θ
      = ω / a * driftDensity a ω θ - Real.sign ω * √(ω ^ 2 - a ^ 2) / (2 * π * a) := fun θ => by
    have h2 := drift_ne_zero h' θ
    have h3 : Real.sign ω ≠ 0 := mt Real.sign_eq_zero_iff.mp hω
    rw [driftDensity, abs_drift h']
    field_simp
    linear_combination (√(ω ^ 2 - a ^ 2) * (ω - a * sin θ)) * h4
  simp only [h1]
  rw [intervalIntegral.integral_sub
    (((continuous_driftDensity h').const_mul _).intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_driftDensity h',
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

/-- The mean phase factor of a drifting oscillator. -/
theorem meanPhasor_of_lt (ha : 0 < a) (h : a < |ω|) :
    meanPhasor a ω = ((ω - Real.sign ω * √(ω ^ 2 - a ^ 2)) / a : ℝ) * Complex.I := by
  have h' : |a| < |ω| := by rwa [abs_of_pos ha]
  have hc := continuous_driftDensity h'
  have hint : IntervalIntegrable (fun θ => driftDensity a ω θ • Complex.exp (θ * Complex.I))
      volume 0 (2 * π) := (hc.smul (by fun_prop)).intervalIntegrable _ _
  rw [meanPhasor, ite_eq_right_of_eq_false _ _ (eq_false h.not_ge)]
  refine Complex.ext ?_ ?_
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint]
    simp only [Complex.reCLM_apply, Complex.smul_re, Complex.exp_ofReal_mul_I_re, smul_eq_mul,
      Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    exact integral_driftDensity_mul_cos h'
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint]
    simp only [Complex.imCLM_apply, Complex.smul_im, Complex.exp_ofReal_mul_I_im, smul_eq_mul,
      Complex.mul_I_im, Complex.ofReal_re]
    exact integral_driftDensity_mul_sin ha h

/-! ### The order parameter of the stationary state -/

/-- `h(a) = ∫_{-π/2}^{π/2} cos² θ g(a sin θ) dθ`: the order parameter of the locked oscillators,
divided by `a`. -/
noncomputable def lockingIntegral (g : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ θ in -(π / 2)..π / 2, cos θ ^ 2 * g (a * sin θ)

private theorem integral_sqrt_mul (hg : Continuous g) (ha : 0 < a) :
    ∫ ω in -a..a, g ω * √(1 - (ω / a) ^ 2) = a * lockingIntegral g a := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := -(π / 2)) (b := π / 2)
    (f := fun θ => a * sin θ) (f' := fun θ => a * cos θ)
    (g := fun ω => g ω * √(1 - (ω / a) ^ 2))
    (fun θ _ => (hasDerivAt_sin θ).const_mul a) (by fun_prop) (hg.mul (by fun_prop))
  simp only [sin_neg, sin_pi_div_two, mul_neg, mul_one, Function.comp_apply] at h
  rw [← h, lockingIntegral, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [uIcc_of_le (by linarith [pi_pos])] at hθ
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc hθ
  rw [mul_div_cancel_left₀ _ ha.ne', ← cos_sq', sqrt_sq hc]
  ring

/-- **The order parameter of the stationary state** is `a h(a)` for an even density of
frequencies; in particular it is real. -/
theorem integral_smul_meanPhasor (hg : Continuous g) (hgi : Integrable g)
    (heven : ∀ ω, g (-ω) = g ω) (ha : 0 < a) :
    ∫ ω, g ω • meanPhasor a ω = (a * lockingIntegral g a : ℝ) := by
  set m : ℝ → ℂ := fun ω => (√(1 - (ω / a) ^ 2) : ℝ)
    + ((if |ω| ≤ a then ω / a else (ω - Real.sign ω * √(ω ^ 2 - a ^ 2)) / a : ℝ) : ℂ)
      * Complex.I with hm
  have hsq : ∀ ω, a < |ω| → √(1 - (ω / a) ^ 2) = 0 := fun ω h => by
    refine sqrt_eq_zero_of_nonpos (sub_nonpos.mpr ?_)
    rw [div_pow, one_le_div (by positivity)]
    exact sq_le_sq.mpr (by rw [abs_of_pos ha]; exact h.le)
  have heq : ∀ ω, meanPhasor a ω = m ω := fun ω => by
    by_cases h : |ω| ≤ a
    · have h1 : |ω / a| ≤ 1 := by rwa [abs_div, abs_of_pos ha, div_le_one ha]
      rw [meanPhasor, ite_eq_left h, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, cos_arcsin, sin_arcsin (abs_le.mp h1).1 (abs_le.mp h1).2]
      simp only [hm, ite_eq_left h]
    · rw [meanPhasor_of_lt ha (not_le.mp h), hm]
      simp only [ite_eq_right h, hsq ω (not_le.mp h), Complex.ofReal_zero, zero_add]
  have hbound : ∀ ω, ‖m ω‖ ≤ 1 := fun ω => by
    rw [← heq]
    by_cases h : |ω| ≤ a
    · rw [meanPhasor, ite_eq_left h, Complex.norm_exp_ofReal_mul_I]
    have h' : |a| < |ω| := by
      rw [abs_of_pos ha]
      exact not_le.mp h
    rw [meanPhasor, ite_eq_right h]
    refine (intervalIntegral.norm_integral_le_integral_norm two_pi_pos.le).trans_eq ?_
    rw [← integral_driftDensity h']
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have h0 : 0 ≤ driftDensity a ω θ := div_nonneg (sqrt_nonneg _)
      (mul_nonneg two_pi_pos.le (abs_nonneg _))
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg h0]
  have hsign : Measurable Real.sign := by
    have h : Real.sign = fun x : ℝ => if x < 0 then (-1 : ℝ) else if 0 < x then 1 else 0 := rfl
    rw [h]
    exact Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  have hmm : Measurable m := by
    refine (Complex.measurable_ofReal.comp (by fun_prop)).add
      ((Complex.measurable_ofReal.comp ?_).mul_const _)
    exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      (measurable_id.div_const a)
      ((measurable_id.sub (hsign.mul (by fun_prop))).div_const a)
  have hint : Integrable fun ω => g ω • m ω := by
    refine hgi.norm.mono' (hg.aestronglyMeasurable.smul hmm.aestronglyMeasurable)
      (Eventually.of_forall fun ω => ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hbound ω)
  simp only [heq]
  refine Complex.ext ?_ ?_
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint, Complex.ofReal_re]
    have h1 : ∀ ω, Complex.reCLM (g ω • m ω)
        = (Ioc (-a) a).indicator (fun ω => g ω * √(1 - (ω / a) ^ 2)) ω := fun ω => by
      simp only [Complex.reCLM_apply, Complex.smul_re, smul_eq_mul, hm, Complex.add_re,
        Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
      by_cases h : ω ∈ Ioc (-a) a
      · rw [indicator_of_mem h]
      rw [indicator_of_notMem h]
      rcases lt_or_ge a |ω| with h' | h'
      · rw [hsq ω h', mul_zero]
      have h'' := abs_le.mp h'
      have : ω = -a := le_antisymm (not_lt.mp fun h2 => h ⟨h2, h''.2⟩) h''.1
      rw [this, neg_div, div_self ha.ne', neg_sq, one_pow, sub_self, sqrt_zero, mul_zero]
    simp only [h1]
    rw [integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by linarith), integral_sqrt_mul hg ha]
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint, Complex.ofReal_im]
    have h1 : ∀ ω, Complex.imCLM (g (-ω) • m (-ω)) = -Complex.imCLM (g ω • m ω) := fun ω => by
      simp only [Complex.imCLM_apply, Complex.smul_im, smul_eq_mul, hm, Complex.add_im,
        Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add, heven, abs_neg,
        Real.sign_neg, neg_sq, ← mul_neg]
      congr 1
      split_ifs <;> ring
    have h2 := integral_neg_eq_self (fun ω => Complex.imCLM (g ω • m ω)) volume
    simp only [h1, integral_neg] at h2
    linarith

/-! ### The self-consistency equation -/

theorem lockingIntegral_zero (g : ℝ → ℝ) : lockingIntegral g 0 = π / 2 * g 0 := by
  have h : ∫ θ in -(π / 2)..π / 2, cos θ ^ 2 = π / 2 := by
    rw [integral_cos_sq, cos_neg, cos_pi_div_two]
    ring
  simp only [lockingIntegral, zero_mul]
  rw [intervalIntegral.integral_mul_const, h]

theorem continuous_lockingIntegral (hg : Continuous g) : Continuous (lockingIntegral g) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun a θ => cos θ ^ 2 * g (a * sin θ)) (by
      simp only [Function.uncurry_def]
      fun_prop) _ _

theorem lockingIntegral_nonneg (h0 : ∀ ω, 0 ≤ g ω) (a : ℝ) : 0 ≤ lockingIntegral g a :=
  intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun _ _ =>
    mul_nonneg (sq_nonneg _) (h0 _)

/-- A density of frequencies bounds the locked part: `a h(a) ≤ 1`. -/
theorem mul_lockingIntegral_le (hg : Continuous g) (hgi : Integrable g) (h0 : ∀ ω, 0 ≤ g ω)
    (h1 : ∫ ω, g ω = 1) (ha : 0 < a) : a * lockingIntegral g a ≤ 1 := by
  rw [← integral_sqrt_mul hg ha, ← h1, intervalIntegral.integral_of_le (by linarith)]
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun ω =>
    mul_nonneg (h0 ω) (sqrt_nonneg _)) hgi.integrableOn (Eventually.of_forall fun ω => ?_))
    (setIntegral_le_integral hgi (Eventually.of_forall h0))
  refine mul_le_of_le_one_right (h0 ω) (sqrt_le_one.mpr ?_)
  linarith [sq_nonneg (ω / a)]

/-- **Above the critical coupling** `2/(π g 0)` there is a self-consistent state with `r > 0`. -/
theorem exists_selfConsistent (hg : Continuous g) (hgi : Integrable g) (h0 : ∀ ω, 0 ≤ g ω)
    (h1 : ∫ ω, g ω = 1) (hg0 : 0 < g 0) (hK : 2 / (π * g 0) < K) :
    ∃ r, 0 < r ∧ r ≤ 1 ∧ 1 = K * lockingIntegral g (K * r) := by
  have hK0 : 0 < K := lt_trans (by positivity) hK
  have h2 : 1 < K * lockingIntegral g 0 := by
    rw [lockingIntegral_zero]
    rw [div_lt_iff₀ (by positivity)] at hK
    linarith
  have h3 : K * lockingIntegral g (2 * K) < 1 := by
    have := mul_lockingIntegral_le hg hgi h0 h1 (a := 2 * K) (by positivity)
    linarith
  obtain ⟨x, hx, hx1⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 2 * K by positivity)
    ((continuous_lockingIntegral hg).const_mul K).continuousOn ⟨h3.le, h2.le⟩
  have hx0 : 0 < x := lt_of_le_of_ne hx.1 fun h => by
    rw [← h] at hx1
    exact h2.ne' hx1
  refine ⟨x / K, div_pos hx0 hK0, ?_, by rw [mul_div_cancel₀ _ hK0.ne']; exact hx1.symm⟩
  rw [div_le_one hK0]
  have := mul_lockingIntegral_le hg hgi h0 h1 hx0
  have h4 := congrArg (x * ·) hx1
  simp only [mul_one] at h4
  nlinarith [mul_le_mul_of_nonneg_left this hK0.le]

/-- For a unimodal density `h(a) ≤ h(0)`. -/
theorem lockingIntegral_le_zero (hg : Continuous g) (heven : ∀ ω, g (-ω) = g ω)
    (hm : AntitoneOn g (Ici 0)) (a : ℝ) : lockingIntegral g a ≤ lockingIntegral g 0 := by
  refine intervalIntegral.integral_mono_on (by linarith [pi_pos])
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h : g (a * sin θ) = g |a * sin θ| := by
    rcases abs_cases (a * sin θ) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    rw [heven]
  rw [zero_mul, h]
  exact hm self_mem_Ici (abs_nonneg _) (abs_nonneg _)

/-- **Below the critical coupling** a unimodal density has no state with `r > 0`. -/
theorem not_selfConsistent_of_lt (hg : Continuous g) (h0 : ∀ ω, 0 ≤ g ω)
    (heven : ∀ ω, g (-ω) = g ω) (hm : AntitoneOn g (Ici 0)) (hg0 : 0 < g 0)
    (hK : K < 2 / (π * g 0)) : 1 ≠ K * lockingIntegral g (K * r) := by
  intro h
  have h1 := lockingIntegral_le_zero hg heven hm (K * r)
  rw [lockingIntegral_zero] at h1
  rcases le_or_gt K 0 with hK0 | hK0
  · have := mul_nonpos_of_nonpos_of_nonneg hK0 (lockingIntegral_nonneg h0 (K * r))
    linarith
  rw [lt_div_iff₀ (by positivity)] at hK
  have := mul_le_mul_of_nonneg_left h1 hK0.le
  nlinarith

private theorem lockingIntegral_lt_zero (hg : Continuous g) (heven : ∀ ω, g (-ω) = g ω)
    (hm : StrictAntiOn g (Ici 0)) (ha : a ≠ 0) : lockingIntegral g a < lockingIntegral g 0 := by
  have h : ∀ θ, g (a * sin θ) = g |a * sin θ| := fun θ => by
    rcases abs_cases (a * sin θ) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    rw [heven]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by linarith [pi_pos]) (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop)) (fun θ _ => ?_)
    ⟨π / 4, ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [zero_mul, h]
    exact hm.antitoneOn self_mem_Ici (abs_nonneg _) (abs_nonneg _)
  · have hs : sin (π / 4) ≠ 0 :=
      (sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])).ne'
    have hc : cos (π / 4) ≠ 0 :=
      (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).ne'
    refine mul_lt_mul_of_pos_left ?_ (sq_pos_of_ne_zero hc)
    rw [zero_mul, h]
    have := abs_pos.mpr (mul_ne_zero ha hs)
    exact hm self_mem_Ici this.le this

/-- **The critical coupling** `K_c = 2/(π g 0)`: for a strictly unimodal density a self-consistent
state with `r > 0` exists exactly if `K > K_c`. -/
theorem exists_selfConsistent_iff (hg : Continuous g) (hgi : Integrable g) (h0 : ∀ ω, 0 ≤ g ω)
    (h1 : ∫ ω, g ω = 1) (heven : ∀ ω, g (-ω) = g ω) (hm : StrictAntiOn g (Ici 0)) :
    (∃ r, 0 < r ∧ 1 = K * lockingIntegral g (K * r)) ↔ 2 / (π * g 0) < K := by
  have hg0 : 0 < g 0 :=
    (h0 1).trans_lt (hm self_mem_Ici (mem_Ici.mpr zero_le_one) one_pos)
  constructor
  · rintro ⟨r, hr, h⟩
    by_contra hK
    rw [not_lt, le_div_iff₀ (by positivity)] at hK
    rcases le_or_gt K 0 with hK0 | hK0
    · have := mul_nonpos_of_nonpos_of_nonneg hK0 (lockingIntegral_nonneg h0 (K * r))
      linarith
    have h2 := mul_lt_mul_of_pos_left
      (lockingIntegral_lt_zero hg heven hm (mul_pos hK0 hr).ne') hK0
    rw [lockingIntegral_zero] at h2
    nlinarith
  · intro hK
    obtain ⟨r, hr, _, h⟩ := exists_selfConsistent hg hgi h0 h1 hg0 hK
    exact ⟨r, hr, h⟩

end PhysicsMath.StatisticalMechanics.SelfOrganization
