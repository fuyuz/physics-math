module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import PhysicsMath.StatisticalMechanics.GlassyDynamics.Cooling.Residual

/-!
# The glass transition of the laboratory depends on the cooling rate

The system of `Residual.lean` falls out of equilibrium where the time that is left is no longer
enough to relax: at the temperature `T_g(r)` with `∫₀^{T_g} dT / (r τ(T)) = 1`. It exists for every
rate `r > 0`, it is unique, and for slow cooling `T_g(r) · ln (1/r) → E`: the slower one cools, the
lower is the temperature at which the glass forms. What is left at `T = 0` is essentially the
equilibrium value there,

  `ln x_r / ln r → Δ / E` for `r → 0`

(Huse and Fisher): a power law of the cooling rate, with the ratio of the two activation energies.

## Physical assumptions (inputs that describe the system)
As in `Residual.lean`.

## Main definitions
- `freezingTemperature E τ₀ r`

## Main results
- `integral_freezingTemperature`, `eq_freezingTemperature`
- `tendsto_freezingTemperature_mul_log`: `T_g ln (1/r) → E`
- `tendsto_log_residualValue_div_log`: `ln x_r / ln r → Δ/E`

## References
- D. A. Huse, D. S. Fisher, *Residual Energies after Slow Cooling of Disordered Systems*,
  Phys. Rev. Lett. **57**, 2203 (1986)
-/

@[expose] public section

open MeasureTheory Set Filter intervalIntegral
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.GlassyDynamics

variable {Δ E τ₀ T₀ r T : ℝ}

/-- **The freezing temperature** `T_g(r)`: the temperature `T ≥ 0` with `Φ(T) = r`, that is,
`∫₀ᵀ dS / (r τ(S)) = 1`. -/
noncomputable def freezingTemperature (E τ₀ r : ℝ) : ℝ :=
  Function.invFunOn (integratedRate E τ₀) (Ici 0) r

private theorem exists_integratedRate_eq (hE : 0 < E) (hτ₀ : 0 < τ₀) (hr : 0 ≤ r) :
    ∃ T ∈ Ici (0 : ℝ), integratedRate E τ₀ T = r := by
  -- the integral grows without bound
  have hκ := relaxationRate_pos hE hτ₀ one_pos
  set b : ℝ := 1 + r / relaxationRate E τ₀ 1 with hb
  have hb1 : 1 ≤ b := le_add_of_nonneg_right (div_nonneg hr hκ.le)
  have hrb : r ≤ integratedRate E τ₀ b := by
    have h : ∫ _ in (1 : ℝ)..b, relaxationRate E τ₀ 1 = r := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hb, add_sub_cancel_left,
        div_mul_cancel₀ _ hκ.ne']
    calc r = ∫ _ in (1 : ℝ)..b, relaxationRate E τ₀ 1 := h.symm
      _ ≤ ∫ S in (1 : ℝ)..b, relaxationRate E τ₀ S :=
          integral_mono_on hb1 intervalIntegrable_const
            (continuous_relaxationRate.intervalIntegrable _ _)
            fun S hS => monotone_relaxationRate hE hτ₀ hS.1
      _ ≤ integratedRate E τ₀ b := by
          have h := integral_add_adjacent_intervals
            ((continuous_relaxationRate (E := E) (τ₀ := τ₀)).intervalIntegrable
              (μ := volume) 0 1)
            (continuous_relaxationRate.intervalIntegrable 1 b)
          rw [integratedRate, ← h]
          exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg zero_le_one
            fun _ _ => relaxationRate_nonneg hτ₀)
  obtain ⟨T, hT, h⟩ := intermediate_value_Icc (zero_le_one.trans hb1)
    (continuous_integratedRate (E := E) (τ₀ := τ₀)).continuousOn
    ⟨integratedRate_zero.le.trans hr, hrb⟩
  exact ⟨T, hT.1, h⟩

private theorem freezingTemperature_spec (hE : 0 < E) (hτ₀ : 0 < τ₀) (hr : 0 ≤ r) :
    0 ≤ freezingTemperature E τ₀ r
      ∧ integratedRate E τ₀ (freezingTemperature E τ₀ r) = r :=
  Function.invFunOn_pos (exists_integratedRate_eq hE hτ₀ hr)

theorem freezingTemperature_pos (hE : 0 < E) (hτ₀ : 0 < τ₀) (hr : 0 < r) :
    0 < freezingTemperature E τ₀ r := by
  obtain ⟨h0, h⟩ := freezingTemperature_spec hE hτ₀ hr.le
  refine h0.lt_of_ne fun h' => ?_
  rw [← h', integratedRate_zero] at h
  exact hr.ne h

/-- **The defining equation** `∫₀^{T_g} dT / (r τ(T)) = 1`. -/
theorem integral_freezingTemperature (hE : 0 < E) (hτ₀ : 0 < τ₀) (hr : 0 < r) :
    ∫ T in 0..freezingTemperature E τ₀ r, relaxationRate E τ₀ T / r = 1 := by
  rw [intervalIntegral.integral_div, ← integratedRate,
    (freezingTemperature_spec hE hτ₀ hr.le).2, div_self hr.ne']

/-- It is the only solution. -/
theorem eq_freezingTemperature (hE : 0 < E) (hτ₀ : 0 < τ₀) (hr : 0 < r) (hT : 0 ≤ T)
    (h : ∫ S in 0..T, relaxationRate E τ₀ S / r = 1) : T = freezingTemperature E τ₀ r := by
  rw [intervalIntegral.integral_div, ← integratedRate, div_eq_one_iff_eq hr.ne'] at h
  obtain ⟨h0, h'⟩ := freezingTemperature_spec hE hτ₀ hr.le
  exact (strictMonoOn_integratedRate hE hτ₀).injOn hT h0 (h.trans h'.symm)

/-- For slow cooling the freezing temperature goes to zero. -/
theorem tendsto_freezingTemperature (hE : 0 < E) (hτ₀ : 0 < τ₀) :
    Tendsto (freezingTemperature E τ₀) (𝓝[>] 0) (𝓝[>] 0) := by
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < freezingTemperature E τ₀ r := by
    filter_upwards [self_mem_nhdsWithin] with r hr using freezingTemperature_pos hE hτ₀ hr
  refine tendsto_nhdsWithin_iff.2 ⟨?_, hev⟩
  refine tendsto_order.2 ⟨fun a ha => hev.mono fun r hr => ha.trans hr, fun a ha => ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (Iio_mem_nhds (integratedRate_pos hE hτ₀ ha))] with r hr hra
  obtain ⟨h0, h⟩ := freezingTemperature_spec hE hτ₀ (le_of_lt hr)
  refine ((strictMonoOn_integratedRate hE hτ₀).lt_iff_lt h0 ha.le).1 ?_
  rwa [h]

/-- The integral from `0` to `b` is at least the length times the value at the lower end. -/
private theorem mul_le_integratedRate (hE : 0 < E) (hτ₀ : 0 < τ₀) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) : (b - a) * relaxationRate E τ₀ a ≤ integratedRate E τ₀ b := by
  have h : ∫ _ in a..b, relaxationRate E τ₀ a ≤ ∫ S in a..b, relaxationRate E τ₀ S :=
    integral_mono_on hab intervalIntegrable_const
      (continuous_relaxationRate.intervalIntegrable _ _)
      fun S hS => monotone_relaxationRate hE hτ₀ hS.1
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  rw [integratedRate, ← integral_add_adjacent_intervals (b := a)
    (continuous_relaxationRate.intervalIntegrable _ _)
    (continuous_relaxationRate.intervalIntegrable _ _)]
  exact h.trans (le_add_of_nonneg_left
    (intervalIntegral.integral_nonneg ha fun _ _ => relaxationRate_nonneg hτ₀))

private theorem integratedRate_le_mul (hE : 0 < E) (hτ₀ : 0 < τ₀) (hT : 0 ≤ T) :
    integratedRate E τ₀ T ≤ T * relaxationRate E τ₀ T := by
  have h : ∫ S in 0..T, relaxationRate E τ₀ S ≤ ∫ _ in 0..T, relaxationRate E τ₀ T :=
    integral_mono_on hT (continuous_relaxationRate.intervalIntegrable _ _)
      intervalIntegrable_const fun S hS => monotone_relaxationRate hE hτ₀ hS.2
  rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h

private theorem tendsto_mul_log_div (c : ℝ) (hc : c ≠ 0) :
    Tendsto (fun T => T * Real.log (c * T)) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun T => T * Real.log c + T * Real.log T) (𝓝[>] 0)
      (𝓝 (0 * Real.log c + 0 * Real.log 0)) :=
    ((continuous_id.mul continuous_const).add Real.continuous_mul_log).tendsto 0
      |>.mono_left nhdsWithin_le_nhds
  rw [zero_mul, zero_mul, add_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  rw [Real.log_mul hc (ne_of_gt hT), mul_add]

/-- **The freezing temperature falls logarithmically with the cooling rate**:
`T_g(r) ln (1/r) → E`. -/
theorem tendsto_freezingTemperature_mul_log (hE : 0 < E) (hτ₀ : 0 < τ₀) :
    Tendsto (fun r => freezingTemperature E τ₀ r * Real.log r⁻¹) (𝓝[>] 0) (𝓝 E) := by
  have hTg := tendsto_freezingTemperature hE hτ₀
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · -- `r ≤ T κ(T)`
    have h := (tendsto_mul_log_div τ₀⁻¹ (inv_ne_zero hτ₀.ne')).comp hTg
    filter_upwards [self_mem_nhdsWithin, h.eventually_lt_const (sub_pos.2 hc)] with r hr h1
    have hT := freezingTemperature_pos hE hτ₀ hr
    set T := freezingTemperature E τ₀ r with hTdef
    simp only [Function.comp_apply, ← hTdef] at h1
    have h2 : r ≤ (τ₀⁻¹ * T) * Real.exp (-E / T) := by
      have h := integratedRate_le_mul hE hτ₀ hT.le
      rw [hTdef, (freezingTemperature_spec hE hτ₀ (le_of_lt hr)).2, ← hTdef,
        relaxationRate_of_pos hE hT] at h
      exact h.trans_eq (by ring)
    have h3 := Real.log_le_log hr h2
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 hT.le
    rw [mul_add, mul_div_cancel₀ _ hT.ne'] at h4
    rw [Real.log_inv]
    linarith
  · -- `r ≥ (1 - a) T κ(a T)`
    set a : ℝ := 2 * E / (E + c) with ha
    have hc0 : 0 < c := hE.trans hc
    have ha0 : 0 < a := by positivity
    have ha1 : a < 1 := by
      rw [ha, div_lt_one (by positivity)]
      linarith
    have hEa : E / a < c := by
      rw [ha, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have h := (tendsto_mul_log_div ((1 - a) / τ₀) (div_ne_zero (sub_pos.2 ha1).ne' hτ₀.ne')).comp
      hTg
    have hgap : -(c - E / a) < (0 : ℝ) := neg_neg_of_pos (sub_pos.2 hEa)
    filter_upwards [self_mem_nhdsWithin, h.eventually_const_lt hgap] with r hr h1
    have hT := freezingTemperature_pos hE hτ₀ hr
    set T := freezingTemperature E τ₀ r with hTdef
    simp only [Function.comp_apply, ← hTdef] at h1
    have haT : 0 < a * T := mul_pos ha0 hT
    have h2 : ((1 - a) / τ₀ * T) * Real.exp (-E / (a * T)) ≤ r := by
      have h := mul_le_integratedRate hE hτ₀ haT.le (mul_le_of_le_one_left hT.le ha1.le)
      rw [hTdef, (freezingTemperature_spec hE hτ₀ (le_of_lt hr)).2, ← hTdef,
        relaxationRate_of_pos hE haT] at h
      exact le_of_eq_of_le (by ring) h
    have h1a : 0 < (1 - a) / τ₀ * T := mul_pos (div_pos (sub_pos.2 ha1) hτ₀) hT
    have h3 := Real.log_le_log (mul_pos h1a (Real.exp_pos _)) h2
    rw [Real.log_mul h1a.ne' (Real.exp_pos _).ne', Real.log_exp] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 hT.le
    have e : T * (-E / (a * T)) = -(E / a) := by field_simp
    rw [mul_add, e] at h4
    rw [Real.log_inv]
    linarith

/-- At least the equilibrium value at `T_g` is left, up to a factor `e`. -/
private theorem exp_mul_le_residualValue (hΔ : 0 < Δ) (hE : 0 < E) (hτ₀ : 0 < τ₀) (hr : 0 < r)
    (hT : freezingTemperature E τ₀ r ≤ T₀) :
    Real.exp (-1) * equilibriumValue Δ (freezingTemperature E τ₀ r)
      ≤ residualValue Δ E τ₀ T₀ r := by
  obtain ⟨h0, h⟩ := freezingTemperature_spec hE hτ₀ hr.le
  set T := freezingTemperature E τ₀ r with hTdef
  have hc : Continuous fun S =>
      deriv (equilibriumValue Δ) S * Real.exp (-integratedRate E τ₀ S / r) := by fun_prop
  have h1 : ∫ S in 0..T, deriv (equilibriumValue Δ) S * Real.exp (-1)
      = Real.exp (-1) * equilibriumValue Δ T := by
    rw [intervalIntegral.integral_mul_const, integral_deriv_eq_sub
      (fun S _ => (hasDerivAt_equilibriumValue S).differentiableAt)
      (continuous_deriv_equilibriumValue.intervalIntegrable _ _), equilibriumValue_zero, sub_zero,
      mul_comm]
  rw [← h1, residualValue, ← integral_add_adjacent_intervals (b := T)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  refine le_add_of_le_of_nonneg (integral_mono_on h0
    (Continuous.intervalIntegrable (by fun_prop) _ _) (hc.intervalIntegrable _ _) fun S hS => ?_)
    (intervalIntegral.integral_nonneg hT fun S _ =>
      mul_nonneg (deriv_equilibriumValue_nonneg hΔ S) (Real.exp_pos _).le)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (deriv_equilibriumValue_nonneg hΔ S)
  rw [neg_div, neg_le_neg_iff, div_le_one hr, ← h]
  exact (strictMonoOn_integratedRate hE hτ₀).monotoneOn hS.1 h0 hS.2

/-- At most the equilibrium value at any temperature `b`, plus what has not relaxed there. -/
private theorem residualValue_le (hΔ : 0 < Δ) (hE : 0 < E) (hτ₀ : 0 < τ₀) (hr : 0 < r) {b : ℝ}
    (hb : 0 ≤ b) (hbT : b ≤ T₀) :
    residualValue Δ E τ₀ T₀ r
      ≤ equilibriumValue Δ b + Real.exp (-integratedRate E τ₀ b / r) := by
  have hc : Continuous fun S =>
      deriv (equilibriumValue Δ) S * Real.exp (-integratedRate E τ₀ S / r) := by fun_prop
  have hint : ∀ c d : ℝ, ∫ S in c..d, deriv (equilibriumValue Δ) S
      = equilibriumValue Δ d - equilibriumValue Δ c := fun c d =>
    integral_deriv_eq_sub (fun S _ => (hasDerivAt_equilibriumValue S).differentiableAt)
      (continuous_deriv_equilibriumValue.intervalIntegrable _ _)
  rw [residualValue, ← integral_add_adjacent_intervals (b := b)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  refine add_le_add ?_ ?_
  · have h : ∫ S in 0..b, deriv (equilibriumValue Δ) S * Real.exp (-integratedRate E τ₀ S / r)
        ≤ ∫ S in 0..b, deriv (equilibriumValue Δ) S := by
      refine integral_mono_on hb (hc.intervalIntegrable _ _)
        (continuous_deriv_equilibriumValue.intervalIntegrable _ _) fun S hS => ?_
      refine mul_le_of_le_one_right (deriv_equilibriumValue_nonneg hΔ S) (Real.exp_le_one_iff.2 ?_)
      refine div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ?_) hr.le
      simpa using (strictMonoOn_integratedRate hE hτ₀).monotoneOn self_mem_Ici hS.1 hS.1
    rwa [hint, equilibriumValue_zero, sub_zero] at h
  · have h : ∫ S in b..T₀, deriv (equilibriumValue Δ) S * Real.exp (-integratedRate E τ₀ S / r)
        ≤ ∫ S in b..T₀, deriv (equilibriumValue Δ) S * Real.exp (-integratedRate E τ₀ b / r) := by
      refine integral_mono_on hbT (hc.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun S hS => ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (deriv_equilibriumValue_nonneg hΔ S)
      refine div_le_div_of_nonneg_right (neg_le_neg ?_) hr.le
      exact (strictMonoOn_integratedRate hE hτ₀).monotoneOn hb (hb.trans hS.1) hS.1
    rw [intervalIntegral.integral_mul_const, hint] at h
    refine h.trans (mul_le_of_le_one_left (Real.exp_pos _).le ?_)
    have h0 : 0 ≤ equilibriumValue Δ b := expNegInvGlue.nonneg _
    linarith [equilibriumValue_le_one (T := T₀) hΔ]

/-- Somewhat above the freezing temperature, at `(1 + δ) T_g`, what has not relaxed yet is smaller
than the equilibrium value there, for slow cooling. -/
private theorem eventually_unrelaxed_le (hΔ : 0 < Δ) (hE : 0 < E) (hτ₀ : 0 < τ₀) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      Real.exp (-integratedRate E τ₀ ((1 + δ) * freezingTemperature E τ₀ r) / r)
        ≤ equilibriumValue Δ ((1 + δ) * freezingTemperature E τ₀ r) := by
  set κ : ℝ := E * (δ / 2) / (1 + δ / 2) with hκ
  have hκ0 : 0 < κ := by positivity
  -- the exponential beats the linear function of `1 / T_g`
  have hbeat : ∀ᶠ r in 𝓝[>] (0 : ℝ), Δ * (freezingTemperature E τ₀ r)⁻¹
      ≤ δ / 2 * Real.exp (κ * (freezingTemperature E τ₀ r)⁻¹) := by
    have h : ∀ᶠ u in atTop, Δ * u ≤ δ / 2 * Real.exp (κ * u) := by
      have h := (tendsto_exp_mul_div_rpow_atTop 1 κ hκ0).eventually_ge_atTop (2 * Δ / δ)
      filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with u h1 hu
      rw [Real.rpow_one, le_div_iff₀ hu, div_mul_eq_mul_div, div_le_iff₀ hδ] at h1
      linarith
    exact (tendsto_inv_nhdsGT_zero.comp (tendsto_freezingTemperature hE hτ₀)).eventually h
  filter_upwards [self_mem_nhdsWithin, hbeat] with r hr h1
  have hT := freezingTemperature_pos hE hτ₀ hr
  set T := freezingTemperature E τ₀ r with hTdef
  set b := (1 + δ) * T with hbdef
  have hb0 : 0 < b := mul_pos (by positivity) hT
  set m := (1 + δ / 2) * T with hm
  have hm0 : 0 < m := mul_pos (by positivity) hT
  have hmb : m ≤ b := by
    rw [hm, hbdef]
    exact mul_le_mul_of_nonneg_right (by linarith) hT.le
  have hlow := mul_le_integratedRate hE hτ₀ hm0.le hmb
  have hup : r ≤ T * relaxationRate E τ₀ T := by
    have h := integratedRate_le_mul hE hτ₀ hT.le
    rwa [hTdef, (freezingTemperature_spec hE hτ₀ (le_of_lt hr)).2, ← hTdef] at h
  have hratio : δ / 2 * Real.exp (κ * T⁻¹) ≤ integratedRate E τ₀ b / r := by
    rw [le_div_iff₀ hr]
    refine le_trans ?_ hlow
    have e : relaxationRate E τ₀ m = relaxationRate E τ₀ T * Real.exp (κ * T⁻¹) := by
      rw [relaxationRate_of_pos hE hm0, relaxationRate_of_pos hE hT, div_mul_eq_mul_div,
        ← Real.exp_add]
      congr 2
      rw [hm, hκ]
      field_simp
      ring
    have e' : b - m = δ / 2 * T := by
      rw [hbdef, hm]
      ring
    rw [e, e']
    have h := mul_le_mul_of_nonneg_left hup
      (mul_nonneg (div_nonneg hδ.le zero_le_two) (Real.exp_pos (κ * T⁻¹)).le)
    exact h.trans_eq (by ring)
  rw [equilibriumValue_of_pos hΔ hb0, Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
  refine le_trans ?_ (h1.trans hratio)
  rw [← div_eq_mul_inv]
  refine div_le_div_of_nonneg_left hΔ.le hT ?_
  rw [hbdef]
  exact le_mul_of_one_le_left hT.le (by linarith)

/-- `T_g ln x_r → -Δ`. -/
private theorem tendsto_freezingTemperature_mul_log_residualValue (hΔ : 0 < Δ) (hE : 0 < E)
    (hτ₀ : 0 < τ₀) (hT₀ : 0 < T₀) :
    Tendsto (fun r => freezingTemperature E τ₀ r * Real.log (residualValue Δ E τ₀ T₀ r))
      (𝓝[>] 0) (𝓝 (-Δ)) := by
  have hTg := tendsto_freezingTemperature hE hτ₀
  have hTg0 : Tendsto (freezingTemperature E τ₀) (𝓝[>] 0) (𝓝 0) :=
    hTg.mono_right nhdsWithin_le_nhds
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · filter_upwards [self_mem_nhdsWithin, hTg0.eventually_lt_const hT₀,
      hTg0.eventually_lt_const (show (0 : ℝ) < -Δ - c by linarith)] with r hr h1 h2
    have hT := freezingTemperature_pos hE hτ₀ hr
    set T := freezingTemperature E τ₀ r with hTdef
    have h := Real.log_le_log (mul_pos (Real.exp_pos _)
      (by rw [equilibriumValue_of_pos hΔ hT]; exact Real.exp_pos _))
      (exp_mul_le_residualValue (T₀ := T₀) hΔ hE hτ₀ hr h1.le)
    rw [← hTdef, equilibriumValue_of_pos hΔ hT, ← Real.exp_add, Real.log_exp] at h
    have h3 := mul_le_mul_of_nonneg_left h hT.le
    rw [mul_add, mul_div_cancel₀ _ hT.ne'] at h3
    linarith
  · -- compare with the temperature `(1 + δ) T_g`
    set δ : ℝ := (c + Δ) / (2 * Δ) with hδ
    set δ' : ℝ := min δ 1 with hδ'
    have hδ0 : 0 < δ' := lt_min (div_pos (by linarith) (by positivity)) one_pos
    have hδc : -Δ / (1 + δ') < c := by
      have h1 : δ' * (2 * Δ) ≤ c + Δ := (le_div_iff₀ (by positivity)).1 (min_le_left δ 1)
      have h2 := mul_le_mul_of_nonneg_right hc.le hδ0.le
      rw [div_lt_iff₀ (by positivity)]
      linarith [mul_pos hδ0 hΔ]
    have hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), (1 + δ') * freezingTemperature E τ₀ r ≤ T₀ := by
      have h := hTg0.const_mul (1 + δ')
      rw [mul_zero] at h
      exact h.eventually_le_const hT₀
    have hlast : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        freezingTemperature E τ₀ r * Real.log 2 < c - -Δ / (1 + δ') := by
      have h := hTg0.mul_const (Real.log 2)
      rw [zero_mul] at h
      exact h.eventually_lt_const (sub_pos.2 hδc)
    filter_upwards [self_mem_nhdsWithin, eventually_unrelaxed_le hΔ hE hτ₀ hδ0, hb, hlast]
      with r hr hrel h2 h3
    have hT := freezingTemperature_pos hE hτ₀ hr
    set T := freezingTemperature E τ₀ r with hTdef
    set b := (1 + δ') * T with hbdef
    have hb0 : 0 < b := mul_pos (by positivity) hT
    have hx : residualValue Δ E τ₀ T₀ r ≤ 2 * equilibriumValue Δ b := by
      rw [two_mul]
      exact (residualValue_le hΔ hE hτ₀ hr hb0.le h2).trans (add_le_add le_rfl hrel)
    have h := Real.log_le_log (residualValue_pos hΔ hT₀) hx
    rw [equilibriumValue_of_pos hΔ hb0, Real.log_mul two_ne_zero (Real.exp_pos _).ne',
      Real.log_exp] at h
    have h4 := mul_le_mul_of_nonneg_left h hT.le
    have e : T * (-Δ / b) = -Δ / (1 + δ') := by
      rw [hbdef]
      field_simp
    rw [mul_add, e] at h4
    linarith

/-- **The residual value is a power of the cooling rate**: `ln x_r / ln r → Δ/E`. -/
theorem tendsto_log_residualValue_div_log (hΔ : 0 < Δ) (hE : 0 < E) (hτ₀ : 0 < τ₀)
    (hT₀ : 0 < T₀) :
    Tendsto (fun r => Real.log (residualValue Δ E τ₀ T₀ r) / Real.log r) (𝓝[>] 0)
      (𝓝 (Δ / E)) := by
  have h := (tendsto_freezingTemperature_mul_log_residualValue hΔ hE hτ₀ hT₀).div
    (tendsto_freezingTemperature_mul_log hE hτ₀).neg (neg_ne_zero.2 hE.ne')
  rw [neg_div_neg_eq] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hT := (freezingTemperature_pos hE hτ₀ hr).ne'
  rw [Pi.div_apply, Real.log_inv, mul_neg, neg_neg, mul_div_mul_left _ _ hT]

end PhysicsMath.StatisticalMechanics.GlassyDynamics
