module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Cooling at a finite rate leaves something behind

One degree of freedom relaxes to its equilibrium value `x_eq(T) = e^{-Δ/T}` with the time
`τ(T) = τ₀ e^{E/T}`,

  `ẋ = -(x - x_eq(T)) / τ(T)`,

while the temperature falls linearly, `T = T₀ - r t`, from a state in equilibrium at `T₀`. The
solution is, as a function of the temperature,
`x(T) = x_eq(T) + ∫_T^{T₀} x_eq'(S) e^{-(Φ(S) - Φ(T)) / r} dS` with `Φ(T) = ∫₀ᵀ dS / τ(S)`. The
value left at `T = 0`, `x_r = ∫₀^{T₀} x_eq'(S) e^{-Φ(S)/r} dS`, is **positive for every cooling
rate `r > 0`**, increases with `r` and tends to `0` for `r → 0`: the system cannot reach the ground
state, and slower cooling leaves less. On heating at the same rate the curve is another one: it lies
strictly below the cooling curve (hysteresis).

For a two-level system one would take `x_eq = 1 / (1 + e^{Δ/T})`, which also increases from `0`;
it is not treated here. This is a model with a single relaxation time, not a theory of real
glasses.

## Physical assumptions (inputs that describe the system)
The rate equation above with an Arrhenius relaxation time and a linear cooling protocol.

## Main definitions
- `relaxationRate`, `equilibriumValue`, `integratedRate`
- `coolingCurve`, `residualValue`, `IsCoolingSolution`, `IsHeatingSolution`

## Main results
- `isCoolingSolution_coolingCurve`, `IsCoolingSolution.eq_coolingCurve`,
  `IsCoolingSolution.final_eq_residualValue`
- `residualValue_pos`, `strictMonoOn_residualValue`, `tendsto_residualValue`
- `IsHeatingSolution.lt_coolingCurve`: hysteresis

## References
- D. A. Huse, D. S. Fisher, *Residual Energies after Slow Cooling of Disordered Systems*,
  Phys. Rev. Lett. **57**, 2203 (1986)
-/

@[expose] public section

open MeasureTheory Set Filter intervalIntegral
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.GlassyDynamics

variable {Δ E τ₀ T₀ r T S t : ℝ} {x y : ℝ → ℝ}

/-- The relaxation rate `1/τ(T) = e^{-E/T} / τ₀`, and `0` at `T ≤ 0`. -/
noncomputable def relaxationRate (E τ₀ T : ℝ) : ℝ := expNegInvGlue (T / E) / τ₀

/-- The equilibrium value `e^{-Δ/T}`, and `0` at `T ≤ 0`. -/
noncomputable def equilibriumValue (Δ T : ℝ) : ℝ := expNegInvGlue (T / Δ)

/-- `Φ(T) = ∫₀ᵀ dS / τ(S)`. -/
noncomputable def integratedRate (E τ₀ T : ℝ) : ℝ := ∫ S in 0..T, relaxationRate E τ₀ S

private theorem glue_of_pos (hE : 0 < E) (hT : 0 < T) :
    expNegInvGlue (T / E) = Real.exp (-E / T) := by
  rw [expNegInvGlue, ite_eq_right (not_le.2 (div_pos hT hE)), inv_div, neg_div]

theorem relaxationRate_of_pos (hE : 0 < E) (hT : 0 < T) :
    relaxationRate E τ₀ T = Real.exp (-E / T) / τ₀ := by
  rw [relaxationRate, glue_of_pos hE hT]

theorem equilibriumValue_of_pos (hΔ : 0 < Δ) (hT : 0 < T) :
    equilibriumValue Δ T = Real.exp (-Δ / T) := glue_of_pos hΔ hT

@[simp]
theorem equilibriumValue_zero : equilibriumValue Δ 0 = 0 := by
  simp [equilibriumValue, expNegInvGlue.zero_of_nonpos]

theorem equilibriumValue_le_one (hΔ : 0 < Δ) : equilibriumValue Δ T ≤ 1 := by
  rcases le_or_gt T 0 with h | h
  · rw [equilibriumValue, expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h hΔ.le)]
    exact zero_le_one
  · rw [equilibriumValue_of_pos hΔ h, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hΔ.le) h.le

theorem contDiff_equilibriumValue (Δ : ℝ) : ContDiff ℝ 1 (equilibriumValue Δ) :=
  expNegInvGlue.contDiff.comp (contDiff_id.div_const Δ)

@[fun_prop]
theorem continuous_equilibriumValue : Continuous (equilibriumValue Δ) :=
  (contDiff_equilibriumValue Δ).continuous

@[fun_prop]
theorem continuous_deriv_equilibriumValue : Continuous (deriv (equilibriumValue Δ)) :=
  (contDiff_equilibriumValue Δ).continuous_deriv le_rfl

theorem hasDerivAt_equilibriumValue (T : ℝ) :
    HasDerivAt (equilibriumValue Δ) (deriv (equilibriumValue Δ) T) T :=
  ((contDiff_equilibriumValue Δ).differentiable one_ne_zero T).hasDerivAt

theorem deriv_equilibriumValue_pos (hΔ : 0 < Δ) (hT : 0 < T) :
    0 < deriv (equilibriumValue Δ) T := by
  have h : HasDerivAt (fun S => Real.exp (-Δ / S)) (Real.exp (-Δ / T) * (Δ / T ^ 2)) T := by
    have := ((hasDerivAt_inv hT.ne').const_mul (-Δ)).exp
    simp only [← div_eq_mul_inv] at this
    exact this.congr_deriv (by ring)
  have e : equilibriumValue Δ =ᶠ[𝓝 T] fun S => Real.exp (-Δ / S) := by
    filter_upwards [Ioi_mem_nhds hT] with S hS using equilibriumValue_of_pos hΔ hS
  rw [(h.congr_of_eventuallyEq e).deriv]
  exact mul_pos (Real.exp_pos _) (div_pos hΔ (pow_pos hT 2))

theorem deriv_equilibriumValue_nonneg (hΔ : 0 < Δ) (T : ℝ) : 0 ≤ deriv (equilibriumValue Δ) T :=
  Monotone.deriv_nonneg fun _ _ h => expNegInvGlue.monotone (div_le_div_of_nonneg_right h hΔ.le)

@[fun_prop]
theorem continuous_relaxationRate : Continuous (relaxationRate E τ₀) :=
  ((expNegInvGlue.contDiff (n := 0)).continuous.comp (continuous_id.div_const E)).div_const τ₀

theorem relaxationRate_nonneg (hτ₀ : 0 < τ₀) : 0 ≤ relaxationRate E τ₀ T :=
  div_nonneg (expNegInvGlue.nonneg _) hτ₀.le

theorem relaxationRate_pos (hE : 0 < E) (hτ₀ : 0 < τ₀) (hT : 0 < T) :
    0 < relaxationRate E τ₀ T :=
  div_pos (expNegInvGlue.pos_of_pos (div_pos hT hE)) hτ₀

theorem monotone_relaxationRate (hE : 0 < E) (hτ₀ : 0 < τ₀) :
    Monotone (relaxationRate E τ₀) := fun _ _ h =>
  div_le_div_of_nonneg_right (expNegInvGlue.monotone (div_le_div_of_nonneg_right h hE.le)) hτ₀.le

theorem hasDerivAt_integratedRate (T : ℝ) :
    HasDerivAt (integratedRate E τ₀) (relaxationRate E τ₀ T) T :=
  integral_hasDerivAt_right (continuous_relaxationRate.intervalIntegrable _ _)
    (continuous_relaxationRate.stronglyMeasurableAtFilter _ _)
    continuous_relaxationRate.continuousAt

@[fun_prop]
theorem continuous_integratedRate : Continuous (integratedRate E τ₀) :=
  continuous_iff_continuousAt.2 fun T => (hasDerivAt_integratedRate T).continuousAt

@[simp]
theorem integratedRate_zero : integratedRate E τ₀ 0 = 0 := integral_same

theorem strictMonoOn_integratedRate (hE : 0 < E) (hτ₀ : 0 < τ₀) :
    StrictMonoOn (integratedRate E τ₀) (Ici 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    continuous_integratedRate.continuousOn
    (fun T _ => (hasDerivAt_integratedRate T).hasDerivWithinAt) fun T hT => ?_
  rw [interior_Ici] at hT
  exact relaxationRate_pos hE hτ₀ hT

theorem integratedRate_pos (hE : 0 < E) (hτ₀ : 0 < τ₀) (hT : 0 < T) :
    0 < integratedRate E τ₀ T := by
  simpa using strictMonoOn_integratedRate hE hτ₀ self_mem_Ici hT.le hT

/-- **The value left at zero temperature** after cooling at the rate `r` from `T₀`:
`∫₀^{T₀} x_eq'(S) e^{-Φ(S)/r} dS`. -/
noncomputable def residualValue (Δ E τ₀ T₀ r : ℝ) : ℝ :=
  ∫ S in 0..T₀, deriv (equilibriumValue Δ) S * Real.exp (-integratedRate E τ₀ S / r)

/-- The value at the temperature `T` on the way down. -/
noncomputable def coolingCurve (Δ E τ₀ T₀ r T : ℝ) : ℝ :=
  equilibriumValue Δ T + ∫ S in T..T₀,
    deriv (equilibriumValue Δ) S * Real.exp (-(integratedRate E τ₀ S - integratedRate E τ₀ T) / r)

/-- **A cooling run**: in equilibrium at `T₀` at the time `0`, and `ẋ = -(x - x_eq(T))/τ(T)` with
`T = T₀ - r t` until `T = 0`. -/
structure IsCoolingSolution (Δ E τ₀ T₀ r : ℝ) (x : ℝ → ℝ) : Prop where
  /-- The system starts in equilibrium. -/
  initial : x 0 = equilibriumValue Δ T₀
  /-- The relaxation equation. -/
  hasDerivWithinAt : ∀ t ∈ Icc 0 (T₀ / r), HasDerivWithinAt x
    (-(relaxationRate E τ₀ (T₀ - r * t) * (x t - equilibriumValue Δ (T₀ - r * t))))
    (Icc 0 (T₀ / r)) t

/-- **A heating run** from `T = 0` with `T = r t` up to `T₀`, that starts with what the cooling run
at the same rate has left. -/
structure IsHeatingSolution (Δ E τ₀ T₀ r : ℝ) (y : ℝ → ℝ) : Prop where
  /-- It starts where the cooling ended. -/
  initial : y 0 = residualValue Δ E τ₀ T₀ r
  /-- The relaxation equation. -/
  hasDerivWithinAt : ∀ t ∈ Icc 0 (T₀ / r), HasDerivWithinAt y
    (-(relaxationRate E τ₀ (r * t) * (y t - equilibriumValue Δ (r * t))))
    (Icc 0 (T₀ / r)) t

theorem coolingCurve_zero : coolingCurve Δ E τ₀ T₀ r 0 = residualValue Δ E τ₀ T₀ r := by
  simp [coolingCurve, residualValue]

theorem coolingCurve_initial : coolingCurve Δ E τ₀ T₀ r T₀ = equilibriumValue Δ T₀ := by
  simp [coolingCurve]

theorem hasDerivAt_coolingCurve (T : ℝ) :
    HasDerivAt (coolingCurve Δ E τ₀ T₀ r)
      (relaxationRate E τ₀ T / r * (coolingCurve Δ E τ₀ T₀ r T - equilibriumValue Δ T)) T := by
  set g : ℝ → ℝ := fun S =>
    deriv (equilibriumValue Δ) S * Real.exp (-integratedRate E τ₀ S / r) with hg
  have hgc : Continuous g := by fun_prop
  have hsplit : ∀ S U, Real.exp (-(integratedRate E τ₀ S - integratedRate E τ₀ U) / r)
      = Real.exp (integratedRate E τ₀ U / r) * Real.exp (-integratedRate E τ₀ S / r) :=
    fun S U => by
    rw [← Real.exp_add]
    congr 1
    ring
  have e : ∀ U, coolingCurve Δ E τ₀ T₀ r U = equilibriumValue Δ U
      + Real.exp (integratedRate E τ₀ U / r) * ∫ S in U..T₀, g S := fun U => by
    rw [coolingCurve, ← intervalIntegral.integral_const_mul]
    congr 1
    refine integral_congr fun S _ => ?_
    simp only [hg, hsplit S U]
    ring
  have hI : HasDerivAt (fun U => ∫ S in U..T₀, g S) (-g T) T :=
    integral_hasDerivAt_left (hgc.intervalIntegrable _ _)
      (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt
  have h := (hasDerivAt_equilibriumValue (Δ := Δ) T).add
    ((((hasDerivAt_integratedRate (E := E) (τ₀ := τ₀) T).div_const r).exp).mul hI)
  have h' : HasDerivAt (coolingCurve Δ E τ₀ T₀ r) _ T := h.congr_of_eventuallyEq
    (Eventually.of_forall fun U => e U)
  refine h'.congr_deriv ?_
  have h1 : Real.exp (integratedRate E τ₀ T / r) * Real.exp (-integratedRate E τ₀ T / r) = 1 := by
    rw [← Real.exp_add, ← Real.exp_zero]
    congr 1
    ring
  rw [e T]
  simp only [hg]
  linear_combination (-deriv (equilibriumValue Δ) T) * h1

/-- The closed formula solves the cooling problem. -/
theorem isCoolingSolution_coolingCurve (hr : r ≠ 0) :
    IsCoolingSolution Δ E τ₀ T₀ r fun t => coolingCurve Δ E τ₀ T₀ r (T₀ - r * t) where
  initial := by simp [coolingCurve_initial]
  hasDerivWithinAt t _ := by
    have h1 : HasDerivAt (fun t => T₀ - r * t) (-r) t := by
      simpa using ((hasDerivAt_id t).const_mul r).const_sub T₀
    refine (((hasDerivAt_coolingCurve _).comp t h1).congr_deriv ?_).hasDerivWithinAt
    field_simp

/-- A solution of `u' = -κ u` with `κ ≥ 0` that starts at `0` stays there. -/
private theorem eq_zero_of_relaxation {u κ : ℝ → ℝ} {a : ℝ} (hκ : ∀ t, 0 ≤ κ t) (h0 : u 0 = 0)
    (hu : ∀ t ∈ Icc 0 a, HasDerivWithinAt u (-(κ t * u t)) (Icc 0 a) t) {t : ℝ}
    (ht : t ∈ Icc 0 a) : u t = 0 := by
  have hanti : AntitoneOn (fun t => u t ^ 2) (Icc 0 a) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => 2 * u t * (-(κ t * u t)))
      (convex_Icc 0 a)
      (fun s hs => ((hu s hs).continuousWithinAt).pow 2)
      (fun s hs => (((hu s (interior_subset hs)).pow 2).congr_deriv (by ring)).mono
        interior_subset) fun s _ => ?_
    nlinarith [mul_nonneg (hκ s) (sq_nonneg (u s))]
  have h := hanti (left_mem_Icc.2 (ht.1.trans ht.2)) ht ht.1
  simp only [h0] at h
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (h.trans_eq (zero_pow two_ne_zero))
    (sq_nonneg _))

/-- **Every cooling run is given by the formula.** -/
theorem IsCoolingSolution.eq_coolingCurve (h : IsCoolingSolution Δ E τ₀ T₀ r x) (hτ₀ : 0 < τ₀)
    (hr : r ≠ 0) (ht : t ∈ Icc 0 (T₀ / r)) : x t = coolingCurve Δ E τ₀ T₀ r (T₀ - r * t) := by
  have h' := isCoolingSolution_coolingCurve (Δ := Δ) (E := E) (τ₀ := τ₀) (T₀ := T₀) hr
  refine sub_eq_zero.1 (eq_zero_of_relaxation
    (u := fun t => x t - coolingCurve Δ E τ₀ T₀ r (T₀ - r * t))
    (κ := fun t => relaxationRate E τ₀ (T₀ - r * t)) (fun _ => relaxationRate_nonneg hτ₀)
    (by simp [h.initial, coolingCurve_initial])
    (fun s hs => ((h.hasDerivWithinAt s hs).sub (h'.hasDerivWithinAt s hs)).congr_deriv
      (by ring)) ht)

/-- At the end of the run, at `T = 0`, the value is `x_r`. -/
theorem IsCoolingSolution.final_eq_residualValue (h : IsCoolingSolution Δ E τ₀ T₀ r x)
    (hτ₀ : 0 < τ₀) (hT₀ : 0 ≤ T₀) (hr : 0 < r) : x (T₀ / r) = residualValue Δ E τ₀ T₀ r := by
  rw [h.eq_coolingCurve hτ₀ hr.ne' ⟨div_nonneg hT₀ hr.le, le_rfl⟩, mul_div_cancel₀ _ hr.ne',
    sub_self, coolingCurve_zero]

/-- **Something is always left**: `x_r > 0` for every cooling rate. -/
theorem residualValue_pos (hΔ : 0 < Δ) (hT₀ : 0 < T₀) : 0 < residualValue Δ E τ₀ T₀ r := by
  refine intervalIntegral_pos_of_pos_on (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun S hS => mul_pos (deriv_equilibriumValue_pos hΔ hS.1) (Real.exp_pos _)) hT₀

/-- **Slower cooling leaves less.** -/
theorem strictMonoOn_residualValue (hΔ : 0 < Δ) (hE : 0 < E) (hτ₀ : 0 < τ₀) (hT₀ : 0 < T₀) :
    StrictMonoOn (residualValue Δ E τ₀ T₀) (Ioi 0) := by
  intro r hr s _ hrs
  have hlt : ∀ S, 0 < S → Real.exp (-integratedRate E τ₀ S / r)
      < Real.exp (-integratedRate E τ₀ S / s) := fun S hS => by
    rw [Real.exp_lt_exp, neg_div, neg_div, neg_lt_neg_iff]
    exact div_lt_div_of_pos_left (integratedRate_pos hE hτ₀ hS) hr hrs
  have hle : ∀ S ∈ Ioc 0 T₀, deriv (equilibriumValue Δ) S
      * Real.exp (-integratedRate E τ₀ S / r)
      ≤ deriv (equilibriumValue Δ) S * Real.exp (-integratedRate E τ₀ S / s) := fun S hS =>
    mul_le_mul_of_nonneg_left (hlt S hS.1).le (deriv_equilibriumValue_nonneg hΔ S)
  exact integral_lt_integral_of_continuousOn_of_le_of_exists_lt hT₀
    (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop)) hle
    ⟨T₀, right_mem_Icc.2 hT₀.le,
      mul_lt_mul_of_pos_left (hlt T₀ hT₀) (deriv_equilibriumValue_pos hΔ hT₀)⟩

/-- **For infinitely slow cooling nothing is left.** -/
theorem tendsto_residualValue (hΔ : 0 < Δ) (hE : 0 < E) (hτ₀ : 0 < τ₀) (hT₀ : 0 ≤ T₀) :
    Tendsto (residualValue Δ E τ₀ T₀) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (residualValue Δ E τ₀ T₀) (𝓝[>] 0) (𝓝 (∫ _ in 0..T₀, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (deriv (equilibriumValue Δ))
      (Eventually.of_forall fun r => (Continuous.aestronglyMeasurable (by fun_prop))) ?_
      (continuous_deriv_equilibriumValue.intervalIntegrable _ _) ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      refine Eventually.of_forall fun S hS => ?_
      rw [uIoc_of_le hT₀] at hS
      rw [norm_mul, Real.norm_of_nonneg (deriv_equilibriumValue_nonneg hΔ S),
        Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_of_le_one_right (deriv_equilibriumValue_nonneg hΔ S) (Real.exp_le_one_iff.2 ?_)
      exact div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.2 (integratedRate_pos hE hτ₀ hS.1).le) (le_of_lt hr)
    · refine Eventually.of_forall fun S hS => ?_
      rw [uIoc_of_le hT₀] at hS
      have h : Tendsto (fun r => -integratedRate E τ₀ S / r) (𝓝[>] 0) atBot := by
        have h := tendsto_neg_atTop_atBot.comp ((tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop
          (integratedRate_pos (E := E) (τ₀ := τ₀) hE hτ₀ hS.1))
        exact h.congr fun r => by
          rw [Function.comp_apply, neg_div, div_eq_mul_inv]
      have h' := (Real.tendsto_exp_atBot.comp h).const_mul (deriv (equilibriumValue Δ) S)
      rwa [mul_zero] at h'
  simpa using h

/-- Above the equilibrium value on the way down. -/
theorem equilibriumValue_lt_coolingCurve (hΔ : 0 < Δ) (hT : 0 ≤ T) (hTT : T < T₀) :
    equilibriumValue Δ T < coolingCurve Δ E τ₀ T₀ r T := by
  refine lt_add_of_pos_right _ (intervalIntegral_pos_of_pos_on
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun S hS => ?_) hTT)
  exact mul_pos (deriv_equilibriumValue_pos hΔ (hT.trans_lt hS.1)) (Real.exp_pos _)

/-- The heating problem has a solution. -/
theorem exists_isHeatingSolution (Δ E τ₀ T₀ : ℝ) (hr : r ≠ 0) :
    ∃ y, IsHeatingSolution Δ E τ₀ T₀ r y := by
  set g : ℝ → ℝ := fun t => relaxationRate E τ₀ (r * t) * equilibriumValue Δ (r * t)
    * Real.exp (integratedRate E τ₀ (r * t) / r) with hg
  have hgc : Continuous g := by
    rw [hg]
    fun_prop
  refine ⟨fun t => Real.exp (-(integratedRate E τ₀ (r * t) / r))
    * (residualValue Δ E τ₀ T₀ r + ∫ s in 0..t, g s), by simp, fun t _ => ?_⟩
  have h1 : HasDerivAt (fun t => integratedRate E τ₀ (r * t) / r)
      (relaxationRate E τ₀ (r * t)) t := by
    have h := ((hasDerivAt_integratedRate (E := E) (τ₀ := τ₀) (r * t)).comp t
      ((hasDerivAt_id t).const_mul r)).div_const r
    exact h.congr_deriv (by field_simp)
  have h2 : HasDerivAt (fun t => ∫ s in 0..t, g s) (g t) t :=
    integral_hasDerivAt_right (hgc.intervalIntegrable _ _)
      (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt
  refine ((h1.neg.exp.mul (h2.const_add _)).congr_deriv ?_).hasDerivWithinAt
  have h3 : Real.exp (-(integratedRate E τ₀ (r * t) / r))
      * Real.exp (integratedRate E τ₀ (r * t) / r) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  simp only [hg, Pi.neg_apply]
  linear_combination (relaxationRate E τ₀ (r * t) * equilibriumValue Δ (r * t)) * h3

/-- **Hysteresis**: on heating at the same rate the value lies strictly below the one on cooling,
at every temperature `r t` in `(0, T₀]`. -/
theorem IsHeatingSolution.lt_coolingCurve (h : IsHeatingSolution Δ E τ₀ T₀ r y) (hΔ : 0 < Δ)
    (hE : 0 < E) (hτ₀ : 0 < τ₀) (hr : 0 < r) (ht : t ∈ Ioc 0 (T₀ / r)) :
    y t < coolingCurve Δ E τ₀ T₀ r (r * t) := by
  set W : ℝ → ℝ := fun t => Real.exp (integratedRate E τ₀ (r * t) / r)
    * (y t - coolingCurve Δ E τ₀ T₀ r (r * t)) with hW
  have hd : ∀ s ∈ Icc 0 (T₀ / r), HasDerivWithinAt W
      (-(2 * Real.exp (integratedRate E τ₀ (r * s) / r) * relaxationRate E τ₀ (r * s)
        * (coolingCurve Δ E τ₀ T₀ r (r * s) - equilibriumValue Δ (r * s))))
      (Icc 0 (T₀ / r)) s := by
    intro s hs
    have h0 : HasDerivAt (fun s => r * s) r s := by simpa using (hasDerivAt_id s).const_mul r
    have h1 : HasDerivAt (fun s => Real.exp (integratedRate E τ₀ (r * s) / r))
        (Real.exp (integratedRate E τ₀ (r * s) / r) * relaxationRate E τ₀ (r * s)) s := by
      have h := (((hasDerivAt_integratedRate (E := E) (τ₀ := τ₀) (r * s)).comp s h0).div_const
        r).exp
      exact h.congr_deriv (by simp only [Function.comp_apply]; field_simp)
    have h2 := (hasDerivAt_coolingCurve (Δ := Δ) (E := E) (τ₀ := τ₀) (T₀ := T₀) (r := r)
      (r * s)).comp s h0
    refine (h1.hasDerivWithinAt.mul ((h.hasDerivWithinAt s hs).sub
      h2.hasDerivWithinAt)).congr_deriv ?_
    simp only [Pi.sub_apply, Function.comp_apply]
    field_simp
    ring
  have hanti : StrictAntiOn W (Icc 0 (T₀ / r)) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 _)
      (fun s hs => (hd s hs).continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).mono interior_subset) fun s hs => ?_
    rw [interior_Icc] at hs
    have hrs : 0 < r * s := mul_pos hr hs.1
    have hlt : r * s < T₀ := by
      rw [mul_comm]
      exact (lt_div_iff₀ hr).1 hs.2
    exact neg_neg_of_pos (mul_pos (mul_pos (mul_pos two_pos (Real.exp_pos _))
      (relaxationRate_pos hE hτ₀ hrs))
      (sub_pos.2 (equilibriumValue_lt_coolingCurve hΔ hrs.le hlt)))
  have hlt := hanti (left_mem_Icc.2 (ht.1.le.trans ht.2)) (Ioc_subset_Icc_self ht) ht.1
  have h0 : W 0 = 0 := by simp [hW, h.initial, coolingCurve_zero]
  rw [h0] at hlt
  exact sub_neg.1 (neg_of_mul_neg_right hlt (Real.exp_pos _).le)

end PhysicsMath.StatisticalMechanics.GlassyDynamics
