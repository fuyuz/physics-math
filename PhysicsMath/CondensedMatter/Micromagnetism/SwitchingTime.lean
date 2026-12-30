module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The mean time of thermal reversal

For Brown's equation with the diffusion constant `D` and the energy `V(z)`, the mean time `τ(z)`
to reach the equator `z = 0` from `z ∈ [-1, 0]` obeys the backward equation

  `D e^{U} ∂_z((1 - z²) e^{-U} ∂_z τ) = -1`,  `U = V/T`,

with `τ(0) = 0` and no current through `z = -1`. Its solution is

  `τ(z) = D⁻¹ ∫_z^0 e^{U(y)} (1 - y²)⁻¹ ∫_{-1}^y e^{-U}`.

The asymptotics for a high barrier, the law of Arrhenius, is in `ArrheniusLaw.lean`.

## Physical assumptions
Brown's equation (see `ThermalReversal.lean`), from which the backward equation follows, is an
input that describes the model; that `τ` is the mean of the first passage time of the diffusion
is not derived here.

Not covered: the relaxation rate of the distribution (which counts both directions of the passage
and the probability of returning from the equator).

## Main definitions
- `IsPassageTime D U τ`, `passageTime D U z`

## Main results
- `isPassageTime_passageTime`, `IsPassageTime.eq_passageTime`

## References
- W. F. Brown, *Thermal Fluctuations of a Single-Domain Particle*, Phys. Rev. **130**, 1677 (1963)
-/

@[expose] public section

open Real MeasureTheory Set Filter intervalIntegral
open scoped Topology

namespace PhysicsMath.CondensedMatter.Micromagnetism

/-- A solution of the backward equation for the mean time to reach `z = 0`. -/
structure IsPassageTime (D : ℝ) (U τ : ℝ → ℝ) : Prop where
  /-- The time is continuous on `[-1, 0]`. -/
  continuousOn : ContinuousOn τ (Icc (-1) 0)
  /-- The time is differentiable inside. -/
  differentiableAt : ∀ z ∈ Ioo (-1 : ℝ) 0, DifferentiableAt ℝ τ z
  /-- The backward equation `((1 - z²) e^{-U} τ')' = -e^{-U}/D`. -/
  equation : ∀ z ∈ Ioo (-1 : ℝ) 0,
    HasDerivAt (fun y => (1 - y ^ 2) * exp (-U y) * deriv τ y) (-exp (-U z) / D) z
  /-- The time vanishes at the target. -/
  eq_zero : τ 0 = 0
  /-- No current through the pole. -/
  reflecting : Tendsto (fun z => (1 - z ^ 2) * deriv τ z) (𝓝[>] (-1)) (𝓝 0)

/-- The integrand `e^{U(y)} (1 - y²)⁻¹ ∫_{-1}^y e^{-U}`. -/
noncomputable def passageIntegrand (U : ℝ → ℝ) (y : ℝ) : ℝ :=
  exp (U y) * (∫ x in (-1 : ℝ)..y, exp (-U x)) / (1 - y ^ 2)

/-- `D⁻¹ ∫_z^0 e^{U(y)} (1 - y²)⁻¹ ∫_{-1}^y e^{-U}`. -/
noncomputable def passageTime (D : ℝ) (U : ℝ → ℝ) (z : ℝ) : ℝ :=
  D⁻¹ * ∫ y in z..0, passageIntegrand U y

variable {D : ℝ} {U τ : ℝ → ℝ}

private theorem continuous_weight (hU : Continuous U) : Continuous fun x => exp (-U x) := by
  fun_prop

private theorem continuous_inner (hU : Continuous U) :
    Continuous fun y => ∫ x in (-1 : ℝ)..y, exp (-U x) :=
  intervalIntegral.continuous_primitive
    (fun _ _ => (continuous_weight hU).intervalIntegrable _ _) _

theorem one_sub_sq_pos_of_mem {y : ℝ} (hy : y ∈ Ioc (-1 : ℝ) 0) : 0 < 1 - y ^ 2 := by
  have h1 : 0 < (1 - y) * (1 + y) := mul_pos (by linarith [hy.2]) (by linarith [hy.1])
  linear_combination h1

private theorem continuousAt_passageIntegrand (hU : Continuous U) {y : ℝ}
    (hy : y ∈ Ioc (-1 : ℝ) 0) : ContinuousAt (passageIntegrand U) y :=
  ((hU.rexp.continuousAt.mul (continuous_inner hU).continuousAt).div
    (by fun_prop) (one_sub_sq_pos_of_mem hy).ne')

/-- The integrand is bounded up to the pole. -/
theorem intervalIntegrable_passageIntegrand (hU : Continuous U) :
    IntervalIntegrable (passageIntegrand U) volume (-1) 0 := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    hU.continuousOn
  have hb : ∀ x ∈ Icc (-1 : ℝ) 0, exp (-U x) ≤ exp C ∧ exp (U x) ≤ exp C := fun x hx => by
    have h := abs_le.1 (hC x hx)
    exact ⟨exp_le_exp.2 (by linarith [h.1]), exp_le_exp.2 h.2⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  have hm : Measurable (passageIntegrand U) :=
    (hU.rexp.measurable.mul (continuous_inner hU).measurable).div (by fun_prop)
  refine (integrableOn_const (C := exp C * exp C) (by simp)).mono' hm.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun y hy => ?_))
  have h1 := one_sub_sq_pos_of_mem hy
  have hi0 : 0 ≤ ∫ x in (-1 : ℝ)..y, exp (-U x) :=
    intervalIntegral.integral_nonneg hy.1.le fun _ _ => (exp_pos _).le
  have hi1 : ∫ x in (-1 : ℝ)..y, exp (-U x) ≤ (y + 1) * exp C := by
    have h := intervalIntegral.integral_mono_on (g := fun _ => exp C) (μ := volume) hy.1.le
      ((continuous_weight hU).intervalIntegrable _ _) intervalIntegrable_const
      fun x hx => (hb x ⟨hx.1, hx.2.trans hy.2⟩).1
    rwa [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add] at h
  rw [passageIntegrand, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (mul_nonneg (exp_pos _).le hi0) h1.le), div_le_iff₀ h1]
  have h2 : y + 1 ≤ 1 - y ^ 2 := by
    have : 0 ≤ (1 + y) * (-y) := mul_nonneg (by linarith [hy.1]) (by linarith [hy.2])
    linear_combination this
  calc exp (U y) * ∫ x in (-1 : ℝ)..y, exp (-U x)
      ≤ exp C * ((1 - y ^ 2) * exp C) :=
        mul_le_mul (hb y ⟨hy.1.le, hy.2⟩).2
          (hi1.trans (mul_le_mul_of_nonneg_right h2 (exp_pos _).le)) hi0 (exp_pos _).le
    _ = exp C * exp C * (1 - y ^ 2) := by ring

private theorem hasDerivAt_passageTime (hU : Continuous U) (D : ℝ) {z : ℝ}
    (hz : z ∈ Ioo (-1 : ℝ) 0) :
    HasDerivAt (passageTime D U) (D⁻¹ * -passageIntegrand U z) z := by
  have hsub : uIcc z 0 ⊆ uIcc (-1 : ℝ) 0 := by
    rw [uIcc_of_le hz.2.le, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    exact Icc_subset_Icc_left hz.1.le
  have hc : ContinuousOn (passageIntegrand U) (Ioo (-1) 0) := fun y hy =>
    (continuousAt_passageIntegrand hU ⟨hy.1, hy.2.le⟩).continuousWithinAt
  exact (integral_hasDerivAt_left ((intervalIntegrable_passageIntegrand hU).mono_set hsub)
    (hc.stronglyMeasurableAtFilter isOpen_Ioo z hz)
    (continuousAt_passageIntegrand hU ⟨hz.1, hz.2.le⟩)).const_mul D⁻¹

private theorem flux_passageTime (hU : Continuous U) (D : ℝ) {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 0) :
    (1 - z ^ 2) * exp (-U z) * deriv (passageTime D U) z
      = -D⁻¹ * ∫ x in (-1 : ℝ)..z, exp (-U x) := by
  have h := (one_sub_sq_pos_of_mem ⟨hz.1, hz.2.le⟩).ne'
  rw [(hasDerivAt_passageTime hU D hz).deriv, passageIntegrand, exp_neg]
  have := (exp_pos (U z)).ne'
  field_simp

/-- **The explicit solution of the backward equation.** -/
theorem isPassageTime_passageTime (hU : Continuous U) (D : ℝ) :
    IsPassageTime D U (passageTime D U) where
  continuousOn := by
    have h := continuousOn_primitive_interval_left (a := (-1 : ℝ)) (b := 0)
      (μ := volume) (f := passageIntegrand U)
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at h
    have h2 : IntegrableOn (passageIntegrand U) (uIcc (-1) 0) := by
      rw [← intervalIntegrable_iff']
      exact intervalIntegrable_passageIntegrand hU
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at h2
    exact (h h2).const_smul D⁻¹
  differentiableAt _ hz := (hasDerivAt_passageTime hU D hz).differentiableAt
  equation z hz := by
    have h : HasDerivAt (fun y => -D⁻¹ * ∫ x in (-1 : ℝ)..y, exp (-U x))
        (-D⁻¹ * exp (-U z)) z :=
      ((continuous_weight hU).integral_hasStrictDerivAt _ _).hasDerivAt.const_mul _
    refine (h.congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy using flux_passageTime hU D hy
  eq_zero := by rw [passageTime, intervalIntegral.integral_same, mul_zero]
  reflecting := by
    have h : Tendsto (fun z => exp (U z) * (-D⁻¹ * ∫ x in (-1 : ℝ)..z, exp (-U x)))
        (𝓝[>] (-1)) (𝓝 (exp (U (-1)) * (-D⁻¹ * ∫ x in (-1 : ℝ)..(-1), exp (-U x)))) :=
      (hU.rexp.mul (continuous_const.mul (continuous_inner hU))).continuousAt.continuousWithinAt
    rw [intervalIntegral.integral_same, mul_zero, mul_zero] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 0)] with z hz
    rw [← flux_passageTime hU D hz, exp_neg]
    have := (exp_pos (U z)).ne'
    field_simp

/-- **Uniqueness**: every solution of the backward equation is the explicit one. -/
theorem IsPassageTime.eq_passageTime (h : IsPassageTime D U τ) (hU : Continuous U) {z : ℝ}
    (hz : z ∈ Icc (-1 : ℝ) 0) : τ z = passageTime D U z := by
  have h0 := isPassageTime_passageTime hU D
  set g : ℝ → ℝ := fun y => (1 - y ^ 2) * exp (-U y) * deriv τ y
    - (1 - y ^ 2) * exp (-U y) * deriv (passageTime D U) y with hg
  have hgd : ∀ y ∈ Ioo (-1 : ℝ) 0, HasDerivAt g 0 y := fun y hy =>
    ((h.equation y hy).sub (h0.equation y hy)).congr_deriv (sub_self _)
  have hglim : Tendsto g (𝓝[>] (-1)) (𝓝 0) := by
    have hw : Tendsto (fun y => exp (-U y)) (𝓝[>] (-1)) (𝓝 (exp (-U (-1)))) :=
      (continuous_weight hU).continuousAt.continuousWithinAt
    have h1 := (hw.mul h.reflecting).sub (hw.mul h0.reflecting)
    rw [sub_self] at h1
    refine h1.congr fun y => ?_
    simp only [hg]
    ring
  have hg0 : ∀ y ∈ Ioo (-1 : ℝ) 0, g y = 0 := by
    intro y hy
    have hconst : ∀ x ∈ Ioo (-1 : ℝ) 0, g x = g y := fun x hx =>
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun w hw => (hgd w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => (hgd w hw).deriv) hx hy
    have h1 : Tendsto g (𝓝[>] (-1)) (𝓝 (g y)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 0)] with x hx using
        (hconst x hx).symm
    exact tendsto_nhds_unique h1 hglim
  have hd : ∀ y ∈ Ioo (-1 : ℝ) 0, HasDerivAt (fun y => τ y - passageTime D U y) 0 y := by
    intro y hy
    have h1 := hg0 y hy
    simp only [hg] at h1
    rw [← mul_sub] at h1
    have h2 : (1 - y ^ 2) * exp (-U y) ≠ 0 :=
      mul_ne_zero (one_sub_sq_pos_of_mem ⟨hy.1, hy.2.le⟩).ne' (exp_pos _).ne'
    have h3 := (mul_eq_zero.1 h1).resolve_left h2
    exact ((h.differentiableAt y hy).hasDerivAt.sub
      (h0.differentiableAt y hy).hasDerivAt).congr_deriv h3
  have hc : ContinuousOn (fun y => τ y - passageTime D U y) (Icc (-1) 0) :=
    h.continuousOn.sub h0.continuousOn
  have key : ∀ y ∈ Ioo (-1 : ℝ) 0, τ y - passageTime D U y = 0 := by
    intro y hy
    have h1 := constant_of_has_deriv_right_zero (a := y) (b := 0)
      (f := fun y => τ y - passageTime D U y) (hc.mono (Icc_subset_Icc_left hy.1.le))
    have h2 : (fun y => τ y - passageTime D U y) 0 = 0 := by
      simp only [h.eq_zero, h0.eq_zero, sub_zero]
    by_cases hy0 : y = 0
    · rw [hy0]
      exact h2
    -- the difference is constant on `[y, 0]`
    have h3 := h1 (fun x hx => ?_) 0 (right_mem_Icc.2 hy.2.le)
    · exact h3.symm.trans h2
    · exact (hd x ⟨hy.1.trans_le hx.1, hx.2⟩).hasDerivWithinAt
  have hcl : EqOn (fun y => τ y - passageTime D U y) (fun _ => 0) (Icc (-1) 0) :=
    EqOn.of_subset_closure (s := Ioo (-1) 0) key hc continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 0)])
  exact sub_eq_zero.1 (hcl hz)

end PhysicsMath.CondensedMatter.Micromagnetism
