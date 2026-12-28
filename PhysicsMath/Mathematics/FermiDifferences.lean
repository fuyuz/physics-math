module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import PhysicsMath.Mathematics.FermiIntegrals

/-!
# Differences of Fermi functions on the whole line

Integrals over `ℝ` of differences of `f((x - μ)/T)` with different `μ` and `T`, and of the
"thermal window" `f (1 - f)`. Pure analysis; no physical assumption is used.

## Main results
- `integrable_fermi_sub`, `integral_fermi_sub`: `∫ (f((x-μ)/T) - f((x-ν)/T')) = μ - ν`
- `integrable_mul_fermi_sub`, `integral_mul_fermi_sub`:
  `∫ (x - μ) (f((x-μ)/T) - f((x-μ)/T')) = π²/6 (T² - T'²)`
- `integral_fermi_mul_one_sub`: `∫ f (1 - f) = T`
- `fermi_sub_mul_sub_nonneg`, `tendsto_cosh_div_sinh_atTop`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Real MeasureTheory Set Filter
open scoped Topology

/-- The Fermi function minus the step function that it becomes at zero temperature. -/
noncomputable def fermiStepDefect (x : ℝ) : ℝ := fermi x - if x ≤ 0 then 1 else 0

theorem abs_fermiStepDefect_le (x : ℝ) : |fermiStepDefect x| ≤ exp (-|x|) := by
  rw [fermiStepDefect]
  split_ifs with h
  · have h1 : fermi x - 1 = -fermi (-x) := by
      rw [fermi_neg]
      ring
    rw [h1, abs_neg, abs_of_pos (fermi_pos _), abs_of_nonpos h]
    exact fermi_le_exp_neg _
  · rw [sub_zero, abs_of_pos (fermi_pos _), abs_of_pos (not_le.1 h)]
    exact fermi_le_exp_neg _

theorem measurable_fermiStepDefect : Measurable fermiStepDefect :=
  continuous_fermi.measurable.sub
    (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      measurable_const)

theorem integrable_pow_mul_fermiStepDefect (n : ℕ) :
    Integrable fun x => x ^ n * fermiStepDefect x := by
  refine integrable_of_abs_le_expWeight
    ((measurable_id.pow_const n).mul measurable_fermiStepDefect).aestronglyMeasurable (K := 1)
    (n := n) fun x => ?_
  rw [abs_mul, abs_pow, one_mul]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) n)
    (abs_fermiStepDefect_le x) (abs_nonneg _) (pow_nonneg (by positivity) n)

/-- Away from zero the defect of the step is an odd function. -/
theorem fermiStepDefect_neg {x : ℝ} (hx : x ≠ 0) :
    fermiStepDefect (-x) = -fermiStepDefect x := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [fermiStepDefect, fermiStepDefect, ite_eq_left h.le, ite_eq_right (by linarith), fermi_neg]
    ring
  · rw [fermiStepDefect, fermiStepDefect, ite_eq_right (not_le.2 h), ite_eq_left (by linarith),
      fermi_neg]
    ring

theorem integral_fermiStepDefect : ∫ x, fermiStepDefect x = 0 := by
  have h : ∫ x, fermiStepDefect (-x) = ∫ x, -fermiStepDefect x := by
    refine integral_congr_ae ?_
    filter_upwards [volume.ae_ne 0] with x hx
    exact fermiStepDefect_neg hx
  rw [integral_neg_eq_self, integral_neg] at h
  linarith

theorem integral_id_mul_fermiStepDefect : ∫ x, x * fermiStepDefect x = π ^ 2 / 6 := by
  have hint : Integrable fun x => x * fermiStepDefect x := by
    simpa using integrable_pow_mul_fermiStepDefect 1
  have heven : ∫ x, x * fermiStepDefect x = ∫ x, |x| * fermiStepDefect |x| := by
    refine integral_congr_ae ?_
    filter_upwards [volume.ae_ne 0] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · rw [abs_of_neg h, fermiStepDefect_neg hx, neg_mul_neg]
    · rw [abs_of_pos h]
  rw [heven, integral_comp_abs (f := fun x => x * fermiStepDefect x)]
  have h : ∫ x in Ioi (0 : ℝ), x * fermiStepDefect x = ∫ x in Ioi (0 : ℝ), x * fermi x :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx => by
      rw [fermiStepDefect, ite_eq_right (not_le.2 (show 0 < x from hx)), sub_zero]
  rw [h, integral_mul_fermi]
  ring

private theorem integrable_comp_affine {h : ℝ → ℝ} (hh : Integrable h) (μ : ℝ) {T : ℝ}
    (hT : T ≠ 0) : Integrable fun x => h ((x - μ) / T) :=
  (hh.comp_div hT).comp_sub_right μ

private theorem integral_comp_affine (h : ℝ → ℝ) (μ : ℝ) {T : ℝ} (hT : 0 < T) :
    ∫ x, h ((x - μ) / T) = T * ∫ y, h y := by
  rw [integral_sub_right_eq_self (fun x => h (x / T)) μ, Measure.integral_comp_div,
    abs_of_pos hT, smul_eq_mul]

/-- The difference of two step functions. -/
private theorem step_sub_step (μ ν x : ℝ) :
    ((if x ≤ μ then (1 : ℝ) else 0) - if x ≤ ν then 1 else 0)
      = (Ioc ν μ).indicator (fun _ => 1) x - (Ioc μ ν).indicator (fun _ => 1) x := by
  simp only [indicator_apply, mem_Ioc]
  split_ifs <;> first | (norm_num; done) | (exfalso; grind)

private theorem integrable_step_sub_step (μ ν : ℝ) :
    Integrable fun x : ℝ => (if x ≤ μ then (1 : ℝ) else 0) - if x ≤ ν then 1 else 0 := by
  simp only [step_sub_step]
  exact ((integrable_indicator_iff measurableSet_Ioc).2
    (integrableOn_const measure_Ioc_lt_top.ne)).sub
    ((integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne))

private theorem integral_step_sub_step (μ ν : ℝ) :
    ∫ x : ℝ, ((if x ≤ μ then (1 : ℝ) else 0) - if x ≤ ν then 1 else 0) = μ - ν := by
  have hi : ∀ a b : ℝ, Integrable ((Ioc a b).indicator fun _ => (1 : ℝ)) := fun a b =>
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)
  simp only [step_sub_step]
  rw [integral_sub (hi _ _) (hi _ _), integral_indicator_const _ measurableSet_Ioc,
    integral_indicator_const _ measurableSet_Ioc]
  simp only [volume_real_Ioc, smul_eq_mul, mul_one]
  rcases le_total μ ν with h | h
  · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]
    ring
  · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h), sub_zero]

private theorem fermi_sub_eq (μ ν : ℝ) {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T') (x : ℝ) :
    fermi ((x - μ) / T) - fermi ((x - ν) / T')
      = fermiStepDefect ((x - μ) / T) - fermiStepDefect ((x - ν) / T')
        + ((if x ≤ μ then (1 : ℝ) else 0) - if x ≤ ν then 1 else 0) := by
  have h : ∀ μ T : ℝ, 0 < T → ((x - μ) / T ≤ 0 ↔ x ≤ μ) := fun μ T hT => by
    rw [div_le_iff₀ hT, zero_mul, sub_nonpos]
  simp only [fermiStepDefect, h μ T hT, h ν T' hT']
  ring

private theorem integrable_fermiStepDefect : Integrable fermiStepDefect := by
  simpa using integrable_pow_mul_fermiStepDefect 0

theorem integrable_fermi_sub (μ ν : ℝ) {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T') :
    Integrable fun x => fermi ((x - μ) / T) - fermi ((x - ν) / T') := by
  simp only [fermi_sub_eq μ ν hT hT']
  exact ((integrable_comp_affine integrable_fermiStepDefect μ hT.ne').sub
    (integrable_comp_affine integrable_fermiStepDefect ν hT'.ne')).add
    (integrable_step_sub_step μ ν)

/-- **The window between two Fermi functions** has the width `μ - ν`, whatever the
temperatures. -/
theorem integral_fermi_sub (μ ν : ℝ) {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T') :
    ∫ x, (fermi ((x - μ) / T) - fermi ((x - ν) / T')) = μ - ν := by
  have h1 := integrable_comp_affine integrable_fermiStepDefect μ hT.ne'
  have h2 := integrable_comp_affine integrable_fermiStepDefect ν hT'.ne'
  have h12 : Integrable fun x => fermiStepDefect ((x - μ) / T)
      - fermiStepDefect ((x - ν) / T') := h1.sub h2
  simp only [fermi_sub_eq μ ν hT hT']
  rw [integral_add h12 (integrable_step_sub_step μ ν), integral_sub h1 h2,
    integral_comp_affine _ _ hT, integral_comp_affine _ _ hT', integral_fermiStepDefect,
    integral_step_sub_step, mul_zero, mul_zero, sub_zero, zero_add]

private theorem integrable_sub_mul_defect (μ : ℝ) {T : ℝ} (hT : 0 < T) :
    Integrable fun x => (x - μ) * fermiStepDefect ((x - μ) / T) := by
  have h : Integrable fun y => y * fermiStepDefect y := by
    simpa using integrable_pow_mul_fermiStepDefect 1
  refine ((integrable_comp_affine h μ hT.ne').const_mul T).congr
    (Eventually.of_forall fun x => ?_)
  have hT0 := hT.ne'
  field_simp

private theorem sub_mul_fermi_sub_eq (μ : ℝ) {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T') (x : ℝ) :
    (x - μ) * (fermi ((x - μ) / T) - fermi ((x - μ) / T'))
      = (x - μ) * fermiStepDefect ((x - μ) / T)
        - (x - μ) * fermiStepDefect ((x - μ) / T') := by
  rw [fermi_sub_eq μ μ hT hT']
  ring

/-- `(a + b x) (f((x-μ)/T) - f((x-ν)/T'))` is integrable. -/
theorem integrable_mul_fermi_sub (a b μ ν : ℝ) {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T') :
    Integrable fun x => (a + b * x) * (fermi ((x - μ) / T) - fermi ((x - ν) / T')) := by
  have hstep : Integrable fun x : ℝ =>
      x * ((if x ≤ μ then (1 : ℝ) else 0) - if x ≤ ν then 1 else 0) := by
    have hi : ∀ c d : ℝ, Integrable ((Ioc c d).indicator fun x : ℝ => x) := fun c d =>
      (integrable_indicator_iff measurableSet_Ioc).2 (continuous_id.integrableOn_Ioc)
    refine ((hi ν μ).sub (hi μ ν)).congr (Eventually.of_forall fun x => ?_)
    dsimp only [Pi.sub_apply]
    rw [step_sub_step, mul_sub]
    simp only [indicator_apply, mul_ite, mul_one, mul_zero]
  have hx : Integrable fun x => x * (fermi ((x - μ) / T) - fermi ((x - ν) / T')) := by
    have h1 := (integrable_sub_mul_defect μ hT).add
      ((integrable_comp_affine integrable_fermiStepDefect μ hT.ne').const_mul μ)
    have h2 := (integrable_sub_mul_defect ν hT').add
      ((integrable_comp_affine integrable_fermiStepDefect ν hT'.ne').const_mul ν)
    refine ((h1.sub h2).add hstep).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [fermi_sub_eq μ ν hT hT']
    ring
  refine (((integrable_fermi_sub μ ν hT hT').const_mul a).add (hx.const_mul b)).congr
    (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply]
  ring

/-- **The first moment of the window** between two temperatures. -/
theorem integral_mul_fermi_sub (μ : ℝ) {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T') :
    ∫ x, (x - μ) * (fermi ((x - μ) / T) - fermi ((x - μ) / T'))
      = π ^ 2 / 6 * (T ^ 2 - T' ^ 2) := by
  have h : ∀ T : ℝ, 0 < T → ∫ x, (x - μ) * fermiStepDefect ((x - μ) / T)
      = π ^ 2 / 6 * T ^ 2 := by
    intro T hT
    have hT0 := hT.ne'
    have e : (fun x => (x - μ) * fermiStepDefect ((x - μ) / T))
        = fun x => T * (((x - μ) / T) * fermiStepDefect ((x - μ) / T)) := by
      funext x
      field_simp
    rw [e, integral_const_mul,
      integral_comp_affine (fun y => y * fermiStepDefect y) μ hT,
      integral_id_mul_fermiStepDefect]
    ring
  simp only [sub_mul_fermi_sub_eq μ hT hT']
  rw [integral_sub (integrable_sub_mul_defect μ hT) (integrable_sub_mul_defect μ hT'), h T hT,
    h T' hT']
  ring

theorem fermi_mul_one_sub (x : ℝ) : fermi x * (1 - fermi x) = fermiWeight x := by
  have h : exp x + 1 ≠ 0 := by positivity
  rw [fermi, fermiWeight]
  field_simp
  ring

theorem integrable_fermi_mul_one_sub (μ : ℝ) {T : ℝ} (hT : T ≠ 0) :
    Integrable fun x => fermi ((x - μ) / T) * (1 - fermi ((x - μ) / T)) := by
  simp only [fermi_mul_one_sub]
  have h : Integrable fermiWeight := by simpa using integrable_pow_mul_fermiWeight 0
  exact integrable_comp_affine h μ hT

/-- **The thermal window** `f (1 - f)` has the area `T`. -/
theorem integral_fermi_mul_one_sub (μ : ℝ) {T : ℝ} (hT : 0 < T) :
    ∫ x, fermi ((x - μ) / T) * (1 - fermi ((x - μ) / T)) = T := by
  simp only [fermi_mul_one_sub]
  rw [integral_comp_affine _ _ hT, integral_fermiWeight, mul_one]

/-- Fermi's function decreases. -/
theorem fermi_sub_mul_sub_nonneg (x y : ℝ) : 0 ≤ (fermi x - fermi y) * (y - x) := by
  have hanti : Antitone fermi := fun a b h =>
    inv_anti₀ (add_pos (exp_pos a) one_pos) (add_le_add_left (exp_le_exp.2 h) 1)
  rcases le_total x y with h | h
  · exact mul_nonneg (sub_nonneg.2 (hanti h)) (sub_nonneg.2 h)
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hanti h)) (sub_nonpos.2 h)

/-- `coth y → 1` for `y → ∞`. -/
theorem tendsto_cosh_div_sinh_atTop :
    Tendsto (fun y : ℝ => cosh y / sinh y) atTop (𝓝 1) := by
  have h : Tendsto (fun y : ℝ => exp (-(2 * y))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)
  have h' := (h.const_add 1).div (h.const_sub 1) (by norm_num)
  rw [add_zero, sub_zero, div_one] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  have h1 : exp (-(2 * y)) = exp (-y) / exp y := by
    rw [← exp_sub]
    congr 1
    ring
  have h2 : exp y - exp (-y) ≠ 0 := (sub_pos.2 (exp_lt_exp.2 (by linarith))).ne'
  have h3 := (exp_pos y).ne'
  rw [Pi.div_apply, h1, cosh_eq, sinh_eq]
  field_simp

end PhysicsMath.Mathematics
