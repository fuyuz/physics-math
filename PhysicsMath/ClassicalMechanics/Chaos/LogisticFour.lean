module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Log
public import Mathlib.Analysis.SpecialFunctions.Integrals.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Dynamics.Ergodic.AddCircle
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import PhysicsMath.ClassicalMechanics.Chaos.Logistic
public import PhysicsMath.Mathematics.PointwiseErgodic

/-!
# The logistic map at `r = 4`: an invariant density and the Lyapunov exponent `log 2`

The substitution `x = sin²(πθ)` turns the doubling of `θ` into the logistic map `x ↦ 4x(1-x)`.
So the density `1/(π √(x(1-x)))` is invariant and ergodic, and for almost every initial state
errors grow like `2ⁿ`: `(1/n) log |(Tⁿ)'(x)| → log 2`.

## Physical assumptions
The map is a model, not derived. Time is discrete.

## Main definitions
- `logisticCover`: `θ ↦ sin²(πθ)` on the circle of length one
- `logisticMeasure`: the image of the uniform measure

## Main results
- `logisticCover_two_nsmul`: doubling becomes the logistic map
- `logisticMeasure_eq_withDensity`: its density is `1/(π √(x(1-x)))`
- `ergodic_logistic_four`
- `ae_tendsto_lyapunov_logistic_four`: the Lyapunov exponent is `log 2`

## References
- R. M. May, *Simple mathematical models with very complicated dynamics*, Nature **261**, 459
  (1976)
- G. D. Birkhoff, *Proof of the ergodic theorem*, Proc. Natl. Acad. Sci. **17**, 656 (1931)
-/

@[expose] public section

open MeasureTheory Set Real Filter Function PhysicsMath.Mathematics
open scoped Topology ENNReal

namespace PhysicsMath.ClassicalMechanics.Chaos

theorem periodic_sin_sq_pi_mul : Periodic (fun x : ℝ => sin (π * x) ^ 2) 1 := by
  intro x
  simp only [mul_add, mul_one, sin_add_pi, neg_sq]

/-- The function `θ ↦ sin²(πθ)` on the circle of length one. -/
noncomputable def logisticCover : UnitAddCircle → ℝ := periodic_sin_sq_pi_mul.lift

theorem logisticCover_coe (x : ℝ) : logisticCover (x : UnitAddCircle) = sin (π * x) ^ 2 :=
  periodic_sin_sq_pi_mul.lift_coe x

@[fun_prop]
theorem continuous_logisticCover : Continuous logisticCover :=
  continuous_coinduced_dom.2 <|
    (by fun_prop : Continuous fun x : ℝ => sin (π * x) ^ 2).congr
      fun x => (logisticCover_coe x).symm

/-- **Doubling becomes the logistic map** under `x = sin²(πθ)`. -/
theorem logisticCover_two_nsmul (θ : UnitAddCircle) :
    logisticCover (2 • θ) = logistic 4 (logisticCover θ) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have h : π * (2 • x) = 2 * (π * x) := by
    rw [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [← AddCircle.coe_nsmul, logisticCover_coe, logisticCover_coe, h, sin_two_mul, logistic]
  linear_combination 4 * sin (π * x) ^ 2 * sin_sq_add_cos_sq (π * x)

/-- The distribution of `sin²(πθ)` for uniformly distributed `θ`. -/
noncomputable def logisticMeasure : Measure ℝ := volume.map logisticCover

instance : IsProbabilityMeasure logisticMeasure := by
  refine ⟨?_⟩
  rw [logisticMeasure, Measure.map_apply continuous_logisticCover.measurable .univ,
    preimage_univ, AddCircle.measure_univ, ENNReal.ofReal_one]

theorem measurePreserving_logisticCover :
    MeasurePreserving logisticCover volume logisticMeasure :=
  ⟨continuous_logisticCover.measurable, rfl⟩

/-- **The invariant measure of `x ↦ 4x(1-x)` is ergodic.** -/
theorem ergodic_logistic_four : Ergodic (logistic 4) logisticMeasure :=
  measurePreserving_logisticCover.ergodic_of_ergodic_semiconj
    (AddCircle.ergodic_nsmul (T := 1) one_lt_two) (continuous_logistic 4).measurable
    logisticCover_two_nsmul

/-- The density `1/(π √(x(1-x)))`. -/
noncomputable def arcsineDensity (x : ℝ) : ℝ := (π * √(x * (1 - x)))⁻¹

/-- `lintegral` over the circle of a function of `sin²(πθ)`: twice the integral over half a
period. -/
private theorem lintegral_logisticCover {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ θ : UnitAddCircle, g (logisticCover θ)
      = 2 * ∫⁻ x in Ioo (0 : ℝ) (1 / 2), g (sin (π * x) ^ 2) := by
  have h := AddCircle.lintegral_preimage 1 0 fun θ => g (logisticCover θ)
  rw [zero_add] at h
  simp only [logisticCover_coe] at h
  have hu : Ioc (0 : ℝ) 1 = Ioc 0 (1 / 2) ∪ Ioc (1 / 2) 1 :=
    (Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
  have hr : MeasurePreserving (fun x : ℝ => 1 - x) volume volume :=
    Measure.measurePreserving_sub_left volume 1
  have hsymm : ∫⁻ x in Ioc (1 / 2 : ℝ) 1, g (sin (π * x) ^ 2)
      = ∫⁻ x in Ico (0 : ℝ) (1 / 2), g (sin (π * x) ^ 2) := by
    have hpre : (fun x : ℝ => 1 - x) ⁻¹' Ico 0 (1 / 2) = Ioc (1 / 2) 1 := by
      ext x
      simp only [mem_preimage, mem_Ico, mem_Ioc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [← hpre, ← (hr.restrict_preimage measurableSet_Ico).lintegral_comp
      (f := fun x => g (sin (π * x) ^ 2)) (by fun_prop)]
    refine lintegral_congr fun x => ?_
    rw [mul_sub, mul_one, sin_pi_sub]
  rw [← h, hu, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), hsymm,
    setLIntegral_congr Ioo_ae_eq_Ioc.symm, setLIntegral_congr Ioo_ae_eq_Ico.symm, two_mul]

/-- **The invariant density** is `1/(π √(x(1-x)))` on `(0, 1)`. -/
theorem logisticMeasure_eq_withDensity :
    logisticMeasure
      = (volume.restrict (Ioo 0 1)).withDensity fun x => ENNReal.ofReal (arcsineDensity x) := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hρ : Measurable fun x => ENNReal.ofReal (arcsineDensity x) := by
    unfold arcsineDensity
    fun_prop
  rw [logisticMeasure, lintegral_map hg continuous_logisticCover.measurable,
    lintegral_logisticCover hg, lintegral_withDensity_eq_lintegral_mul _ hρ hg]
  set f : ℝ → ℝ := fun x => sin (π * x) ^ 2 with hf
  set f' : ℝ → ℝ := fun x => 2 * sin (π * x) * (cos (π * x) * π) with hf'
  have hd : ∀ x, HasDerivAt f (f' x) x := by
    intro x
    have h := (((hasDerivAt_id x).const_mul π).sin).pow 2
    refine h.congr_deriv ?_
    simp only [hf', id, mul_one, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hsin : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), 0 < sin (π * x) ∧ 0 < cos (π * x) := by
    intro x hx
    have h1 : 0 < π * x := mul_pos pi_pos hx.1
    have h2 : π * x < π / 2 := by
      have := mul_lt_mul_of_pos_left hx.2 pi_pos
      linarith
    exact ⟨sin_pos_of_pos_of_lt_pi h1 (by linarith [pi_pos]),
      cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h2⟩⟩
  have hmono : StrictMonoOn f (Icc 0 (1 / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hd x).deriv, hf']
    obtain ⟨h1, h2⟩ := hsin x hx
    have := pi_pos
    positivity
  have himage : f '' Ioo 0 (1 / 2) = Ioo 0 1 := by
    have h0 : f 0 = 0 := by simp [hf]
    have h1 : f (1 / 2) = 1 := by
      simp only [hf, mul_one_div, sin_pi_div_two, one_pow]
    refine Subset.antisymm ?_ ?_
    · rintro y ⟨x, hx, rfl⟩
      have hx' := Ioo_subset_Icc_self hx
      exact ⟨h0 ▸ hmono (left_mem_Icc.2 (by norm_num)) hx' hx.1,
        h1 ▸ hmono hx' (right_mem_Icc.2 (by norm_num)) hx.2⟩
    · have h := intermediate_value_Ioo (f := f) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by fun_prop)
      rwa [h0, h1] at h
  rw [← himage, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun x _ => (hd x).hasDerivWithinAt) (hmono.injOn.mono Ioo_subset_Icc_self),
    ← lintegral_const_mul 2 (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  obtain ⟨h1, h2⟩ := hsin x hx
  have hpi := pi_pos
  have hsqrt : √(f x * (1 - f x)) = sin (π * x) * cos (π * x) := by
    have e : f x * (1 - f x) = (sin (π * x) * cos (π * x)) ^ 2 := by
      simp only [hf]
      rw [← cos_sq' (π * x)]
      ring
    rw [e, sqrt_sq (mul_pos h1 h2).le]
  have hf'0 : 0 ≤ f' x := by
    simp only [hf']
    positivity
  have hval : |f' x| * arcsineDensity (f x) = 2 := by
    rw [abs_of_nonneg hf'0, arcsineDensity, hsqrt]
    simp only [hf']
    field_simp
  rw [Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), hval, ENNReal.ofReal_ofNat]

theorem logisticMeasure_singleton (a : ℝ) : logisticMeasure {a} = 0 := by
  rw [logisticMeasure_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _ (measure_singleton a)

private theorem volume_absolutelyContinuous_logisticMeasure :
    volume.restrict (Ioo (0 : ℝ) 1) ≪ logisticMeasure := by
  rw [logisticMeasure_eq_withDensity]
  refine withDensity_absolutelyContinuous' (by unfold arcsineDensity; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have h : 0 < arcsineDensity x :=
    inv_pos.2 (mul_pos pi_pos (sqrt_pos.2 (mul_pos hx.1 (sub_pos.2 hx.2))))
  exact (ENNReal.ofReal_pos.2 h).ne'

/-- `∫₀¹ log |cos 2πθ| dθ = -log 2`. -/
private theorem integral_log_cos_two_pi :
    IntervalIntegrable (fun x => log (cos (2 * π * x))) volume 0 1
      ∧ ∫ x in (0 : ℝ)..1, log (cos (2 * π * x)) = -log 2 := by
  have hcos : (fun x => log (cos x)) = fun x => (log ∘ sin) (x + π / 2) := by
    funext x
    rw [Function.comp_apply, sin_add_pi_div_two]
  have hint : ∀ a b, IntervalIntegrable (fun x => log (cos x)) volume a b := by
    intro a b
    rw [hcos]
    have h := (intervalIntegrable_log_sin (a := a + π / 2) (b := b + π / 2)).comp_add_right
      (π / 2)
    rwa [add_sub_cancel_right, add_sub_cancel_right] at h
  refine ⟨?_, ?_⟩
  · have h := (hint 0 (2 * π)).comp_mul_left (c := 2 * π)
    rwa [zero_div, div_self (by positivity : (2 : ℝ) * π ≠ 0)] at h
  have hper : Periodic (log ∘ sin) π := by
    intro x
    simp only [Function.comp_apply, sin_add_pi, log_neg_eq_log]
  have h2 : ∫ x in (0 : ℝ)..2 * π, log (cos x) = -(2 * π * log 2) := by
    have h3 : ∫ x in π / 2..π / 2 + 2 * π, (log ∘ sin) x
        = 2 * ∫ x in (0 : ℝ)..π, (log ∘ sin) x := by
      have h := hper.intervalIntegral_add_zsmul_eq 2 (π / 2)
        (fun a b => intervalIntegrable_log_sin)
      have h' := hper.intervalIntegral_add_zsmul_eq 1 0 (fun a b => intervalIntegrable_log_sin)
      simp only [zsmul_eq_mul, Int.cast_ofNat] at h
      rw [h, hper.intervalIntegral_add_eq (π / 2) 0, zero_add]
    rw [hcos, intervalIntegral.integral_comp_add_right (log ∘ sin), zero_add,
      add_comm (2 * π), h3]
    have h4 : ∫ x in (0 : ℝ)..π, (log ∘ sin) x = -log 2 * π := integral_log_sin_zero_pi
    rw [h4]
    ring
  rw [intervalIntegral.integral_comp_mul_left (fun x => log (cos x)) two_pi_pos.ne', mul_zero,
    mul_one, h2, smul_eq_mul]
  field_simp

/-- The mean of `log |T'|` in the invariant measure is `log 2`. -/
private theorem integral_log_deriv_logistic :
    Integrable (fun y => log (4 - 8 * y)) logisticMeasure
      ∧ ∫ y, log (4 - 8 * y) ∂logisticMeasure = log 2 := by
  have hm : Measurable fun y : ℝ => log (4 - 8 * y) := by fun_prop
  -- on the circle the function is `log 4 + log (cos 2πθ)` almost everywhere
  have hae : ∀ᵐ x : ℝ ∂volume.restrict (Ioc (0 : ℝ) (0 + 1)),
      log (4 - 8 * logisticCover x) = log 4 + log (cos (2 * π * x)) := by
    refine ae_restrict_of_ae ?_
    have hc : {x : ℝ | cos (2 * π * x) = 0}.Countable := by
      refine (countable_range fun k : ℤ => (2 * (k : ℝ) + 1) / 4).mono fun x hx => ?_
      obtain ⟨k, hk⟩ := cos_eq_zero_iff.1 hx
      refine ⟨k, mul_left_cancel₀ two_pi_pos.ne' ?_⟩
      rw [hk]
      ring
    filter_upwards [hc.ae_notMem volume] with x hx
    have h : 4 - 8 * logisticCover x = 4 * cos (2 * π * x) := by
      rw [logisticCover_coe, mul_assoc 2, cos_two_mul, cos_sq']
      ring
    rw [h, log_mul four_ne_zero hx]
  obtain ⟨hi, hv⟩ := integral_log_cos_two_pi
  have hi' : IntervalIntegrable (fun x : ℝ => log 4 + log (cos (2 * π * x))) volume 0 1 :=
    intervalIntegrable_const.add hi
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hi'
  have hIoc : IntegrableOn (fun x : ℝ => log (4 - 8 * logisticCover x)) (Ioc 0 (0 + 1)) := by
    rw [zero_add] at hae ⊢
    exact hi'.congr (hae.mono fun _ h => h.symm)
  have hmp := AddCircle.measurePreserving_mk 1 0
  have hcirc : Integrable (fun θ : UnitAddCircle => log (4 - 8 * logisticCover θ)) :=
    (hmp.integrable_comp
      (hm.comp continuous_logisticCover.measurable).aestronglyMeasurable).1 hIoc
  refine ⟨(measurePreserving_logisticCover.integrable_comp hm.aestronglyMeasurable).1 hcirc, ?_⟩
  rw [logisticMeasure, integral_map continuous_logisticCover.aemeasurable
    hm.aestronglyMeasurable, ← AddCircle.integral_preimage 1 0, integral_congr_ae hae, zero_add,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add intervalIntegrable_const hi, hv,
    intervalIntegral.integral_const, sub_zero, one_smul,
    show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, Nat.cast_ofNat]
  ring

private theorem hasDerivAt_iterate_logistic_four (n : ℕ) (x : ℝ) :
    HasDerivAt (logistic 4)^[n] (∏ k ∈ Finset.range n, (4 - 8 * (logistic 4)^[k] x)) x := by
  induction n with
  | zero => simpa using hasDerivAt_id x
  | succ n ih =>
    rw [iterate_succ', Finset.prod_range_succ, mul_comm]
    have h := hasDerivAt_logistic 4 ((logistic 4)^[n] x)
    have e : 4 * (1 - 2 * (logistic 4)^[n] x) = 4 - 8 * (logistic 4)^[n] x := by ring
    exact (e ▸ h).comp x ih

/-- **The Lyapunov exponent of `x ↦ 4x(1-x)` is `log 2`**: for almost every initial state a
small error grows like `2ⁿ`. -/
theorem ae_tendsto_lyapunov_logistic_four :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * log |deriv (logistic 4)^[n] x|) atTop (𝓝 (log 2)) := by
  obtain ⟨hi, hv⟩ := integral_log_deriv_logistic
  have hT := ergodic_logistic_four
  have hne : ∀ᵐ x ∂logisticMeasure, ∀ k, (logistic 4)^[k] x ≠ 1 / 2 :=
    ae_all_iff.2 fun k => (hT.toMeasurePreserving.iterate k).quasiMeasurePreserving.ae
      (show ∀ᵐ y ∂logisticMeasure, y ≠ 1 / 2 from
        compl_mem_ae_iff.2 (logisticMeasure_singleton (1 / 2)))
  refine volume_absolutelyContinuous_logisticMeasure.ae_le ?_
  filter_upwards [hT.ae_tendsto_birkhoffAverage hi, hne] with x hx h0
  rw [hv] at hx
  refine hx.congr fun n => ?_
  have h : ∀ k ∈ Finset.range n, 4 - 8 * (logistic 4)^[k] x ≠ 0 := by
    intro k _ hk
    exact h0 k (by linarith)
  rw [(hasDerivAt_iterate_logistic_four n x).deriv, log_abs, log_prod h, birkhoffAverage,
    birkhoffSum, smul_eq_mul]

end PhysicsMath.ClassicalMechanics.Chaos
