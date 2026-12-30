module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.StieltjesIntegral

/-!
# The aging function of the trap model

The function of Dynkin and Lamperti

`H_μ(r) = (sin(πμ)/π) ∫_r^∞ dv/((1+v) v^μ) = (sin(πμ)/π) ∫₀¹ x^{μ-1} (1+r-x)^{-μ} dx`,

`0 < μ < 1`, is the limit of the persistence `Π(t_w, r t_w)` (`Aging.lean`). It decreases
continuously from `H_μ(0) = 1` to `0`, with `H_μ(r) r^μ → sin(πμ)/(πμ)`.

## References
- J. Lamperti, *An occupation time theorem for a class of stochastic processes*, Trans. Amer. Math.
  Soc. **88**, 380 (1958)
- J. P. Bouchaud, *Weak ergodicity breaking and aging in disordered systems*, J. Phys. I France
  **2**, 1705 (1992)
-/

@[expose] public section

open MeasureTheory Filter Set Real
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.GlassyDynamics

open Mathematics

variable {μ r : ℝ}

/-- **The aging function** `H_μ(r) = (sin(πμ)/π) ∫_r^∞ dv/((1+v) v^μ)`. -/
noncomputable def agingFunction (μ r : ℝ) : ℝ :=
  sin (π * μ) / π * ∫ v in Ioi r, v ^ (-μ) / (1 + v)

theorem sin_pi_mul_pos (hμ : 0 < μ) (hμ1 : μ < 1) : 0 < sin (π * μ) :=
  sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hμ) (by nlinarith [pi_pos])

/-- The integrand of the aging function is integrable, and its integral is `π/sin(πμ)`. -/
theorem integrableOn_and_integral_agingIntegrand (hμ : 0 < μ) (hμ1 : μ < 1) :
    IntegrableOn (fun v : ℝ => v ^ (-μ) / (1 + v)) (Ioi 0) ∧
      ∫ v in Ioi 0, v ^ (-μ) / (1 + v) = π / sin (π * μ) := by
  have h := integrableOn_and_integral_rpow_div_one_add (μ := 1 - μ) (by linarith) (by linarith)
  rw [show 1 - μ - 1 = -μ by ring, mul_sub, mul_one, sin_pi_sub] at h
  exact h

/-- `H_μ(0) = 1`. -/
theorem agingFunction_zero (hμ : 0 < μ) (hμ1 : μ < 1) : agingFunction μ 0 = 1 := by
  have := (sin_pi_mul_pos hμ hμ1).ne'
  rw [agingFunction, (integrableOn_and_integral_agingIntegrand hμ hμ1).2]
  field_simp

/-- `H_μ(r) = (sin(πμ)/π) ∫₀¹ x^{μ-1} (1+r-x)^{-μ} dx`. -/
theorem agingFunction_eq_intervalIntegral (hr : 0 < r) :
    agingFunction μ r
      = sin (π * μ) / π * ∫ x in (0 : ℝ)..1, x ^ (μ - 1) * (1 + r - x) ^ (-μ) := by
  have h1r : (0 : ℝ) < 1 + r := by linarith
  set φ : ℝ → ℝ := fun v => (1 + r) / (1 + v) with hφ
  set φ' : ℝ → ℝ := fun v => -(1 + r) / (1 + v) ^ 2 with hφ'
  have hpos : ∀ v ∈ Ioi r, 0 < 1 + v := fun v (hv : r < v) => by linarith
  have hder : ∀ v ∈ Ioi r, HasDerivWithinAt φ (φ' v) (Ioi r) v := fun v hv => by
    have h := (((hasDerivAt_id v).const_add 1).inv (hpos v hv).ne').const_mul (1 + r)
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp only [hφ', id]
    ring
  have hinj : InjOn φ (Ioi r) := fun a ha b hb hab => by
    simp only [hφ] at hab
    rw [div_eq_div_iff (hpos a ha).ne' (hpos b hb).ne'] at hab
    have := mul_left_cancel₀ h1r.ne' hab
    linarith
  have himg : φ '' Ioi r = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨div_pos h1r (hpos v hv), (div_lt_one (hpos v hv)).mpr ?_⟩
      have : r < v := hv
      linarith
    · rintro ⟨hx0, hx1⟩
      refine ⟨(1 + r) / x - 1, ?_, ?_⟩
      · have : 1 + r < (1 + r) / x := by
          rw [lt_div_iff₀ hx0]
          exact mul_lt_of_lt_one_right h1r hx1
        exact mem_Ioi.mpr (by linarith)
      · simp only [hφ]
        rw [add_sub_cancel, div_div_cancel₀ h1r.ne']
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hder hinj
    fun x => x ^ (μ - 1) * (1 + r - x) ^ (-μ)
  rw [himg] at h
  rw [agingFunction, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, h]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  have hv0 : 0 < v := hr.trans hv
  have h1v := hpos v hv
  have h2 : 1 + r - (1 + r) / (1 + v) = (1 + r) * v / (1 + v) := by
    field_simp
    ring
  have h3 : |-(1 + r) / (1 + v) ^ 2| = (1 + r) / (1 + v) ^ 2 := by
    rw [neg_div, abs_neg, abs_of_pos (div_pos h1r (pow_pos h1v 2))]
  rw [smul_eq_mul, h2, h3, div_rpow h1r.le h1v.le, div_rpow (mul_pos h1r hv0).le h1v.le,
    mul_rpow h1r.le hv0.le, rpow_sub_one h1r.ne', rpow_sub_one h1v.ne', rpow_neg h1r.le,
    rpow_neg h1v.le, rpow_neg hv0.le]
  have := (rpow_pos_of_pos h1r μ).ne'
  have := (rpow_pos_of_pos h1v μ).ne'
  have := (rpow_pos_of_pos hv0 μ).ne'
  field_simp

private theorem agingFunction_eq_sub (hμ : 0 < μ) (hμ1 : μ < 1) (hr : 0 ≤ r) :
    agingFunction μ r
      = 1 - sin (π * μ) / π * ∫ v in (0 : ℝ)..r, v ^ (-μ) / (1 + v) := by
  have hint := (integrableOn_and_integral_agingIntegrand hμ hμ1).1
  have h := intervalIntegral.integral_interval_add_Ioi hint (hint.mono_set (Ioi_subset_Ioi hr))
  have h0 := agingFunction_zero hμ hμ1
  rw [agingFunction] at h0 ⊢
  linear_combination sin (π * μ) / π * h + h0

/-- The aging function is continuous. -/
theorem continuousOn_agingFunction (hμ : 0 < μ) (hμ1 : μ < 1) :
    ContinuousOn (agingFunction μ) (Ici 0) := by
  have hint : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      IntervalIntegrable (fun v : ℝ => v ^ (-μ) / (1 + v)) volume a b := fun a b ha hb => by
    have h : IntegrableOn (fun v : ℝ => v ^ (-μ) / (1 + v)) (Ioi 0) :=
      (integrableOn_and_integral_agingIntegrand hμ hμ1).1
    exact ⟨h.mono_set fun x hx => ha.trans_lt hx.1, h.mono_set fun x hx => hb.trans_lt hx.1⟩
  intro r (hr : 0 ≤ r)
  have h1 : ContinuousOn (fun x => ∫ v in (0 : ℝ)..x, v ^ (-μ) / (1 + v)) (uIcc 0 (r + 1)) :=
    intervalIntegral.continuousOn_primitive_interval'
      (hint 0 (r + 1) le_rfl (by linarith)) left_mem_uIcc
  rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ r + 1)] at h1
  have h2 : ContinuousWithinAt (fun x => ∫ v in (0 : ℝ)..x, v ^ (-μ) / (1 + v)) (Ici 0) r := by
    refine (h1 r ⟨hr, by linarith⟩).mono_of_mem_nhdsWithin ?_
    refine mem_nhdsWithin.mpr ⟨Iio (r + 1), isOpen_Iio, lt_add_one r, fun x hx => ?_⟩
    exact ⟨hx.2, le_of_lt hx.1⟩
  have h3 : ContinuousWithinAt
      (fun x => 1 - sin (π * μ) / π * ∫ v in (0 : ℝ)..x, v ^ (-μ) / (1 + v)) (Ici 0) r :=
    continuousWithinAt_const.sub (continuousWithinAt_const.mul h2)
  exact h3.congr (fun x hx => agingFunction_eq_sub hμ hμ1 hx) (agingFunction_eq_sub hμ hμ1 hr)

/-- The aging function decreases strictly. -/
theorem strictAntiOn_agingFunction (hμ : 0 < μ) (hμ1 : μ < 1) :
    StrictAntiOn (agingFunction μ) (Ici 0) := by
  intro a (ha : 0 ≤ a) b (hb : 0 ≤ b) hab
  have hint := (integrableOn_and_integral_agingIntegrand hμ hμ1).1
  have ha' := hint.mono_set (Ioi_subset_Ioi ha)
  have h := intervalIntegral.integral_interval_add_Ioi ha' (hint.mono_set (Ioi_subset_Ioi hb))
  have hpos : 0 < ∫ v in a..b, v ^ (-μ) / (1 + v) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun v hv => ?_) hab
    · exact ⟨ha'.mono_set fun x hx => hx.1, hint.mono_set fun x hx => hb.trans_lt hx.1⟩
    have hv0 : 0 < v := ha.trans_lt hv.1
    exact div_pos (rpow_pos_of_pos hv0 _) (by linarith)
  refine mul_lt_mul_of_pos_left ?_ (div_pos (sin_pi_mul_pos hμ hμ1) pi_pos)
  rw [← h]
  linarith

/-- `H_μ(r) → 1` for `r → 0+`. -/
theorem tendsto_agingFunction_zero (hμ : 0 < μ) (hμ1 : μ < 1) :
    Tendsto (agingFunction μ) (𝓝[>] 0) (𝓝 1) := by
  rw [← agingFunction_zero hμ hμ1]
  exact (continuousOn_agingFunction hμ hμ1 0 self_mem_Ici).mono Ioi_subset_Ici_self

/-- **The tail of the aging function**: `H_μ(r) r^μ → sin(πμ)/(πμ)`. -/
theorem tendsto_agingFunction_mul_rpow (hμ : 0 < μ) :
    Tendsto (fun r => agingFunction μ r * r ^ μ) atTop (𝓝 (sin (π * μ) / (π * μ))) := by
  have hint : IntegrableOn (fun x : ℝ => x ^ (μ - 1)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1
  have hval : ∫ x in Ioc (0 : ℝ) 1, x ^ (μ - 1) = 1 / μ := by
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith)),
      sub_add_cancel, one_rpow, zero_rpow hμ.ne', sub_zero]
  have h : Tendsto (fun r => ∫ x in Ioc (0 : ℝ) 1, x ^ (μ - 1) * (r / (1 + r - x)) ^ μ) atTop
      (𝓝 (∫ x in Ioc (0 : ℝ) 1, x ^ (μ - 1))) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun r => Measurable.aestronglyMeasurable (by fun_prop)) ?_ hint ?_
    · filter_upwards [eventually_gt_atTop 0] with r hr
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have h1 : 0 < 1 + r - x := by linarith [hx.2]
      rw [norm_of_nonneg (mul_nonneg (rpow_nonneg hx.1.le _)
        (rpow_nonneg (div_nonneg hr.le h1.le) _))]
      refine mul_le_of_le_one_right (rpow_nonneg hx.1.le _)
        (rpow_le_one (div_nonneg hr.le h1.le) ?_ hμ.le)
      rw [div_le_one h1]
      linarith [hx.2]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have h1 : Tendsto (fun r : ℝ => r / (1 + r - x)) atTop (𝓝 1) := by
        have h2 : Tendsto (fun r : ℝ => (1 + (1 - x) * r⁻¹)⁻¹) atTop
            (𝓝 (1 + (1 - x) * 0)⁻¹) :=
          ((tendsto_inv_atTop_zero.const_mul (1 - x)).const_add 1).inv₀ (by simp)
        rw [mul_zero, add_zero, inv_one] at h2
        refine h2.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with r hr
        have h3 : 1 + r - x ≠ 0 := by linarith [hx.2]
        have h4 : r + (1 - x) ≠ 0 := by linarith [hx.2]
        field_simp
        ring
      have h5 := (h1.rpow_const (p := μ) (Or.inl one_ne_zero)).const_mul (x ^ (μ - 1))
      rwa [one_rpow, mul_one] at h5
  rw [hval] at h
  have h' := h.const_mul (sin (π * μ) / π)
  rw [show sin (π * μ) / π * (1 / μ) = sin (π * μ) / (π * μ) by ring] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [agingFunction_eq_intervalIntegral hr, intervalIntegral.integral_of_le zero_le_one, mul_assoc,
    ← integral_mul_const]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  have h1 : 0 < 1 + r - x := by linarith [hx.2]
  rw [div_rpow hr.le h1.le, rpow_neg h1.le]
  ring

/-- `H_μ(r) → 0` for `r → ∞`. -/
theorem tendsto_agingFunction_atTop (hμ : 0 < μ) :
    Tendsto (agingFunction μ) atTop (𝓝 0) := by
  have h := (tendsto_agingFunction_mul_rpow hμ).mul (tendsto_rpow_neg_atTop hμ)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [rpow_neg hr.le, mul_assoc, mul_inv_cancel₀ (rpow_pos_of_pos hr μ).ne', mul_one]

end PhysicsMath.StatisticalMechanics.GlassyDynamics
