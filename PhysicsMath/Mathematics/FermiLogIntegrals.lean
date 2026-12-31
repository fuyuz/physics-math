module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import PhysicsMath.Mathematics.FermiIntegrals
public import PhysicsMath.Mathematics.PlaneRadialIntegrals
public import PhysicsMath.Mathematics.StieltjesIntegral

/-!
# The logarithm `ln(1 + e^{-x})`

It is the integral of the Fermi function, `∫₀^∞ f(x + u) du = ln(1 + e^{-x})`. Pure analysis; no
physical assumption is used.

## Main results
- `abs_fermiLog_sub_max_le`: its distance from `max(-x, 0)`
- `integral_fermi_add`, `integral_fermi_plane`: the integral of `f` over a half line and over a
  plane
- `fermiLogTail_le`, `le_fermiLogTail`: `e^{-a} - e^{-2a}/4 ≤ ∫ₐ^∞ ln(1 + e^{-x}) ≤ e^{-a}`
- `integral_fermiLog_mul_exp`: `∫ ln(1 + e^{-x}) e^{ux} dx = π/(u sin πu)` for `0 < u < 1`
- `not_integrable_fermiLog_mul_exp`: no integral for `u ≥ 1`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Real MeasureTheory Set Filter
open scoped Topology

/-- `ln(1 + e^{-x})`. -/
noncomputable def fermiLog (x : ℝ) : ℝ := log (1 + exp (-x))

theorem continuous_fermiLog : Continuous fermiLog :=
  (continuous_const.add (continuous_exp.comp continuous_neg)).log fun x =>
    (add_pos one_pos (exp_pos (-x))).ne'

theorem fermiLog_pos (x : ℝ) : 0 < fermiLog x :=
  log_pos (lt_add_of_pos_right _ (exp_pos _))

theorem fermiLog_le_exp_neg (x : ℝ) : fermiLog x ≤ exp (-x) := by
  have h := log_le_sub_one_of_pos (add_pos one_pos (exp_pos (-x)))
  rwa [add_sub_cancel_left] at h

/-- `y - y²/2 ≤ ln(1 + y)` for `y = e^{-x}`. -/
theorem exp_neg_sub_sq_le_fermiLog (x : ℝ) : exp (-x) - exp (-x) ^ 2 / 2 ≤ fermiLog x := by
  set y := exp (-x) with hy
  have y0 : 0 < y := exp_pos _
  have h := le_log_one_add_of_nonneg y0.le
  refine le_trans ?_ h
  rw [le_div_iff₀ (by positivity)]
  nlinarith [pow_pos y0 3]

theorem hasDerivAt_fermiLog (x : ℝ) : HasDerivAt fermiLog (-fermi x) x := by
  have h := (((hasDerivAt_neg x).exp).const_add 1).log (add_pos one_pos (exp_pos (-x))).ne'
  refine h.congr_deriv ?_
  have h1 : exp x + 1 ≠ 0 := by positivity
  rw [fermi, exp_neg]
  field_simp

theorem tendsto_fermiLog_atTop : Tendsto fermiLog atTop (𝓝 0) :=
  squeeze_zero (fun x => (fermiLog_pos x).le) fermiLog_le_exp_neg tendsto_exp_neg_atTop_nhds_zero

theorem integrableOn_exp_neg (a : ℝ) : IntegrableOn (fun x : ℝ => exp (-x)) (Ioi a) := by
  simpa using exp_neg_integrableOn_Ioi a one_pos

theorem integrableOn_fermiLog (a : ℝ) : IntegrableOn fermiLog (Ioi a) :=
  (integrableOn_exp_neg a).mono' continuous_fermiLog.aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [norm_of_nonneg (fermiLog_pos x).le]
      exact fermiLog_le_exp_neg x)

/-- `ln(1 + e^{-x})` differs from `max(-x, 0)` by at most `ln 2`. -/
theorem abs_fermiLog_sub_max_le (x : ℝ) : |fermiLog x - max (-x) 0| ≤ log 2 := by
  have pos : ∀ y : ℝ, 0 ≤ y → fermiLog y ≤ log 2 := fun y hy => by
    refine log_le_log (add_pos one_pos (exp_pos _)) ?_
    linarith [exp_le_one_iff.2 (neg_nonpos.2 hy)]
  have flip : fermiLog x = fermiLog (-x) - x := by
    have h : 1 + exp (-x) = exp (-x) * (1 + exp x) := by
      rw [mul_add, ← exp_add, neg_add_cancel, exp_zero, mul_one, add_comm]
    rw [fermiLog, fermiLog, neg_neg, h,
      log_mul (exp_pos _).ne' (add_pos one_pos (exp_pos _)).ne', log_exp]
    ring
  rcases le_total 0 x with hx | hx
  · rw [max_eq_right (neg_nonpos.2 hx), sub_zero, abs_of_pos (fermiLog_pos x)]
    exact pos x hx
  · rw [max_eq_left (neg_nonneg.2 hx), flip, sub_neg_eq_add, sub_add_cancel,
      abs_of_pos (fermiLog_pos _)]
    exact pos _ (neg_nonneg.2 hx)

/-- `∫₀^∞ f(x + u) du = ln(1 + e^{-x})`. -/
theorem integral_fermi_add (x : ℝ) : ∫ u in Ioi (0 : ℝ), fermi (x + u) = fermiLog x := by
  have h : ∫ u in Ioi (0 : ℝ), fermi (x + u) = 0 - -fermiLog (x + 0) := by
    refine integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun u => -fermiLog (x + u))
      (fun u _ => ?_) ?_ ?_
    · exact ((hasDerivAt_fermiLog (x + u)).comp_const_add x u).neg.congr_deriv (neg_neg _)
    · refine ((integrableOn_exp_neg 0).const_mul (exp (-x))).mono'
        (continuous_fermi.comp (continuous_const.add continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun u => ?_)
      rw [norm_of_nonneg (fermi_pos _).le, ← exp_add, ← neg_add]
      exact fermi_le_exp_neg _
    · have := (tendsto_fermiLog_atTop.comp (tendsto_atTop_add_const_left atTop x tendsto_id)).neg
      rwa [neg_zero] at this
  rw [h, add_zero]
  ring

/-- **The integral of `f` over a plane**: `∫ f(x + c |q|²) d²q = (π/c) ln(1 + e^{-x})`. -/
theorem integral_fermi_plane (x : ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ q : Fin 2 → ℝ, fermi (x + c * radiusSq q) = π / c * fermiLog x := by
  have radial : ∫ q : Fin 2 → ℝ, fermi (x + c * radiusSq q)
      = (2 * π) • ∫ r in Ioi (0 : ℝ), r • fermi (x + c * r ^ 2) := by
    simp only [← radius_sq]
    exact integral_comp_radius_fin_two fun r => fermi (x + c * r ^ 2)
  have square : ∫ r in Ioi (0 : ℝ), r • fermi (x + c * r ^ 2)
      = (∫ s in Ioi (0 : ℝ), fermi (x + c * s)) / 2 := by
    rw [← integral_comp_rpow_Ioi_of_pos (g := fun s => fermi (x + c * s)) two_pos,
      ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    rw [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one, rpow_two, smul_eq_mul, smul_eq_mul]
    ring
  have scale : ∫ s in Ioi (0 : ℝ), fermi (x + c * s) = fermiLog x / c := by
    rw [integral_comp_mul_left_Ioi (fun u => fermi (x + u)) 0 hc, mul_zero, integral_fermi_add,
      smul_eq_mul, inv_mul_eq_div]
  rw [radial, square, scale, smul_eq_mul]
  ring

/-! ### The tail of the logarithm -/

/-- `∫ₐ^∞ ln(1 + e^{-x}) dx`. -/
noncomputable def fermiLogTail (a : ℝ) : ℝ := ∫ x in Ioi a, fermiLog x

theorem integral_exp_neg_two_mul (a : ℝ) :
    ∫ x in Ioi a, exp (-x) ^ 2 = exp (-a) ^ 2 / 2 := by
  have e : ∀ x : ℝ, exp (-x) ^ 2 = exp (-2 * x) := fun x => by
    rw [← exp_natCast_mul]
    ring_nf
  simp only [e]
  rw [integral_exp_mul_Ioi (by norm_num)]
  ring

theorem fermiLogTail_le (a : ℝ) : fermiLogTail a ≤ exp (-a) := by
  rw [← integral_exp_neg_Ioi a]
  exact setIntegral_mono (integrableOn_fermiLog a) (integrableOn_exp_neg a) fermiLog_le_exp_neg

theorem le_fermiLogTail (a : ℝ) : exp (-a) - exp (-a) ^ 2 / 4 ≤ fermiLogTail a := by
  have sq : IntegrableOn (fun x : ℝ => exp (-x) ^ 2) (Ioi a) := by
    refine (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) a).congr_fun (fun x _ => ?_)
      measurableSet_Ioi
    rw [← exp_natCast_mul]
    ring_nf
  have h := setIntegral_mono (s := Ioi a)
    ((integrableOn_exp_neg a).sub (sq.div_const 2)) (integrableOn_fermiLog a)
    exp_neg_sub_sq_le_fermiLog
  simp only [Pi.sub_apply] at h
  rw [integral_sub (integrableOn_exp_neg a) (sq.div_const 2), integral_exp_neg_Ioi,
    integral_div, integral_exp_neg_two_mul] at h
  unfold fermiLogTail
  linarith

theorem fermiLogTail_pos (a : ℝ) : 0 < fermiLogTail a := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun x => (fermiLog_pos x).le) (integrableOn_fermiLog a)).2 ?_
  have : Function.support fermiLog = univ :=
    eq_univ_of_forall fun x => (fermiLog_pos x).ne'
  simp [this]

theorem hasDerivAt_fermiLogTail (a : ℝ) : HasDerivAt fermiLogTail (-fermiLog a) a := by
  have split : ∀ b, fermiLogTail b = fermiLogTail 0 - ∫ x in (0 : ℝ)..b, fermiLog x := by
    intro b
    have h := intervalIntegral.integral_Ioi_sub_Ioi' (integrableOn_fermiLog 0)
      (integrableOn_fermiLog b)
    unfold fermiLogTail
    linarith
  rw [funext split]
  exact (continuous_fermiLog.integral_hasStrictDerivAt 0 a).hasDerivAt.const_sub _

/-- `ln(1 + e^{-a}) / ∫ₐ^∞ ln(1 + e^{-x}) → 1` as `a → ∞`. -/
theorem tendsto_fermiLog_div_tail :
    Tendsto (fun a => fermiLog a / fermiLogTail a) atTop (𝓝 1) := by
  have h0 := tendsto_exp_neg_atTop_nhds_zero
  have lower : Tendsto (fun a : ℝ => 1 - exp (-a) / 2) atTop (𝓝 1) := by
    simpa using (h0.div_const 2).const_sub 1
  have upper : Tendsto (fun a : ℝ => (1 - exp (-a) / 4)⁻¹) atTop (𝓝 1) := by
    have := ((h0.div_const 4).const_sub 1).inv₀ (by norm_num)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper ?_ ?_
  · refine Eventually.of_forall fun a => ?_
    rw [le_div_iff₀ (fermiLogTail_pos a)]
    have y0 := exp_pos (-a)
    have h1 := exp_neg_sub_sq_le_fermiLog a
    rcases le_total (exp (-a)) 2 with h | h
    · refine le_trans (mul_le_mul_of_nonneg_left (fermiLogTail_le a) (by linarith)) ?_
      linear_combination h1
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (fermiLogTail_pos a).le).trans
        (fermiLog_pos a).le
  · filter_upwards [eventually_ge_atTop 0] with a ha
    have y1 : exp (-a) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 ha)
    have y0 := exp_pos (-a)
    have pos : 0 < 1 - exp (-a) / 4 := by linarith
    rw [div_le_iff₀ (fermiLogTail_pos a), inv_mul_eq_div, le_div_iff₀ pos]
    refine (mul_le_mul_of_nonneg_right (fermiLog_le_exp_neg a) pos.le).trans ?_
    linear_combination le_fermiLogTail a

/-! ### With an exponential weight -/

private theorem integral_fermi_mul_exp {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    Integrable (fun x => exp (u * x) * fermi x) ∧
      ∫ x, exp (u * x) * fermi x = π / sin (π * u) := by
  obtain ⟨hi, hv⟩ := integrableOn_and_integral_rpow_div_one_add h0 h1
  have image : exp '' univ = Ioi (0 : ℝ) := by rw [image_univ, range_exp]
  have e : ∀ x : ℝ, |exp x| • (exp x ^ (u - 1) / (1 + exp x)) = exp (u * x) * fermi x := by
    intro x
    have pow : exp x * exp x ^ (u - 1) = exp (u * x) := by
      rw [← exp_mul, ← exp_add]
      ring_nf
    rw [abs_of_pos (exp_pos x), smul_eq_mul, fermi, ← mul_div_assoc, pow, add_comm,
      div_eq_mul_inv]
  have d : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt exp (exp x) univ x :=
    fun x _ => (hasDerivAt_exp x).hasDerivWithinAt
  constructor
  · have := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ d
      exp_injective.injOn (fun t : ℝ => t ^ (u - 1) / (1 + t))).1 (image ▸ hi)
    rw [integrableOn_univ] at this
    exact this.congr (ae_of_all _ e)
  · have := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ d
      exp_injective.injOn (fun t : ℝ => t ^ (u - 1) / (1 + t))
    rw [image, hv, setIntegral_univ] at this
    rw [this]
    exact integral_congr_ae (ae_of_all _ fun x => (e x).symm)

theorem integrable_fermiLog_mul_exp {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    Integrable fun x => fermiLog x * exp (u * x) := by
  have cont : Continuous fun x => fermiLog x * exp (u * x) :=
    continuous_fermiLog.mul (by fun_prop)
  have right : IntegrableOn (fun x => fermiLog x * exp (u * x)) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (sub_neg.2 h1) 0).mono' cont.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [norm_of_nonneg (mul_nonneg (fermiLog_pos x).le (exp_pos _).le)]
    refine (mul_le_mul_of_nonneg_right (fermiLog_le_exp_neg x) (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    ring_nf
  have left : IntegrableOn (fun x => fermiLog x * exp (u * x)) (Iic 0) := by
    have bound : IntegrableOn (fun x => (1 + 2 / u) * exp (u / 2 * x)) (Iic (0 : ℝ)) :=
      (integrableOn_exp_mul_Iic (half_pos h0) 0).const_mul _
    refine bound.mono' cont.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Iic).2 (ae_of_all _ fun x (hx : x ≤ 0) => ?_))
    rw [norm_of_nonneg (mul_nonneg (fermiLog_pos x).le (exp_pos _).le)]
    have small : fermiLog x ≤ 1 - x := by
      have h2 : 1 + exp (-x) ≤ 2 * exp (-x) := by
        linarith [one_le_exp (neg_nonneg.2 hx)]
      have h3 := log_le_log (add_pos one_pos (exp_pos (-x))) h2
      rw [log_mul two_ne_zero (exp_pos _).ne', log_exp] at h3
      unfold fermiLog
      linarith [log_two_lt_d9]
    have grow : 1 - x ≤ (1 + 2 / u) * exp (-(u / 2 * x)) := by
      have h4 := add_one_le_exp (-(u / 2 * x))
      have h5 : (1 + 2 / u) * (-(u / 2 * x) + 1) = 1 - x + 2 / u - u * x / 2 := by
        field_simp
        ring
      have h6 : 0 ≤ 2 / u := by positivity
      have h7 : u * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0.le hx
      have h8 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 + 2 / u by positivity)
      linarith
    refine (mul_le_mul_of_nonneg_right (small.trans grow) (exp_pos _).le).trans_eq ?_
    rw [mul_assoc, ← exp_add]
    ring_nf
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact left.union right

/-- `∫ ln(1 + e^{-x}) e^{ux} dx = π/(u sin πu)` for `0 < u < 1`. -/
theorem integral_fermiLog_mul_exp {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    ∫ x, fermiLog x * exp (u * x) = π / (u * sin (π * u)) := by
  obtain ⟨hi, hv⟩ := integral_fermi_mul_exp h0 h1
  have d : ∀ x : ℝ, HasDerivAt (fun x => exp (u * x) / u) (exp (u * x)) x := fun x => by
    have := (((hasDerivAt_id x).const_mul u).exp).div_const u
    simpa [h0.ne'] using this
  have parts := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fermiLog)
    (v := fun x => exp (u * x) / u) (u' := fun x => -fermi x) (v' := fun x => exp (u * x))
    (fun x _ => hasDerivAt_fermiLog x) (fun x _ => d x) (integrable_fermiLog_mul_exp h0 h1)
    ((hi.div_const u).neg.congr (ae_of_all _ fun x => by
      simp only [Pi.neg_apply, Pi.mul_apply]
      ring))
    (((integrable_fermiLog_mul_exp h0 h1).div_const u).congr (ae_of_all _ fun x => by
      simp only [Pi.mul_apply]
      ring))
  have e : ∀ x, -fermi x * (exp (u * x) / u) = -(exp (u * x) * fermi x / u) := fun x => by ring
  simp only [e, integral_neg, neg_neg, integral_div, hv] at parts
  rw [parts, div_div, mul_comm]

/-- For `u ≥ 1` the integral does not exist. -/
theorem not_integrable_fermiLog_mul_exp {u : ℝ} (hu : 1 ≤ u) :
    ¬ Integrable fun x => fermiLog x * exp (u * x) := by
  intro h
  have half : IntegrableOn (fun _ : ℝ => (1 / 2 : ℝ)) (Ioi 0) := by
    refine h.integrableOn.mono' aestronglyMeasurable_const
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x (hx : 0 < x) => ?_))
    have y1 : exp (-x) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 hx.le)
    have low : exp (-x) / 2 ≤ fermiLog x := by
      refine le_trans ?_ (exp_neg_sub_sq_le_fermiLog x)
      nlinarith [exp_pos (-x)]
    have grow : exp x ≤ exp (u * x) := exp_le_exp.2 (le_mul_of_one_le_left hx.le hu)
    have one : exp (-x) / 2 * exp x = 1 / 2 := by
      rw [div_mul_eq_mul_div, ← exp_add, neg_add_cancel, exp_zero]
    rw [norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), ← one]
    exact mul_le_mul low grow (exp_pos _).le (fermiLog_pos x).le
  rw [integrableOn_const_iff] at half
  simp at half

end PhysicsMath.Mathematics
