module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.CondensedMatter.QuantumPhaseTransitions.EnergyDensity
public import PhysicsMath.Mathematics.ParametricHolomorphic

/-!
# The second-order transition at `h = J`

The ground-state energy per site `e(J, h)`, `J > 0`, is real analytic in `h` away from `h = ±J`
and continuously differentiable for all `h`. Its second derivative diverges logarithmically,
`e''(h) = -(1/(π J)) log (J / |h - J|) + c + o(1)` as `h → J`, so that `e` is not twice
differentiable at `h = J`.

## Physical assumptions
Those of `Chain`.

## Main results
- `analyticAt_isingEnergyDensity`
- `hasDerivAt_isingEnergyDensity`, `contDiff_isingEnergyDensity`
- `exists_tendsto_second_deriv_add_log`: **the logarithmic singularity**
- `tendsto_second_deriv_atBot`, `not_differentiableAt_deriv_isingEnergyDensity`

## References
- P. Pfeuty, Ann. Phys. **57**, 79 (1970)
- S. Sachdev, *Quantum Phase Transitions*
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.QuantumPhaseTransitions

open Real Set Filter MeasureTheory intervalIntegral PhysicsMath.Mathematics
open scoped Topology Interval

variable {J h : ℝ}

/-- The squared dispersion as a sum of two squares. -/
theorem dispersion_eq_sq_add_sq (J h q : ℝ) :
    J ^ 2 + h ^ 2 - 2 * J * h * cos q = (h - J * cos q) ^ 2 + (J * sin q) ^ 2 := by
  linear_combination -(J ^ 2) * sin_sq_add_cos_sq q

/-- **The energy per site is analytic away from the critical points** `h = ±J`. -/
theorem analyticAt_isingEnergyDensity (hh : h ^ 2 ≠ J ^ 2) :
    AnalyticAt ℝ (isingEnergyDensity J) h := by
  set U : ℂ → ℝ → ℂ := fun z q =>
    (z - (J * cos q : ℝ)) ^ 2 + ((J * sin q : ℝ) : ℂ) ^ 2 with hU
  have hre : ∀ x q : ℝ, U x q = ((J ^ 2 + x ^ 2 - 2 * J * x * cos q : ℝ) : ℂ) := by
    intro x q
    rw [dispersion_eq_sq_add_sq, hU]
    push_cast
    ring
  have hpos : ∀ q, 0 < J ^ 2 + h ^ 2 - 2 * J * h * cos q := by
    intro q
    have h1 : 0 < (|h| - |J|) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr fun e => hh ((sq_eq_sq_iff_abs_eq_abs _ _).mpr e))
    have h2 : J * h * cos q ≤ |J| * |h| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul]
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_cos_le_one q)
    have h3 := sq_abs J
    have h4 := sq_abs h
    nlinarith
  have h1 := analyticAt_re_intervalIntegral_comp (U := U) (g := fun w => w ^ (1 / 2 : ℂ))
    (s := Complex.slitPlane) (a := 0) (b := π) (x₀ := h) (by
      rw [hU]
      unfold Function.uncurry
      fun_prop)
    (fun q => by
      rw [hU]
      exact ((differentiable_id.sub_const _).pow 2).add_const _)
    Complex.isOpen_slitPlane
    (differentiableOn_id.cpow_const fun w hw => hw)
    (fun q _ => by
      rw [hre]
      exact Complex.ofReal_mem_slitPlane.mpr (hpos q))
  refine (analyticAt_const (v := -π⁻¹)).mul h1 |>.congr (Eventually.of_forall fun x => ?_)
  have h2 : ∀ q, (U x q ^ (1 / 2 : ℂ)).re = √(J ^ 2 + x ^ 2 - 2 * J * x * cos q) := by
    intro q
    have h0 : 0 ≤ J ^ 2 + x ^ 2 - 2 * J * x * cos q := by
      rw [dispersion_eq_sq_add_sq]
      positivity
    rw [hre, sqrt_eq_rpow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow h0, Complex.ofReal_re]
  simp only [Pi.mul_apply, h2, isingEnergyDensity]
  ring

/-- The derivative `∂e/∂h = -(1/π) ∫₀^π (h - J cos q) / √(J² + h² - 2 J h cos q) dq`. -/
noncomputable def isingEnergySlope (J h : ℝ) : ℝ :=
  -(∫ q in (0 : ℝ)..π, (h - J * cos q) / √(J ^ 2 + h ^ 2 - 2 * J * h * cos q)) / π

private theorem ae_dispersion_ne_zero (hJ : J ≠ 0) (h : ℝ) :
    ∀ᵐ q : ℝ, q ∈ Ι 0 π → J ^ 2 + h ^ 2 - 2 * J * h * cos q ≠ 0 := by
  have h1 : ∀ᵐ q : ℝ, q ≠ π := by
    simp [ae_iff, measure_singleton]
  filter_upwards [h1] with q hq hmem
  rw [uIoc_of_le pi_pos.le] at hmem
  have hsin : 0 < sin q := sin_pos_of_pos_of_lt_pi hmem.1 (lt_of_le_of_ne hmem.2 hq)
  rw [dispersion_eq_sq_add_sq]
  exact (add_pos_of_nonneg_of_pos (sq_nonneg _)
    (sq_pos_of_ne_zero (mul_ne_zero hJ hsin.ne'))).ne'

private theorem abs_sub_div_sqrt_le (J h q : ℝ) :
    |(h - J * cos q) / √(J ^ 2 + h ^ 2 - 2 * J * h * cos q)| ≤ 1 := by
  rw [abs_div, abs_of_nonneg (sqrt_nonneg _)]
  refine div_le_one_of_le₀ (abs_le_sqrt ?_) (sqrt_nonneg _)
  rw [dispersion_eq_sq_add_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem hasDerivAt_sqrt_dispersion {q x : ℝ}
    (hne : J ^ 2 + x ^ 2 - 2 * J * x * cos q ≠ 0) :
    HasDerivAt (fun x => √(J ^ 2 + x ^ 2 - 2 * J * x * cos q))
      ((x - J * cos q) / √(J ^ 2 + x ^ 2 - 2 * J * x * cos q)) x := by
  have h1 : HasDerivAt (fun x => J ^ 2 + x ^ 2 - 2 * J * x * cos q)
      (2 * (x - J * cos q)) x := by
    have := ((hasDerivAt_pow 2 x).const_add (J ^ 2)).sub
      (((hasDerivAt_id x).const_mul (2 * J)).mul_const (cos q))
    exact this.congr_deriv (by push_cast; ring)
  refine (h1.sqrt hne).congr_deriv ?_
  rw [mul_div_mul_left _ _ two_ne_zero]

/-- **The energy per site is differentiable at every field**, also at the critical one. -/
theorem hasDerivAt_isingEnergyDensity (hJ : J ≠ 0) (h : ℝ) :
    HasDerivAt (isingEnergyDensity J) (isingEnergySlope J h) h := by
  have hcont : ∀ x : ℝ, Continuous fun q => √(J ^ 2 + x ^ 2 - 2 * J * x * cos q) := fun x => by
    fun_prop
  have hlip : ∀ q : ℝ, LipschitzWith 1 fun x => √(J ^ 2 + x ^ 2 - 2 * J * x * cos q) := by
    intro q
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [sqrt_dispersion_eq_norm, sqrt_dispersion_eq_norm, NNReal.coe_one, one_mul, Real.dist_eq,
      Real.dist_eq]
    refine (abs_norm_sub_norm_le _ _).trans_eq ?_
    rw [sub_sub_sub_cancel_right, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have key := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
    (F := fun x q => √(J ^ 2 + x ^ 2 - 2 * J * x * cos q))
    (F' := fun q => (h - J * cos q) / √(J ^ 2 + h ^ 2 - 2 * J * h * cos q))
    (x₀ := h) (s := Set.univ) (a := 0) (b := π) (bound := fun _ => 1) (μ := volume) univ_mem
    (Eventually.of_forall fun x => (hcont x).aestronglyMeasurable)
    ((hcont h).intervalIntegrable _ _)
    (by fun_prop : Measurable fun q =>
      (h - J * cos q) / √(J ^ 2 + h ^ 2 - 2 * J * h * cos q)).aestronglyMeasurable
    (Eventually.of_forall fun q _ => by simpa using hlip q)
    intervalIntegrable_const
    ((ae_dispersion_ne_zero hJ h).mono fun q hq hmem =>
      hasDerivAt_sqrt_dispersion (hq hmem))).2
  exact key.neg.div_const π

theorem continuous_isingEnergySlope (hJ : J ≠ 0) : Continuous (isingEnergySlope J) := by
  refine (continuous_iff_continuousAt.mpr fun h => ?_).neg.div_const π
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => 1)
    (Eventually.of_forall fun x => (by fun_prop : Measurable fun q =>
      (x - J * cos q) / √(J ^ 2 + x ^ 2 - 2 * J * x * cos q)).aestronglyMeasurable)
    (Eventually.of_forall fun x => Eventually.of_forall fun q _ => ?_)
    intervalIntegrable_const ((ae_dispersion_ne_zero hJ h).mono fun q hq hmem => ?_)
  · rw [Real.norm_eq_abs]
    exact abs_sub_div_sqrt_le J x q
  · have h0 : 0 ≤ J ^ 2 + h ^ 2 - 2 * J * h * cos q := by
      rw [dispersion_eq_sq_add_sq]
      positivity
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (sqrt_pos.mpr ?_).ne'
    exact lt_of_le_of_ne h0 (hq hmem).symm

/-- The energy per site is **continuously differentiable**. -/
theorem contDiff_isingEnergyDensity (hJ : J ≠ 0) : ContDiff ℝ 1 (isingEnergyDensity J) := by
  refine contDiff_one_iff_deriv.mpr
    ⟨fun h => (hasDerivAt_isingEnergyDensity hJ h).differentiableAt, ?_⟩
  rw [show deriv (isingEnergyDensity J) = isingEnergySlope J from
    funext fun h => (hasDerivAt_isingEnergyDensity hJ h).deriv]
  exact continuous_isingEnergySlope hJ

/-- The integral `∫₀^π J² sin² q / (J² + h² - 2 J h cos q)^(3/2) dq` of the second derivative. -/
private noncomputable def curvatureIntegral (J h : ℝ) : ℝ :=
  ∫ q in (0 : ℝ)..π, (J * sin q) ^ 2 / √(J ^ 2 + h ^ 2 - 2 * J * h * cos q) ^ 3

private theorem hasDerivAt_isingEnergySlope (hJ : 0 < J) (hh : 0 ≤ h) (hne : h ≠ J) :
    HasDerivAt (isingEnergySlope J) (-curvatureIntegral J h / π) h := by
  set δ := |h - J| / 2 with hδ
  have hδ0 : 0 < δ := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  -- the dispersion is bounded away from zero near `h`
  have hlow : ∀ x ∈ Metric.ball h δ, ∀ q : ℝ, δ ^ 2 ≤ J ^ 2 + x ^ 2 - 2 * J * x * cos q := by
    intro x hx q
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have h1 : δ ≤ abs (abs x - J) := by
      have h3 : abs (h - J) ≤ abs (h - abs x) + abs (abs x - J) := abs_sub_le _ _ _
      have h4 : abs (h - abs x) ≤ abs (x - h) := by
        have := abs_abs_sub_abs_le_abs_sub h x
        rwa [abs_of_nonneg hh, abs_sub_comm h x] at this
      rw [hδ] at hx ⊢
      linarith
    have h5 : δ ^ 2 ≤ (|x| - J) ^ 2 := by
      rw [← sq_abs (abs x - J)]
      exact pow_le_pow_left₀ hδ0.le h1 2
    have h6 : J * x * cos q ≤ J * |x| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hJ]
      exact mul_le_of_le_one_right (mul_nonneg hJ.le (abs_nonneg _)) (abs_cos_le_one q)
    have h7 := sq_abs x
    nlinarith
  have hcont : ∀ x : ℝ, Measurable fun q =>
      (x - J * cos q) / √(J ^ 2 + x ^ 2 - 2 * J * x * cos q) := fun x => by fun_prop
  have hderiv : ∀ q : ℝ, ∀ x ∈ Metric.ball h δ,
      HasDerivAt (fun x => (x - J * cos q) / √(J ^ 2 + x ^ 2 - 2 * J * x * cos q))
        ((J * sin q) ^ 2 / √(J ^ 2 + x ^ 2 - 2 * J * x * cos q) ^ 3) x := by
    intro q x hx
    have hR : 0 < J ^ 2 + x ^ 2 - 2 * J * x * cos q :=
      (pow_pos hδ0 2).trans_le (hlow x hx q)
    have h1 := ((hasDerivAt_id x).sub_const (J * cos q)).div
      (hasDerivAt_sqrt_dispersion (J := J) (q := q) hR.ne') (sqrt_pos.mpr hR).ne'
    refine h1.congr_deriv ?_
    have h2 := sq_sqrt hR.le
    have h3 := (sqrt_pos.mpr hR).ne'
    rw [dispersion_eq_sq_add_sq] at h2 h3 ⊢
    set r := √((x - J * cos q) ^ 2 + (J * sin q) ^ 2)
    simp only [id_eq]
    field_simp
    linear_combination h2
  have key := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x q => (x - J * cos q) / √(J ^ 2 + x ^ 2 - 2 * J * x * cos q))
    (F' := fun x q => (J * sin q) ^ 2 / √(J ^ 2 + x ^ 2 - 2 * J * x * cos q) ^ 3)
    (x₀ := h) (s := Metric.ball h δ) (a := 0) (b := π) (bound := fun _ => J ^ 2 / δ ^ 3)
    (μ := volume) (Metric.ball_mem_nhds h hδ0)
    (Eventually.of_forall fun x => (hcont x).aestronglyMeasurable)
    (IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const
      (hcont h).aestronglyMeasurable
      (Eventually.of_forall fun q => by
        dsimp only
        rw [Real.norm_eq_abs]
        exact abs_sub_div_sqrt_le J h q))
    (by fun_prop : Measurable fun q =>
      (J * sin q) ^ 2 / √(J ^ 2 + h ^ 2 - 2 * J * h * cos q) ^ 3).aestronglyMeasurable
    (Eventually.of_forall fun q _ x hx => by
      have h1 : δ ≤ √(J ^ 2 + x ^ 2 - 2 * J * x * cos q) := le_sqrt_of_sq_le (hlow x hx q)
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (pow_nonneg (sqrt_nonneg _) _))]
      refine div_le_div₀ (sq_nonneg _) ?_ (pow_pos hδ0 3) (pow_le_pow_left₀ hδ0.le h1 3)
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (sin_sq_le_one q))
    intervalIntegrable_const
    (Eventually.of_forall fun q _ x hx => hderiv q x hx)).2
  exact key.neg.div_const π

/-- The second derivative away from the critical field. -/
private theorem deriv_deriv_isingEnergyDensity (hJ : 0 < J) (hh : 0 ≤ h) (hne : h ≠ J) :
    deriv (deriv (isingEnergyDensity J)) h = -curvatureIntegral J h / π := by
  rw [show deriv (isingEnergyDensity J) = isingEnergySlope J from
    funext fun h => (hasDerivAt_isingEnergyDensity hJ.ne' h).deriv]
  exact (hasDerivAt_isingEnergySlope hJ hh hne).deriv

/-- The substitution `t = sin (q/2)`. -/
private theorem curvatureIntegral_eq (hJ : 0 < J) (hh : 0 ≤ h) (hne : h ≠ J) :
    curvatureIntegral J h = 8 * J ^ 2 * ∫ t in (0 : ℝ)..1,
      t ^ 2 * √(1 - t ^ 2) / √((h - J) ^ 2 + 4 * h * J * t ^ 2) ^ 3 := by
  have hpos : ∀ t : ℝ, 0 < (h - J) ^ 2 + 4 * h * J * t ^ 2 := fun t =>
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hh) hJ.le) (sq_nonneg t))
  set g : ℝ → ℝ := fun t =>
    t ^ 2 * √(1 - t ^ 2) / √((h - J) ^ 2 + 4 * h * J * t ^ 2) ^ 3 with hg
  have hgc : Continuous g := by
    rw [hg]
    refine Continuous.div (by fun_prop) (by fun_prop) fun t => pow_ne_zero _ ?_
    exact (sqrt_pos.mpr (hpos t)).ne'
  have hsub : ∫ q in (0 : ℝ)..π, g (sin (q / 2)) * (cos (q / 2) / 2)
      = ∫ t in (0 : ℝ)..1, g t := by
    have h1 := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π)
      (f := fun q => sin (q / 2)) (f' := fun q => cos (q / 2) / 2) (g := g)
      (fun q _ => by
        have := ((hasDerivAt_id q).div_const 2).sin
        exact this.congr_deriv (by simp only [id_eq]; ring))
      (by fun_prop) hgc
    simpa only [Function.comp_apply, zero_div, sin_zero, sin_pi_div_two] using h1
  rw [← hsub, curvatureIntegral, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun q hq => ?_
  rw [uIcc_of_le pi_pos.le] at hq
  have hc : 0 ≤ cos (q / 2) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [hq.1, pi_pos], by linarith [hq.2]⟩
  have h1 : √(1 - sin (q / 2) ^ 2) = cos (q / 2) := by
    rw [← cos_sq', sqrt_sq hc]
  have h2 : (h - J) ^ 2 + 4 * h * J * sin (q / 2) ^ 2 = J ^ 2 + h ^ 2 - 2 * J * h * cos q := by
    have h3 : cos q = 1 - 2 * sin (q / 2) ^ 2 := by
      conv_lhs => rw [show q = 2 * (q / 2) by ring]
      rw [cos_two_mul, cos_sq']
      ring
    rw [h3]
    ring
  have h4 : sin q = 2 * sin (q / 2) * cos (q / 2) := by
    conv_lhs => rw [show q = 2 * (q / 2) by ring]
    rw [sin_two_mul]
  simp only [hg, h1, h2]
  rw [h4]
  ring

/-- `∫₀¹ t² / (d² + a² t²)^(3/2) dt`. -/
private theorem integral_sq_div_sqrt_cube {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    ∫ t in (0 : ℝ)..1, t ^ 2 / √(d ^ 2 + a ^ 2 * t ^ 2) ^ 3
      = arsinh (a / d) / a ^ 3 - 1 / (a ^ 2 * √(d ^ 2 + a ^ 2)) := by
  have hpos : ∀ t : ℝ, 0 < d ^ 2 + a ^ 2 * t ^ 2 := fun t =>
    add_pos_of_pos_of_nonneg (pow_pos hd 2) (mul_nonneg (sq_nonneg a) (sq_nonneg t))
  have hderiv : ∀ t : ℝ, HasDerivAt
      (fun t => arsinh (a / d * t) / a ^ 3 - t / (a ^ 2 * √(d ^ 2 + a ^ 2 * t ^ 2)))
      (t ^ 2 / √(d ^ 2 + a ^ 2 * t ^ 2) ^ 3) t := by
    intro t
    set r := √(d ^ 2 + a ^ 2 * t ^ 2) with hr
    have hr0 : 0 < r := sqrt_pos.mpr (hpos t)
    have hr2 : r ^ 2 = d ^ 2 + a ^ 2 * t ^ 2 := sq_sqrt (hpos t).le
    have h1 : √(1 + (a / d * t) ^ 2) = r / d := by
      have : 1 + (a / d * t) ^ 2 = (r / d) ^ 2 := by
        rw [div_pow r, hr2]
        field_simp
      rw [this, sqrt_sq (div_nonneg hr0.le hd.le)]
    have h2 : HasDerivAt (fun t => d ^ 2 + a ^ 2 * t ^ 2) (a ^ 2 * (2 * t)) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (a ^ 2)).const_add (d ^ 2)
      exact this.congr_deriv (by push_cast; ring)
    have h3 := (h2.sqrt (hpos t).ne').const_mul (a ^ 2)
    have h4 := (((hasDerivAt_id t).const_mul (a / d)).arsinh).div_const (a ^ 3)
    have h5 := h4.sub ((hasDerivAt_id t).div h3 (mul_ne_zero (pow_ne_zero 2 ha.ne') hr0.ne'))
    refine h5.congr_deriv ?_
    simp only [id_eq, smul_eq_mul, mul_one, h1, ← hr]
    have := hr0.ne'
    have := ha.ne'
    have := hd.ne'
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)]
  · simp only [mul_one, one_pow, mul_zero, arsinh_zero, zero_div, sub_zero]
  · refine (Continuous.div (by fun_prop) (by fun_prop) fun t => pow_ne_zero _ ?_)
      |>.intervalIntegrable _ _
    exact (sqrt_pos.mpr (hpos t)).ne'

private theorem arsinh_div {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    arsinh (a / d) = log (a + √(d ^ 2 + a ^ 2)) - log d := by
  have h1 : √(1 + (a / d) ^ 2) = √(d ^ 2 + a ^ 2) / d := by
    have : 1 + (a / d) ^ 2 = (d ^ 2 + a ^ 2) / d ^ 2 := by
      field_simp
    rw [this, sqrt_div' _ (sq_nonneg d), sqrt_sq hd.le]
  rw [arsinh, h1, ← add_div,
    log_div (add_pos_of_pos_of_nonneg ha (sqrt_nonneg _)).ne' hd.ne']

/-- The curvature integral diverges as `(1/J) log (J / |h - J|)`. -/
private theorem exists_tendsto_curvatureIntegral_sub_log (hJ : 0 < J) :
    ∃ c : ℝ, Tendsto (fun h => curvatureIntegral J h - log (J / |h - J|) / J) (𝓝[≠] J) (𝓝 c) := by
  set A : ℝ → ℝ := fun h => √(4 * h * J) with hA
  set k : ℝ → ℝ := fun h => 8 * J ^ 2 / A h ^ 3 with hk
  set rest : ℝ → ℝ := fun h => ∫ t in (0 : ℝ)..1,
    t ^ 2 * (1 - √(1 - t ^ 2)) / √((h - J) ^ 2 + 4 * h * J * t ^ 2) ^ 3 with hrest
  have hAc : Continuous A := by
    rw [hA]
    fun_prop
  have hAJ : A J = 2 * J := by
    rw [hA]
    dsimp only
    rw [show 4 * J * J = (2 * J) ^ 2 by ring, sqrt_sq (by positivity)]
  have hkJ : k J = 1 / J := by
    rw [hk]
    dsimp only
    rw [hAJ]
    field_simp
    ring
  have hnear : ∀ᶠ h in 𝓝[≠] J, h ≠ J ∧ J / 4 ≤ h := by
    refine eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds ?_)
    exact eventually_ge_nhds (by linarith)
  -- the part that stays finite
  have hrestlim : Tendsto rest (𝓝[≠] J) (𝓝 (∫ t in (0 : ℝ)..1,
      t ^ 2 * (1 - √(1 - t ^ 2)) / √((J - J) ^ 2 + 4 * J * J * t ^ 2) ^ 3)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1 / J ^ 3)
      (Eventually.of_forall fun x => ?_) (hnear.mono fun x hx => ?_) intervalIntegrable_const
      (Eventually.of_forall fun t ht => ?_)
    · exact (by fun_prop : Measurable fun t =>
        t ^ 2 * (1 - √(1 - t ^ 2)) / √((x - J) ^ 2 + 4 * x * J * t ^ 2) ^ 3).aestronglyMeasurable
    · refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le zero_le_one] at ht
      have ht0 : 0 < t := ht.1
      have hw0 : 0 ≤ 1 - t ^ 2 := sub_nonneg.mpr (pow_le_one₀ ht0.le ht.2)
      have hsq : 1 - t ^ 2 ≤ √(1 - t ^ 2) := by
        refine le_sqrt_of_sq_le ?_
        have : 1 - t ^ 2 ≤ 1 := sub_le_self _ (sq_nonneg t)
        exact (sq _).trans_le (mul_le_of_le_one_left hw0 this)
      have hw1 : √(1 - t ^ 2) ≤ 1 := by
        rw [sqrt_le_one]
        exact sub_le_self _ (sq_nonneg t)
      have hlow : J * t ≤ √((x - J) ^ 2 + 4 * x * J * t ^ 2) := by
        refine le_sqrt_of_sq_le ?_
        have h1 : J * J ≤ 4 * x * J := mul_le_mul_of_nonneg_right (by linarith [hx.2]) hJ.le
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg t)
        linear_combination h2 + sq_nonneg (x - J)
      have hJt : 0 < J * t := mul_pos hJ ht0
      rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hw1))
        (pow_nonneg (sqrt_nonneg _) _))]
      refine (div_le_div₀ (pow_nonneg ht0.le 3) ?_ (pow_pos hJt 3)
        (pow_le_pow_left₀ hJt.le hlow 3)).trans_eq (by rw [mul_pow]; field_simp)
      have h3 : 1 - √(1 - t ^ 2) ≤ t := by
        have : t ^ 2 ≤ t := by
          rw [sq]
          exact mul_le_of_le_one_left ht0.le ht.2
        linarith
      exact (mul_le_mul_of_nonneg_left h3 (sq_nonneg t)).trans_eq (by ring)
    · rw [uIoc_of_le zero_le_one] at ht
      have hne : √((J - J) ^ 2 + 4 * J * J * t ^ 2) ^ 3 ≠ 0 := by
        refine pow_ne_zero _ (sqrt_pos.mpr ?_).ne'
        rw [sub_self, zero_pow two_ne_zero, zero_add]
        have := ht.1
        positivity
      exact ((by fun_prop : ContinuousAt (fun _ : ℝ => t ^ 2 * (1 - √(1 - t ^ 2))) J).div
        (by fun_prop : ContinuousAt
          (fun x : ℝ => √((x - J) ^ 2 + 4 * x * J * t ^ 2) ^ 3) J) hne).tendsto.mono_left
        nhdsWithin_le_nhds
  -- the logarithm
  have hklog : Tendsto (fun h => (k h - 1 / J) * log |h - J|) (𝓝[≠] J) (𝓝 0) := by
    have hkd : DifferentiableAt ℝ k J := by
      rw [hk, hA]
      have h4 : 4 * J * J ≠ 0 := by positivity
      refine (differentiableAt_const _).div (((differentiableAt_id.const_mul 4).mul_const J).sqrt
        h4 |>.pow 3) (pow_ne_zero _ (sqrt_pos.mpr (by positivity)).ne')
    have h1 := hasDerivAt_iff_tendsto_slope.mp hkd.hasDerivAt
    have h2 : Tendsto (fun h : ℝ => (h - J) * log (h - J)) (𝓝[≠] J) (𝓝 0) := by
      have h3 : Continuous fun h : ℝ => (h - J) * log (h - J) :=
        continuous_mul_log.comp (continuous_id.sub continuous_const)
      have := h3.tendsto J
      rw [sub_self, zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h4 := h1.mul h2
    rw [mul_zero] at h4
    refine h4.congr' (eventually_mem_nhdsWithin.mono fun x hx => ?_)
    have hx' : x - J ≠ 0 := sub_ne_zero.mpr hx
    dsimp only
    rw [slope_def_field, hkJ, log_abs]
    field_simp
  have hmain : Tendsto (fun h => k h * log (A h + √(|h - J| ^ 2 + A h ^ 2))
        - (k h - 1 / J) * log |h - J| - log J / J
        - 8 * J ^ 2 / (A h ^ 2 * √(|h - J| ^ 2 + A h ^ 2)) - 8 * J ^ 2 * rest h) (𝓝[≠] J)
      (𝓝 (1 / J * log (2 * J + √(|J - J| ^ 2 + (2 * J) ^ 2)) - 0 - log J / J
        - 8 * J ^ 2 / ((2 * J) ^ 2 * √(|J - J| ^ 2 + (2 * J) ^ 2))
        - 8 * J ^ 2 * ∫ t in (0 : ℝ)..1,
          t ^ 2 * (1 - √(1 - t ^ 2)) / √((J - J) ^ 2 + 4 * J * J * t ^ 2) ^ 3)) := by
    have hsq : √(|J - J| ^ 2 + (2 * J) ^ 2) = 2 * J := by
      rw [sub_self, abs_zero, zero_pow two_ne_zero, zero_add, sqrt_sq (by positivity)]
    have hA' : Tendsto A (𝓝[≠] J) (𝓝 (2 * J)) := hAJ ▸ (hAc.tendsto J).mono_left
      nhdsWithin_le_nhds
    have hR : Tendsto (fun h => √(|h - J| ^ 2 + A h ^ 2)) (𝓝[≠] J)
        (𝓝 √(|J - J| ^ 2 + (2 * J) ^ 2)) := by
      have h1 : Continuous fun h => √(|h - J| ^ 2 + A h ^ 2) := by fun_prop
      have := (h1.tendsto J).mono_left (nhdsWithin_le_nhds (s := {J}ᶜ))
      rwa [hAJ] at this
    have hk' : Tendsto k (𝓝[≠] J) (𝓝 (1 / J)) := by
      rw [← hkJ]
      refine (tendsto_const_nhds.div ((hAc.tendsto J).pow 3) ?_).mono_left nhdsWithin_le_nhds
      rw [hAJ]
      positivity
    have h2J : (2 * J) ^ 2 * √(|J - J| ^ 2 + (2 * J) ^ 2) ≠ 0 := by
      rw [hsq]
      positivity
    have hlogne : 2 * J + √(|J - J| ^ 2 + (2 * J) ^ 2) ≠ 0 := by
      rw [hsq]
      positivity
    exact (((((hk'.mul ((hA'.add hR).log hlogne)).sub hklog).sub tendsto_const_nhds).sub
      (tendsto_const_nhds.div ((hA'.pow 2).mul hR) h2J)).sub (hrestlim.const_mul _))
  refine ⟨_, hmain.congr' (hnear.mono fun x hx => ?_)⟩
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.2
  have hd : 0 < |x - J| := abs_pos.mpr (sub_ne_zero.mpr hx.1)
  have hAx : 0 < A x := sqrt_pos.mpr (by positivity)
  have hA2 : A x ^ 2 = 4 * x * J := sq_sqrt (by positivity)
  have hsplit : curvatureIntegral J x = 8 * J ^ 2
      * ((∫ t in (0 : ℝ)..1, t ^ 2 / √(|x - J| ^ 2 + A x ^ 2 * t ^ 2) ^ 3) - rest x) := by
    rw [curvatureIntegral_eq hJ hx0.le hx.1]
    have hne : ∀ t : ℝ, √((x - J) ^ 2 + 4 * x * J * t ^ 2) ^ 3 ≠ 0 := fun t =>
      pow_ne_zero _ (sqrt_pos.mpr (add_pos_of_pos_of_nonneg
        (sq_pos_of_ne_zero (sub_ne_zero.mpr hx.1))
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx0.le) hJ.le) (sq_nonneg t)))).ne'
    rw [hrest]
    dsimp only
    simp only [sq_abs, hA2]
    rw [← intervalIntegral.integral_sub]
    · congr 1
      exact intervalIntegral.integral_congr fun t _ => by ring
    · exact (Continuous.div (by fun_prop) (by fun_prop) hne).intervalIntegrable _ _
    · exact (Continuous.div (by fun_prop) (by fun_prop) hne).intervalIntegrable _ _
  dsimp only
  rw [hsplit, integral_sq_div_sqrt_cube hAx hd, arsinh_div hAx hd, log_div hJ.ne' hd.ne', hk]
  dsimp only
  ring

/-- **The logarithmic singularity** of the second derivative of the energy at `h = J`:
`e''(h) + log (J / |h - J|) / (π J)` has a finite limit. -/
theorem exists_tendsto_second_deriv_add_log (hJ : 0 < J) :
    ∃ c : ℝ, Tendsto (fun h => deriv (deriv (isingEnergyDensity J)) h
      + log (J / |h - J|) / (π * J)) (𝓝[≠] J) (𝓝 c) := by
  obtain ⟨c, hc⟩ := exists_tendsto_curvatureIntegral_sub_log hJ
  refine ⟨-c / π, (hc.neg.div_const π).congr' ?_⟩
  have h0 : ∀ᶠ h in 𝓝[≠] J, 0 ≤ h :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_ge_nhds hJ)
  filter_upwards [h0, eventually_mem_nhdsWithin] with h hh hne
  rw [deriv_deriv_isingEnergyDensity hJ hh hne]
  ring

/-- The second derivative of the energy tends to `-∞` at the critical field. -/
theorem tendsto_second_deriv_atBot (hJ : 0 < J) :
    Tendsto (deriv (deriv (isingEnergyDensity J))) (𝓝[≠] J) atBot := by
  obtain ⟨c, hc⟩ := exists_tendsto_second_deriv_add_log hJ
  have h1 : Tendsto (fun h => J / |h - J|) (𝓝[≠] J) atTop := by
    have h2 : Tendsto (fun h => |h - J|) (𝓝[≠] J) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono fun h hh =>
        abs_pos.mpr (sub_ne_zero.mpr hh)⟩
      have := (by fun_prop : Continuous fun h : ℝ => |h - J|).tendsto J
      rw [sub_self, abs_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa only [div_eq_mul_inv, Function.comp_def] using
      (tendsto_inv_nhdsGT_zero.comp h2).const_mul_atTop hJ
  have h3 := (tendsto_log_atTop.comp h1).atTop_div_const (mul_pos pi_pos hJ)
  refine (hc.add_atBot (tendsto_neg_atTop_atBot.comp h3)).congr fun h => ?_
  simp only [Function.comp_apply]
  ring

/-- **A second-order transition**: the energy per site is not twice differentiable at `h = J`. -/
theorem not_differentiableAt_deriv_isingEnergyDensity (hJ : 0 < J) :
    ¬DifferentiableAt ℝ (deriv (isingEnergyDensity J)) J := by
  intro hd
  have hslope : deriv (isingEnergyDensity J) = isingEnergySlope J :=
    funext fun h => (hasDerivAt_isingEnergyDensity hJ.ne' h).deriv
  have h1 : Tendsto (slope (deriv (isingEnergyDensity J)) J) (𝓝[>] J)
      (𝓝 (deriv (deriv (isingEnergyDensity J)) J)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).mono_left
      (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
  -- by the mean value theorem the slopes are values of the second derivative
  have h2 : Tendsto (slope (deriv (isingEnergyDensity J)) J) (𝓝[>] J) atBot := by
    refine tendsto_atBot.mpr fun M => ?_
    have h3 := (tendsto_second_deriv_atBot hJ).eventually_le_atBot M
    obtain ⟨ε, hε, h4⟩ := Metric.mem_nhdsWithin_iff.mp h3
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right J hε)] with x hx
    obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope (deriv (isingEnergyDensity J))
      (deriv (deriv (isingEnergyDensity J))) hx.1
      (by
        rw [hslope]
        exact (continuous_isingEnergySlope hJ.ne').continuousOn)
      (fun y hy => by
        have h5 := hasDerivAt_isingEnergySlope hJ (hJ.le.trans hy.1.le) hy.1.ne'
        rw [deriv_deriv_isingEnergyDensity hJ (hJ.le.trans hy.1.le) hy.1.ne', hslope]
        exact h5)
    rw [slope_def_field, ← he]
    refine h4 ⟨?_, hy.1.ne'⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
    linarith [hy.2, hx.2]
  exact not_tendsto_nhds_of_tendsto_atBot h2 _ h1

end PhysicsMath.CondensedMatter.QuantumPhaseTransitions
