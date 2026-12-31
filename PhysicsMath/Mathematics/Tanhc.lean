module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import PhysicsMath.Mathematics.HyperbolicBounds

/-!
# The functions `tanh x / x` and `log (cosh √y)`

`tanhc x = tanh x / x`, with `tanhc 0 = 1`, is positive, continuous, even and strictly decreasing
in `|x|`. The function `y ↦ log (cosh √y)` is analytic for `y ≥ 0`, also at `y = 0`, and its
derivative is `tanhc (√y) / 2`. It is defined with the power series `∑ yⁿ / (2n)!` of `cosh √y`,
which converges for every real `y`.

Pure analysis; no physical assumption is used.

## Main results
- `hasDerivAt_tanh`, `hasDerivAt_tanh_one_sub_sq`, `one_sub_tanh_sq`
- `strictAntiOn_tanhc`, `continuous_tanhc`, `abs_mul_tanhc_lt_one`
- `tanh_add`, `tanh_two_mul`, `strictMono_tanh`, `tanh_le_self`, `tanh_lt_self`,
  `abs_tanh_sub_tanh_le`
- `hasDerivAt_logCoshSqrt`, `analyticAt_logCoshSqrt`
- `deriv_deriv_logCoshSqrt_neg`, `deriv_deriv_logCoshSqrt_zero`
- the limits of `tanh`, `cosh` and `1 / cosh` at infinity
- `hasDerivAt_inv_cosh`, `hasDerivAt_mul_inv_cosh_mul`, `hasDerivAt_deriv_mul_inv_cosh_mul`
- `exists_sech_value_slope`, `lipschitzWith_tanh`, `tendsto_tanh_sub_div_cube`
-/

@[expose] public section

open Real Set Filter
open scoped Topology Nat

namespace PhysicsMath.Mathematics

/-! ### `tanh x / x` -/

/-- The derivative of `tanh`. -/
theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / cosh x ^ 2) x := by
  have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
  have he : Real.tanh = fun y => sinh y / cosh y := funext Real.tanh_eq_sinh_div_cosh
  rw [he]
  refine h.congr_deriv ?_
  rw [← sq, ← sq, cosh_sq_sub_sinh_sq]

theorem one_sub_tanh_sq (x : ℝ) : 1 - Real.tanh x ^ 2 = 1 / cosh x ^ 2 := by
  have := (cosh_pos x).ne'
  rw [tanh_eq_sinh_div_cosh]
  field_simp
  exact cosh_sq_sub_sinh_sq x

theorem contDiff_tanh {n : WithTop ℕ∞} : ContDiff ℝ n Real.tanh := by
  have he : Real.tanh = fun y => sinh y / cosh y := funext Real.tanh_eq_sinh_div_cosh
  rw [he]
  exact contDiff_sinh.div contDiff_cosh fun y => (cosh_pos y).ne'

/-- The derivative of `tanh` in terms of `tanh`. -/
theorem hasDerivAt_tanh_one_sub_sq (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x :=
  (hasDerivAt_tanh x).congr_deriv (one_sub_tanh_sq x).symm

/-- The derivative of `1 / cosh`. -/
theorem hasDerivAt_inv_cosh (x : ℝ) :
    HasDerivAt (fun x => (cosh x)⁻¹) (-Real.tanh x * (cosh x)⁻¹) x := by
  have c := (cosh_pos x).ne'
  refine ((hasDerivAt_cosh x).inv c).congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

theorem inv_cosh_sq (x : ℝ) : (cosh x)⁻¹ ^ 2 = 1 - Real.tanh x ^ 2 := by
  rw [one_sub_tanh_sq, one_div, inv_pow]

/-- The derivative of the profile `a sech (κx)`. -/
theorem hasDerivAt_mul_inv_cosh_mul (a κ x : ℝ) :
    HasDerivAt (fun x => a * (cosh (κ * x))⁻¹)
      (-(a * κ * Real.tanh (κ * x) * (cosh (κ * x))⁻¹)) x := by
  have u : HasDerivAt (fun x => κ * x) κ x := by simpa using (hasDerivAt_id x).const_mul κ
  refine (((hasDerivAt_inv_cosh _).comp x u).const_mul a).congr_deriv ?_
  ring

/-- The second derivative of the profile `a sech (κx)`. -/
theorem hasDerivAt_deriv_mul_inv_cosh_mul (a κ x : ℝ) :
    HasDerivAt (fun x => -(a * κ * Real.tanh (κ * x) * (cosh (κ * x))⁻¹))
      (a * κ ^ 2 * (cosh (κ * x))⁻¹ * (1 - 2 * (cosh (κ * x))⁻¹ ^ 2)) x := by
  have u : HasDerivAt (fun x => κ * x) κ x := by simpa using (hasDerivAt_id x).const_mul κ
  have t := (hasDerivAt_tanh_one_sub_sq _).comp x u
  have s := (hasDerivAt_inv_cosh _).comp x u
  refine ((t.const_mul (a * κ)).mul s).neg.congr_deriv ?_
  have h : Real.tanh (κ * x) ^ 2 = 1 - (cosh (κ * x))⁻¹ ^ 2 := by
    rw [inv_cosh_sq, sub_sub_cancel]
  simp only [Function.comp_apply]
  linear_combination 2 * a * κ ^ 2 * (cosh (κ * x))⁻¹ * h

/-- **A value and a slope of `η sech`**: if `0 < u ≤ η` and `w² = η²u² - u⁴`, then at some point
`x` the profile `η sech x` has the value `u`, and `t ↦ η sech (ηt + x)` the slope `w` at `0`. -/
theorem exists_sech_value_slope {η u w : ℝ} (hu : 0 < u) (huη : u ≤ η)
    (hw : w ^ 2 = η ^ 2 * u ^ 2 - u ^ 4) :
    ∃ x, η * (cosh x)⁻¹ = u ∧ -(η ^ 2 * Real.tanh x * (cosh x)⁻¹) = w := by
  have hη : 0 < η := hu.trans_le huη
  set a := Real.arcosh (η / u) with ha
  have h1 : 1 ≤ η / u := (one_le_div hu).2 huη
  have ca : cosh a = η / u := Real.cosh_arcosh h1
  have ta : 0 ≤ Real.tanh a := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_nonneg (sinh_nonneg_iff.2 (Real.arcosh_nonneg h1)) (cosh_pos _).le
  have val : η * (cosh a)⁻¹ = u := by
    rw [ca]
    field_simp
  have slope : η ^ 2 * Real.tanh a * (cosh a)⁻¹ = |w| := by
    have n : 0 ≤ η ^ 2 * Real.tanh a * (cosh a)⁻¹ :=
      mul_nonneg (mul_nonneg (sq_nonneg _) ta) (inv_nonneg.2 (cosh_pos _).le)
    rw [← abs_of_nonneg n, ← sq_eq_sq_iff_abs_eq_abs, hw, ← val]
    have t2 : Real.tanh a ^ 2 = 1 - (cosh a)⁻¹ ^ 2 := by rw [inv_cosh_sq, sub_sub_cancel]
    rw [mul_pow, mul_pow, t2]
    ring
  rcases le_total 0 w with h | h
  · refine ⟨-a, by rw [cosh_neg, val], ?_⟩
    rw [Real.tanh_neg, cosh_neg, mul_neg, neg_mul, neg_neg, slope, abs_of_nonneg h]
  · exact ⟨a, val, by rw [slope, abs_of_nonpos h, neg_neg]⟩

/-- The derivative of `tanh` as the square of `1 / cosh`. -/
theorem hasDerivAt_tanh_inv_cosh_sq (x : ℝ) : HasDerivAt Real.tanh ((cosh x)⁻¹ ^ 2) x :=
  (hasDerivAt_tanh_one_sub_sq x).congr_deriv (inv_cosh_sq x).symm

theorem continuous_tanh : Continuous Real.tanh :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_tanh x).continuousAt

/-- The addition theorem of `tanh`. -/
theorem tanh_add (x y : ℝ) :
    Real.tanh (x + y) = (Real.tanh x + Real.tanh y) / (1 + Real.tanh x * Real.tanh y) := by
  have hx := (cosh_pos x).ne'
  have hy := (cosh_pos y).ne'
  have h : cosh x * cosh y + sinh x * sinh y ≠ 0 := by
    rw [← cosh_add]
    exact (cosh_pos _).ne'
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, sinh_add, cosh_add]
  field_simp

theorem tanh_two_mul (x : ℝ) :
    Real.tanh (2 * x) = 2 * Real.tanh x / (1 + Real.tanh x ^ 2) := by
  rw [two_mul, tanh_add, ← two_mul, ← sq]

theorem strictMono_tanh : StrictMono Real.tanh :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_tanh x).deriv]
    have := cosh_pos x
    positivity

/-- **`tanh` changes by at most `2 tanh(|x - y| / 2)`** between `x` and `y`: the change is largest
if the two points lie symmetrically about `0`. -/
theorem abs_tanh_sub_tanh_le (x y : ℝ) : |tanh x - tanh y| ≤ 2 * tanh (|x - y| / 2) := by
  wlog hyx : y ≤ x generalizing x y with H
  · rw [abs_sub_comm, abs_sub_comm x]
    exact H y x (le_of_not_ge hyx)
  obtain ⟨a, m, hx, hy⟩ : ∃ a m : ℝ, x = m + a ∧ y = m - a :=
    ⟨(x - y) / 2, (x + y) / 2, by ring, by ring⟩
  have ha : 0 ≤ a := by linarith
  have hd : |x - y| / 2 = a := by
    rw [abs_of_nonneg (sub_nonneg.2 hyx), hx, hy]
    ring
  rw [abs_of_nonneg (sub_nonneg.2 (strictMono_tanh.monotone hyx)), hd, hx, hy]
  have hc1 := cosh_pos (m + a)
  have hc2 := cosh_pos (m - a)
  have hca := cosh_pos a
  have hdiff : tanh (m + a) - tanh (m - a) = sinh (2 * a) / (cosh (m + a) * cosh (m - a)) := by
    have e : 2 * a = (m + a) - (m - a) := by ring
    rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, div_sub_div _ _ hc1.ne' hc2.ne', e,
      sinh_sub (m + a) (m - a)]
  have hprod : cosh a ^ 2 ≤ cosh (m + a) * cosh (m - a) := by
    have e : cosh (m + a) * cosh (m - a) = cosh a ^ 2 + sinh m ^ 2 := by
      rw [cosh_add, cosh_sub]
      linear_combination (cosh a ^ 2) * cosh_sq_sub_sinh_sq m
        + (sinh m ^ 2) * cosh_sq_sub_sinh_sq a
    rw [e]
    linarith [sq_nonneg (sinh m)]
  rw [hdiff, sinh_two_mul, tanh_eq_sinh_div_cosh]
  refine (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg zero_le_two
    (sinh_nonneg_iff.2 ha)) hca.le) (pow_pos hca 2) hprod).trans_eq ?_
  field_simp

/-- `tanh x → 1` as `x → ∞`. -/
theorem tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have h : Real.tanh = fun x => 1 - 2 / (exp (2 * x) + 1) := by
    funext x
    have he : exp (2 * x) = exp x * exp x := by rw [two_mul, exp_add]
    have := exp_pos x
    rw [Real.tanh_eq, exp_neg, he]
    field_simp
    ring
  have h2 : Tendsto (fun x : ℝ => exp (2 * x) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop two_pos))
  rw [h]
  simpa using (h2.const_div_atTop 2).const_sub 1

/-- `tanh x / x`, continued by `1` at `x = 0`. -/
noncomputable def tanhc : ℝ → ℝ := dslope Real.tanh 0

@[simp] theorem tanhc_zero : tanhc 0 = 1 := by
  rw [tanhc, dslope_same, (hasDerivAt_tanh 0).deriv]
  simp

theorem tanhc_of_ne_zero {x : ℝ} (hx : x ≠ 0) : tanhc x = Real.tanh x / x := by
  rw [tanhc, dslope_of_ne _ hx, slope_def_field, Real.tanh_zero, sub_zero, sub_zero]

theorem mul_tanhc (x : ℝ) : x * tanhc x = Real.tanh x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [tanhc_of_ne_zero hx, mul_div_cancel₀ _ hx]

theorem tanhc_neg (x : ℝ) : tanhc (-x) = tanhc x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [neg_zero]
  · rw [tanhc_of_ne_zero hx, tanhc_of_ne_zero (neg_ne_zero.2 hx), Real.tanh_neg, neg_div_neg_eq]

theorem tanhc_abs (x : ℝ) : tanhc |x| = tanhc x := by
  rcases abs_choice x with h | h <;> rw [h]
  exact tanhc_neg x

theorem continuous_tanhc : Continuous tanhc := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · exact continuousAt_dslope_same.2 (hasDerivAt_tanh 0).differentiableAt
  · exact (continuousAt_dslope_of_ne hx).2 (hasDerivAt_tanh x).continuousAt

theorem hasDerivAt_tanhc {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt tanhc ((1 / cosh x ^ 2 * x - Real.tanh x) / x ^ 2) x := by
  have h := (hasDerivAt_tanh x).div (hasDerivAt_id x) hx
  simp only [id, mul_one] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  exact tanhc_of_ne_zero hy

theorem deriv_tanhc_neg {x : ℝ} (hx : 0 < x) : deriv tanhc x < 0 := by
  rw [(hasDerivAt_tanhc hx.ne').deriv]
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  have hc := cosh_pos x
  have h : x < sinh x * cosh x := by
    have h2 : 2 * x < sinh (2 * x) := self_lt_sinh_iff.2 (by linarith)
    rw [sinh_two_mul] at h2
    linarith
  have he : 1 / cosh x ^ 2 * x - Real.tanh x = (x - sinh x * cosh x) / cosh x ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  rw [he]
  exact div_neg_of_neg_of_pos (sub_neg.2 h) (by positivity)

/-- `tanh x / x` is strictly decreasing for `x ≥ 0`. -/
theorem strictAntiOn_tanhc : StrictAntiOn tanhc (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) continuous_tanhc.continuousOn fun x hx => ?_
  rw [interior_Ici] at hx
  exact deriv_tanhc_neg hx

theorem tanhc_pos (x : ℝ) : 0 < tanhc x := by
  rw [← tanhc_abs]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' : 0 < |x| := abs_pos.2 hx
  rw [tanhc_of_ne_zero hx'.ne', Real.tanh_eq_sinh_div_cosh]
  exact div_pos (div_pos (sinh_pos_iff.2 hx') (cosh_pos _)) hx'

theorem tanhc_le_one (x : ℝ) : tanhc x ≤ 1 := by
  rw [← tanhc_abs, ← tanhc_zero]
  exact strictAntiOn_tanhc.antitoneOn self_mem_Ici (abs_nonneg x) (abs_nonneg x)

theorem abs_mul_tanhc_lt_one (x : ℝ) : |x| * tanhc x < 1 := by
  rw [← tanhc_abs, mul_tanhc]
  exact Real.tanh_lt_one _

/-- `tanh x ≤ x` for `x ≥ 0`. -/
theorem tanh_le_self {x : ℝ} (hx : 0 ≤ x) : Real.tanh x ≤ x := by
  rw [← mul_tanhc]
  exact mul_le_of_le_one_right hx (tanhc_le_one x)

/-- `tanh x < x` for `x > 0`. -/
theorem tanh_lt_self {x : ℝ} (hx : 0 < x) : Real.tanh x < x := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos x)]
  exact sinh_lt_mul_cosh hx

/-! ### `log (cosh √y)` -/

/-- The power series of `cosh √y`. -/
noncomputable def coshSqrtSeries : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ fun n => ((2 * n)! : ℝ)⁻¹

/-- `∑ yⁿ / (2n)!`, which is `cosh √y` for `y ≥ 0`. -/
noncomputable def coshSqrt : ℝ → ℝ := coshSqrtSeries.sum

theorem radius_coshSqrtSeries : coshSqrtSeries.radius = ⊤ := by
  refine coshSqrtSeries.radius_eq_top_of_summable_norm fun r => ?_
  refine (Real.summable_pow_div_factorial (r : ℝ)).of_nonneg_of_le (fun n => by positivity)
    fun n => ?_
  have hn : (‖coshSqrtSeries n‖ : ℝ) = ((2 * n)! : ℝ)⁻¹ := by
    rw [coshSqrtSeries, FormalMultilinearSeries.ofScalars_norm, norm_inv, Real.norm_natCast]
  rw [hn, inv_mul_eq_div]
  gcongr
  omega

theorem hasFPowerSeriesOnBall_coshSqrt : HasFPowerSeriesOnBall coshSqrt coshSqrtSeries 0 ⊤ := by
  have h := coshSqrtSeries.hasFPowerSeriesOnBall (by rw [radius_coshSqrtSeries]; simp)
  rwa [radius_coshSqrtSeries] at h

theorem analyticAt_coshSqrt (y : ℝ) : AnalyticAt ℝ coshSqrt y :=
  hasFPowerSeriesOnBall_coshSqrt.analyticAt_of_mem (by simp)

theorem coshSqrt_sq (t : ℝ) : coshSqrt (t ^ 2) = cosh t := by
  rw [coshSqrt, coshSqrtSeries, ← FormalMultilinearSeries.ofScalarsSum,
    FormalMultilinearSeries.ofScalars_sum_eq, Real.cosh_eq_tsum]
  exact tsum_congr fun n => by rw [smul_eq_mul, ← pow_mul, inv_mul_eq_div]

theorem coshSqrt_of_nonneg {y : ℝ} (hy : 0 ≤ y) : coshSqrt y = cosh √y := by
  rw [← coshSqrt_sq, sq_sqrt hy]

theorem coshSqrt_pos {y : ℝ} (hy : 0 ≤ y) : 0 < coshSqrt y := by
  rw [coshSqrt_of_nonneg hy]
  exact cosh_pos _

theorem iteratedDeriv_coshSqrt_zero (n : ℕ) :
    iteratedDeriv n coshSqrt 0 = n ! / (2 * n)! := by
  have h := hasFPowerSeriesOnBall_coshSqrt.factorial_smul 1 n
  rw [← iteratedDeriv_eq_iteratedFDeriv] at h
  rw [← h, coshSqrtSeries, FormalMultilinearSeries.ofScalars_apply_eq]
  simp [div_eq_mul_inv]

/-- `log (cosh √y)`, analytic for `y ≥ 0`. -/
noncomputable def logCoshSqrt (y : ℝ) : ℝ := log (coshSqrt y)

theorem logCoshSqrt_sq (t : ℝ) : logCoshSqrt (t ^ 2) = log (cosh t) := by
  rw [logCoshSqrt, coshSqrt_sq]

theorem analyticAt_logCoshSqrt {y : ℝ} (hy : 0 ≤ y) : AnalyticAt ℝ logCoshSqrt y :=
  (analyticAt_coshSqrt y).log (coshSqrt_pos hy)

/-- **The derivative of `log (cosh √y)`** is `tanh √y / (2 √y)`, and `1/2` at `y = 0`. -/
theorem hasDerivAt_logCoshSqrt {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt logCoshSqrt (tanhc √y / 2) y := by
  have hpos : EqOn (deriv logCoshSqrt) (fun y => tanhc √y / 2) (Ioi 0) := by
    intro x (hx : 0 < x)
    have hs : √x ≠ 0 := (sqrt_pos.2 hx).ne'
    have h := ((hasDerivAt_cosh √x).comp x (hasDerivAt_sqrt hx.ne')).log (cosh_pos √x).ne'
    have he : logCoshSqrt =ᶠ[𝓝 x] fun z => log (cosh √z) := by
      filter_upwards [Ioi_mem_nhds hx] with z hz
      rw [logCoshSqrt, coshSqrt_of_nonneg (mem_Ioi.1 hz).le]
    rw [(h.congr_of_eventuallyEq he).deriv, Function.comp_apply]
    beta_reduce
    rw [tanhc_of_ne_zero hs,
      Real.tanh_eq_sinh_div_cosh]
    field_simp
  have hcl : EqOn (deriv logCoshSqrt) (fun y => tanhc √y / 2) (Ici 0) := by
    refine hpos.of_subset_closure (fun x hx => ?_) ?_ Ioi_subset_Ici_self (by rw [closure_Ioi])
    · exact (analyticAt_logCoshSqrt hx).deriv.continuousAt.continuousWithinAt
    · exact ((continuous_tanhc.comp continuous_sqrt).div_const 2).continuousOn
  have h := (analyticAt_logCoshSqrt hy).differentiableAt.hasDerivAt
  rwa [hcl hy] at h

/-- At `y = 0` the second derivative of `log (cosh √y)` is `-1/6`. -/
theorem deriv_deriv_logCoshSqrt_zero : deriv (deriv logCoshSqrt) 0 = -(1 / 6) := by
  have h0 : coshSqrt 0 = 1 := by
    have := coshSqrt_sq 0
    rwa [zero_pow two_ne_zero, cosh_zero] at this
  have h1 : deriv coshSqrt 0 = 1 / 2 := by
    rw [← iteratedDeriv_one, iteratedDeriv_coshSqrt_zero]
    norm_num [Nat.factorial]
  have h2 : deriv (deriv coshSqrt) 0 = 1 / 12 := by
    have := iteratedDeriv_coshSqrt_zero 2
    rw [iteratedDeriv_succ, iteratedDeriv_one] at this
    rw [this]
    norm_num [Nat.factorial]
  have he : deriv logCoshSqrt =ᶠ[𝓝 0] fun y => deriv coshSqrt y / coshSqrt y := by
    have : ∀ᶠ y in 𝓝 (0 : ℝ), 0 < coshSqrt y :=
      (analyticAt_coshSqrt 0).continuousAt.eventually (lt_mem_nhds (by rw [h0]; exact one_pos))
    filter_upwards [this] with y hy
    exact ((analyticAt_coshSqrt y).differentiableAt.hasDerivAt.log hy.ne').deriv
  have h := ((analyticAt_coshSqrt 0).deriv.differentiableAt.hasDerivAt).div
    (analyticAt_coshSqrt 0).differentiableAt.hasDerivAt (by rw [h0]; exact one_ne_zero)
  have h3 : HasDerivAt (fun y => deriv coshSqrt y / coshSqrt y) _ 0 := h
  rw [he.deriv_eq, h3.deriv, h0, h1, h2]
  norm_num

/-- `log (cosh √y)` is strictly concave: its second derivative is negative for every `y ≥ 0`. -/
theorem deriv_deriv_logCoshSqrt_neg {y : ℝ} (hy : 0 ≤ y) : deriv (deriv logCoshSqrt) y < 0 := by
  rcases hy.eq_or_lt with rfl | hy'
  · rw [deriv_deriv_logCoshSqrt_zero]
    norm_num
  have hs : 0 < √y := sqrt_pos.2 hy'
  have he : deriv logCoshSqrt =ᶠ[𝓝 y] fun z => tanhc √z / 2 := by
    filter_upwards [Ioi_mem_nhds hy'] with z hz
    exact (hasDerivAt_logCoshSqrt (mem_Ioi.1 hz).le).deriv
  have h := ((hasDerivAt_tanhc hs.ne').differentiableAt.hasDerivAt.comp y
    (hasDerivAt_sqrt hy'.ne')).div_const 2
  simp only [Function.comp_apply] at h
  rw [he.deriv_eq, h.deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (deriv_tanhc_neg hs) (by positivity)) two_pos

/-! ### Limits at infinity -/

theorem tendsto_cosh_atTop : Tendsto cosh atTop atTop := by
  refine tendsto_atTop_mono (fun x => ?_) (tendsto_exp_atTop.atTop_div_const two_pos)
  rw [cosh_eq]
  have := (exp_pos (-x)).le
  linarith

theorem tendsto_inv_cosh_atTop : Tendsto (fun x => (cosh x)⁻¹) atTop (𝓝 0) :=
  tendsto_cosh_atTop.inv_tendsto_atTop

theorem tendsto_inv_cosh_atBot : Tendsto (fun x => (cosh x)⁻¹) atBot (𝓝 0) := by
  have h := tendsto_inv_cosh_atTop.comp tendsto_neg_atBot_atTop
  simpa only [Function.comp_def, cosh_neg] using h

theorem tendsto_tanh_atBot : Tendsto tanh atBot (𝓝 (-1)) := by
  have h := (tendsto_tanh_atTop.comp tendsto_neg_atBot_atTop).neg
  simpa only [Function.comp_def, tanh_neg, neg_neg] using h

/-- `tanh` is Lipschitz with the constant `1`. -/
theorem lipschitzWith_tanh : LipschitzWith 1 Real.tanh := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x => (hasDerivAt_tanh x).differentiableAt)
    fun x => ?_
  rw [(hasDerivAt_tanh x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one,
    Real.norm_of_nonneg (by positivity), div_le_one (pow_pos (cosh_pos x) 2)]
  exact one_le_pow₀ (one_le_cosh x)

/-- `tanh y = y - y³/3 + o(y³)`. -/
theorem tendsto_tanh_sub_div_cube :
    Tendsto (fun y => (Real.tanh y - y) / y ^ 3) (𝓝[>] 0) (𝓝 (-(1 / 3))) := by
  have slope : Tendsto (fun y => Real.tanh y / y) (𝓝[>] 0) (𝓝 1) := by
    have d : HasDerivAt Real.tanh 1 0 := by simpa using hasDerivAt_tanh 0
    refine (d.tendsto_slope_zero_right).congr fun y => ?_
    rw [zero_add, Real.tanh_zero, sub_zero, smul_eq_mul, inv_mul_eq_div]
  have left : ∀ {f : ℝ → ℝ}, Continuous f → f 0 = 0 → Tendsto f (𝓝[>] 0) (𝓝 0) :=
    fun {f} hf h0 => by
      have := (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rwa [h0] at this
  refine HasDerivAt.lhopital_zero_nhdsGT (f' := fun y => -Real.tanh y ^ 2)
    (g' := fun y => 3 * y ^ 2) (Eventually.of_forall fun y => ?_)
    (Eventually.of_forall fun y => ?_) ?_
    (left (continuous_tanh.sub continuous_id) (by simp)) (left (continuous_pow 3) (by simp)) ?_
  · refine ((hasDerivAt_tanh_one_sub_sq y).sub (hasDerivAt_id y)).congr_deriv ?_
    ring
  · simpa using hasDerivAt_pow 3 y
  · exact eventually_mem_nhdsWithin.mono fun y (hy : 0 < y) => by positivity
  · have h := ((slope.pow 2).div_const 3).neg
    rw [one_pow] at h
    refine h.congr fun y => ?_
    rw [div_pow]
    ring

end PhysicsMath.Mathematics
