module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.Mathematics.SphereZonal

/-!
# The Langevin function

The mean of `z` for the weight `e^{xz}` on `[-1, 1]` is `L(x) = coth x - 1/x`. Its derivative is
the variance of `z`, hence positive, with `L'(0) = 1/3`. By Archimedes' theorem it is also the
mean of `n·e` over the sphere with the weight `e^{x n·e}`. Pure mathematics; no physical assumption
is used.

## Main definitions
- `expMoment k x`: `∫_{-1}^{1} z^k e^{xz} dz`
- `langevin x`: `coth x - 1/x`, with the value `0` at `0`

## Main results
- `integral_mul_exp_eq_langevin`: `∫ z e^{xz} = L(x) ∫ e^{xz}`
- `integral_sphere_exp`, `integral_sphere_exp_mul`: the integrals over the sphere
- `strictMono_langevin`, `hasDerivAt_langevin_zero`, `tendsto_langevin_atTop`
-/

@[expose] public section

open Real MeasureTheory Set Filter intervalIntegral Matrix
open scoped Topology

namespace PhysicsMath.Mathematics

/-- The moment `∫_{-1}^{1} z^k e^{xz} dz`. -/
noncomputable def expMoment (k : ℕ) (x : ℝ) : ℝ := ∫ z in (-1 : ℝ)..1, z ^ k * exp (x * z)

/-- The **Langevin function** `coth x - 1/x`. At `0` the formula has the value `0` in Lean, which
is the limit. -/
noncomputable def langevin (x : ℝ) : ℝ := cosh x / sinh x - x⁻¹

@[simp]
theorem langevin_zero : langevin 0 = 0 := by simp [langevin]

theorem hasDerivAt_expMoment (k : ℕ) (x : ℝ) :
    HasDerivAt (expMoment k) (expMoment (k + 1) x) x := by
  have hc : ∀ (j : ℕ) (y : ℝ), Continuous fun z : ℝ => z ^ j * exp (y * z) :=
    fun j y => by fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun y z => z ^ k * exp (y * z)) (F' := fun y z => z ^ (k + 1) * exp (y * z))
    (bound := fun _ => exp (|x| + 1)) (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun y => (hc k y).aestronglyMeasurable)
    ((hc k x).intervalIntegrable _ _) (hc (k + 1) x).aestronglyMeasurable
    (ae_of_all _ fun z hz y hy => ?_) intervalIntegrable_const
    (ae_of_all _ fun z _ y _ => ?_)).2
  · rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
    have hz1 : |z| ≤ 1 := abs_le.2 ⟨hz.1.le, hz.2⟩
    have hy1 : |y| ≤ |x| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hy
      linarith [abs_sub_abs_le_abs_sub y x]
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_exp]
    refine (mul_le_of_le_one_left (exp_pos _).le (pow_le_one₀ (abs_nonneg _) hz1)).trans
      (exp_le_exp.2 ((le_abs_self _).trans ?_))
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hz1).trans hy1
  · exact ((((hasDerivAt_id y).mul_const z).exp).const_mul (z ^ k)).congr_deriv (by
      simp only [id_eq, one_mul, pow_succ]; ring)

theorem expMoment_zero_pos (x : ℝ) : 0 < expMoment 0 x :=
  intervalIntegral_pos_of_pos (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun z => by simpa using exp_pos (x * z)) (by norm_num)

private theorem expMoment_one_zero : expMoment 1 0 = 0 := by simp [expMoment]

theorem expMoment_zero_of_ne {x : ℝ} (hx : x ≠ 0) : expMoment 0 x = 2 * sinh x / x := by
  have h : ∀ z : ℝ, HasDerivAt (fun z => exp (x * z) / x) (exp (x * z)) z := fun z =>
    ((((hasDerivAt_id z).const_mul x).exp).div_const x).congr_deriv (by
      simp only [id_eq, mul_one]; field_simp)
  simp only [expMoment, pow_zero, one_mul]
  rw [integral_eq_sub_of_hasDerivAt (fun z _ => h z)
    (Continuous.intervalIntegrable (by fun_prop) _ _), sinh_eq, mul_one, mul_neg_one]
  field_simp

private theorem expMoment_one_of_ne {x : ℝ} (hx : x ≠ 0) :
    expMoment 1 x = 2 * cosh x / x - 2 * sinh x / x ^ 2 := by
  have h : ∀ z : ℝ, HasDerivAt (fun z => exp (x * z) * (z / x - 1 / x ^ 2)) (z * exp (x * z)) z :=
    fun z => ((((hasDerivAt_id z).const_mul x).exp).mul
      (((hasDerivAt_id z).div_const x).sub_const (1 / x ^ 2))).congr_deriv (by
        simp only [id_eq, mul_one]; field_simp; ring)
  simp only [expMoment, pow_one]
  rw [integral_eq_sub_of_hasDerivAt (fun z _ => h z)
    (Continuous.intervalIntegrable (by fun_prop) _ _), sinh_eq, cosh_eq, mul_one, mul_neg_one]
  field_simp
  ring

/-- `∫ z e^{xz} dz = L(x) ∫ e^{xz} dz`: the Langevin function is the mean of `z`. -/
theorem integral_mul_exp_eq_langevin (x : ℝ) : expMoment 1 x = langevin x * expMoment 0 x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [expMoment_one_zero, langevin_zero, zero_mul]
  have hs : sinh x ≠ 0 := sinh_ne_zero.2 hx
  rw [expMoment_one_of_ne hx, expMoment_zero_of_ne hx, langevin]
  field_simp

theorem langevin_eq_div (x : ℝ) : langevin x = expMoment 1 x / expMoment 0 x := by
  rw [integral_mul_exp_eq_langevin, mul_div_cancel_right₀ _ (expMoment_zero_pos x).ne']

/-- The derivative of the Langevin function is the variance of `z`. -/
theorem hasDerivAt_langevin (x : ℝ) :
    HasDerivAt langevin (expMoment 2 x / expMoment 0 x - langevin x ^ 2) x := by
  have h := (hasDerivAt_expMoment 1 x).div (hasDerivAt_expMoment 0 x) (expMoment_zero_pos x).ne'
  have he : langevin = fun y => expMoment 1 y / expMoment 0 y := funext langevin_eq_div
  rw [he]
  refine h.congr_deriv ?_
  have := (expMoment_zero_pos x).ne'
  field_simp

/-- `L'(0) = 1/3`. -/
theorem hasDerivAt_langevin_zero : HasDerivAt langevin (1 / 3) 0 := by
  refine (hasDerivAt_langevin 0).congr_deriv ?_
  have h0 : expMoment 0 0 = 2 := by norm_num [expMoment]
  have h2 : expMoment 2 0 = 2 / 3 := by norm_num [expMoment]
  rw [h0, h2, langevin_zero]
  norm_num

/-- **The Langevin function increases strictly.** -/
theorem strictMono_langevin : StrictMono langevin := by
  refine strictMono_of_hasDerivAt_pos (fun x => hasDerivAt_langevin x) fun x => ?_
  have h0 := expMoment_zero_pos x
  -- the variance is the integral of a square
  have hvar : 0 < ∫ z in (-1 : ℝ)..1, (z - langevin x) ^ 2 * exp (x * z) := by
    have hc : Continuous fun z : ℝ => (z - langevin x) ^ 2 * exp (x * z) := by fun_prop
    obtain ⟨c, hc1, hne⟩ : ∃ c ∈ Icc (-1 : ℝ) 1, c ≠ langevin x := by
      rcases eq_or_ne (langevin x) 0 with h | h
      · exact ⟨1, by norm_num, by rw [h]; norm_num⟩
      · exact ⟨0, by norm_num, h.symm⟩
    exact integral_pos (by norm_num) hc.continuousOn (fun z _ => by positivity)
      ⟨c, hc1, mul_pos (by have := sub_ne_zero.2 hne; positivity) (exp_pos _)⟩
  have hexp : ∫ z in (-1 : ℝ)..1, (z - langevin x) ^ 2 * exp (x * z)
      = expMoment 2 x - 2 * langevin x * expMoment 1 x + langevin x ^ 2 * expMoment 0 x := by
    have h : ∀ z : ℝ, (z - langevin x) ^ 2 * exp (x * z) = z ^ 2 * exp (x * z)
        - 2 * langevin x * (z ^ 1 * exp (x * z)) + langevin x ^ 2 * (z ^ 0 * exp (x * z)) :=
      fun z => by ring
    simp only [h, expMoment]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hexp, integral_mul_exp_eq_langevin] at hvar
  rw [sub_pos, lt_div_iff₀ h0]
  linarith

theorem continuous_langevin : Continuous langevin :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_langevin x).continuousAt

theorem langevin_lt_one (x : ℝ) : langevin x < 1 := by
  have h : 0 < ∫ z in (-1 : ℝ)..1, (1 - z) * exp (x * z) := by
    refine integral_pos (by norm_num) (Continuous.continuousOn (by fun_prop))
      (fun z hz => mul_nonneg (by linarith [hz.2]) (exp_pos _).le)
      ⟨0, by norm_num, by norm_num⟩
  have he : ∫ z in (-1 : ℝ)..1, (1 - z) * exp (x * z) = expMoment 0 x - expMoment 1 x := by
    simp only [sub_mul, one_mul, expMoment, pow_zero, pow_one]
    rw [intervalIntegral.integral_sub]
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [he, sub_pos] at h
  rwa [langevin_eq_div, div_lt_one (expMoment_zero_pos x)]

/-- `L` is odd. -/
theorem langevin_neg (x : ℝ) : langevin (-x) = -langevin x := by
  simp only [langevin, cosh_neg, sinh_neg, inv_neg, div_neg]
  ring

theorem neg_one_lt_langevin (x : ℝ) : -1 < langevin x := by
  have := langevin_lt_one (-x)
  rw [langevin_neg] at this
  linarith

/-- `L(x) → 1` for large `x`. -/
theorem tendsto_langevin_atTop : Tendsto langevin atTop (𝓝 1) := by
  have h2 : Tendsto (fun x : ℝ => exp (-x) * exp (-x)) atTop (𝓝 0) := by
    simpa using tendsto_exp_neg_atTop_nhds_zero.mul tendsto_exp_neg_atTop_nhds_zero
  have hq : Tendsto (fun x : ℝ => (1 + exp (-x) * exp (-x)) / (1 - exp (-x) * exp (-x)) - x⁻¹)
      atTop (𝓝 ((1 + 0) / (1 - 0) - 0)) :=
    ((h2.const_add 1).div (h2.const_sub 1) (by norm_num)).sub tendsto_inv_atTop_zero
  simp only [add_zero, sub_zero, div_one] at hq
  refine hq.congr fun x => ?_
  have h : exp (-x) = (exp x)⁻¹ := exp_neg x
  rw [langevin, cosh_eq, sinh_eq, h]
  have := (exp_pos x).ne'
  congr 1
  rw [div_div_div_cancel_right₀ two_ne_zero,
    ← mul_div_mul_left (exp x + (exp x)⁻¹) (exp x - (exp x)⁻¹) (inv_ne_zero this)]
  congr 1 <;> field_simp

/-- Every number in `[0, 1)` is a value of the Langevin function at a nonnegative point. -/
theorem exists_langevin_eq {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) : ∃ x, 0 ≤ x ∧ langevin x = y := by
  obtain ⟨b, hb, hb0⟩ := ((tendsto_langevin_atTop.eventually_const_lt h1).and
    (eventually_ge_atTop 0)).exists
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc hb0 continuous_langevin.continuousOn
    (⟨by rwa [langevin_zero], hb.le⟩ : y ∈ Icc (langevin 0) (langevin b))
  exact ⟨x, hx.1, hxy⟩

/-! ### Integrals over the sphere -/

/-- `∫ e^{x n·e} dn = 2π ∫ e^{xz} dz` for a unit vector `e`. -/
theorem integral_sphere_exp {e : Space3} (he : e ⬝ᵥ e = 1) (x : ℝ) :
    ∫ n, exp (x * (n ⬝ᵥ e)) ∂sphereMeasure 3 = 2 * π * expMoment 0 x := by
  rw [integral_sphere_zonal he (f := fun z => exp (x * z)) (by fun_prop)]
  simp [expMoment]

/-- `∫ e^{x n·e} (n·v) dn = (e·v) 2π ∫ z e^{xz} dz` for a unit vector `e`. -/
theorem integral_sphere_exp_mul {e : Space3} (he : e ⬝ᵥ e = 1) (x : ℝ) (v : Space3) :
    ∫ n, exp (x * (n ⬝ᵥ e)) * (n ⬝ᵥ v) ∂sphereMeasure 3
      = (e ⬝ᵥ v) * (2 * π * expMoment 1 x) := by
  rw [integral_sphere_zonal_mul he v (f := fun z => exp (x * z)) (by fun_prop)]
  simp [expMoment, mul_comm]

end PhysicsMath.Mathematics
