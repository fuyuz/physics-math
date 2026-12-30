module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.Gamma
public import PhysicsMath.Mathematics.CosineLaplace
public import PhysicsMath.Mathematics.RiemannSum
public import PhysicsMath.Mathematics.WalkKernel

/-!
# Long times of the symmetric walk on the integers

Bounds and limits of `walkKernel τ 0`, the probability to be at the start, and of its derivative.
Also the limit of the sums over the angles `2πm/N`. Pure analysis; no physical assumption is used.

## Main results
- `hasDerivAt_walkKernel_zero`
- `walkKernel_zero_le`, `abs_walkSlope_le`
- `tendsto_sqrt_mul_walkKernel_zero`, `tendsto_rpow_mul_walkSlope`
- `tendsto_sum_angles`
-/

@[expose] public section

open Finset Real Filter MeasureTheory intervalIntegral Set
open scoped Topology

namespace PhysicsMath.Mathematics

/-- The derivative in `τ` of `walkKernel τ 0`. -/
noncomputable def walkSlope (τ : ℝ) : ℝ :=
  -(π⁻¹ * ∫ θ in (0 : ℝ)..π, (1 - cos θ) * exp (-τ * (1 - cos θ)))

@[fun_prop]
theorem continuous_walkKernel (k : ℤ) : Continuous fun τ => walkKernel τ k := by
  unfold walkKernel
  refine continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _)
  unfold Function.uncurry
  fun_prop

@[fun_prop]
theorem continuous_walkSlope : Continuous walkSlope := by
  unfold walkSlope
  refine (continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _)).neg
  unfold Function.uncurry
  fun_prop

theorem hasDerivAt_walkKernel_zero (τ : ℝ) :
    HasDerivAt (fun τ => walkKernel τ 0) (walkSlope τ) τ := by
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := π) (F := fun τ θ => exp (-τ * (1 - cos θ)))
    (F' := fun τ θ => -((1 - cos θ) * exp (-τ * (1 - cos θ)))) (x₀ := τ)
    (bound := fun _ => 2 * exp (2 * (|τ| + 1))) (Metric.ball_mem_nhds τ one_pos)
    (Eventually.of_forall fun x => (by fun_prop : Continuous _).aestronglyMeasurable)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    (by fun_prop : Continuous _).aestronglyMeasurable
    (Eventually.of_forall fun θ _ x hx => ?_) intervalIntegrable_const
    (Eventually.of_forall fun θ _ x _ => ?_)).2
  · have h' := h.const_mul π⁻¹
    simp only [intervalIntegral.integral_neg, mul_neg] at h'
    refine h'.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simp [walkKernel]
  · have hc0 : 0 ≤ 1 - cos θ := sub_nonneg.2 (cos_le_one _)
    have hc2 : 1 - cos θ ≤ 2 := by linarith [neg_one_le_cos θ]
    have hx' : |x| ≤ |τ| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hx
      have := abs_sub_abs_le_abs_sub x τ
      linarith
    rw [norm_neg, norm_mul, Real.norm_of_nonneg hc0, Real.norm_of_nonneg (exp_pos _).le]
    refine mul_le_mul hc2 (exp_le_exp.2 ?_) (exp_pos _).le zero_le_two
    have h1 : -x * (1 - cos θ) ≤ |x| * (1 - cos θ) :=
      mul_le_mul_of_nonneg_right (neg_le_abs x) hc0
    have h2 : |x| * (1 - cos θ) ≤ (|τ| + 1) * 2 :=
      mul_le_mul hx' hc2 hc0 (by positivity)
    linarith
  · have h := (((hasDerivAt_id x).neg).mul_const (1 - cos θ)).exp
    simp only [id, Pi.neg_apply, neg_one_mul] at h
    exact h.congr_deriv (by ring)

theorem walkKernel_zero_eq (τ : ℝ) :
    walkKernel τ 0 = π⁻¹ * ∫ θ in (0 : ℝ)..π, exp (-τ * (1 - cos θ)) := by
  simp [walkKernel]

theorem walkKernel_zero_nonneg (τ : ℝ) : 0 ≤ walkKernel τ 0 := by
  rw [walkKernel_zero_eq]
  exact mul_nonneg (inv_nonneg.2 pi_pos.le)
    (integral_nonneg pi_pos.le fun _ _ => (exp_pos _).le)

/-- `|q_τ(k)| ≤ q_τ(0)`. -/
theorem abs_walkKernel_le (τ : ℝ) (k : ℤ) : |walkKernel τ k| ≤ walkKernel τ 0 := by
  rw [walkKernel_zero_eq, walkKernel, abs_mul, abs_of_nonneg (inv_nonneg.2 pi_pos.le)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 pi_pos.le)
  refine (abs_integral_le_integral_abs pi_pos.le).trans (integral_mono_on pi_pos.le
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _) fun θ _ => ?_)
  rw [abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_left (exp_pos _).le (abs_cos_le_one _)

/-- `q_τ(0) ≤ 1/√τ`. -/
theorem walkKernel_zero_le {τ : ℝ} (hτ : 0 < τ) : walkKernel τ 0 ≤ 1 / √τ := by
  have hb : (0 : ℝ) < 2 / π ^ 2 * τ := by positivity
  have h1 : ∫ θ in (0 : ℝ)..π, exp (-τ * (1 - cos θ))
      ≤ ∫ θ in Ioi (0 : ℝ), exp (-(2 / π ^ 2 * τ) * θ ^ 2) := by
    rw [integral_of_le pi_pos.le]
    refine (setIntegral_mono_on
      ((by fun_prop : Continuous fun θ => exp (-τ * (1 - cos θ))).integrableOn_Ioc)
      ((integrable_exp_neg_mul_sq hb).integrableOn) measurableSet_Ioc fun θ hθ => ?_).trans
      (setIntegral_mono_set (integrable_exp_neg_mul_sq hb).integrableOn
        (Eventually.of_forall fun _ => (exp_pos _).le)
        (Eventually.of_forall fun _ hx => Ioc_subset_Ioi_self hx))
    have hc := cos_le_one_sub_mul_cos_sq (x := θ) (by
      rw [abs_of_nonneg hθ.1.le]; exact hθ.2)
    have h := mul_le_mul_of_nonneg_left
      (show 2 / π ^ 2 * θ ^ 2 ≤ 1 - cos θ by linarith) hτ.le
    refine exp_le_exp.2 ?_
    rw [neg_mul, neg_mul, neg_le_neg_iff, mul_right_comm, mul_comm]
    exact h
  rw [integral_gaussian_Ioi] at h1
  have e : √(π / (2 / π ^ 2 * τ)) = π * √π / (√2 * √τ) := by
    rw [show π / (2 / π ^ 2 * τ) = π ^ 2 * π / (2 * τ) by field_simp,
      sqrt_div (by positivity), sqrt_mul (by positivity), sqrt_sq pi_pos.le,
      sqrt_mul zero_le_two]
  rw [e] at h1
  rw [walkKernel_zero_eq]
  refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 pi_pos.le)).trans ?_
  have h2 : √π ≤ 2 * √2 := by
    have : √π ≤ √(2 ^ 2 * 2) := sqrt_le_sqrt (by linarith [pi_le_four])
    rwa [sqrt_mul (by positivity), sqrt_sq zero_le_two] at this
  have e2 : π⁻¹ * (π * √π / (√2 * √τ) / 2) = √π / (2 * √2) * (1 / √τ) := by
    have := pi_pos.ne'
    field_simp
  rw [e2]
  refine mul_le_of_le_one_left (by positivity) ?_
  rw [div_le_one (by positivity)]
  exact h2

/-- `|q'_τ(0)| ≤ 2/(τ √τ)`. -/
theorem abs_walkSlope_le {τ : ℝ} (hτ : 0 < τ) : |walkSlope τ| ≤ 2 / (τ * √τ) := by
  have hint : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 π := fun f hf =>
    hf.intervalIntegrable _ _
  have h0 : 0 ≤ ∫ θ in (0 : ℝ)..π, (1 - cos θ) * exp (-τ * (1 - cos θ)) :=
    integral_nonneg pi_pos.le fun θ _ =>
      mul_nonneg (sub_nonneg.2 (cos_le_one _)) (exp_pos _).le
  have hle : ∫ θ in (0 : ℝ)..π, (1 - cos θ) * exp (-τ * (1 - cos θ))
      ≤ ∫ θ in (0 : ℝ)..π, 1 / τ * exp (-(τ / 2) * (1 - cos θ)) := by
    refine integral_mono_on pi_pos.le (hint _ (by fun_prop)) (hint _ (by fun_prop)) fun θ _ => ?_
    set c := 1 - cos θ with hc
    have h1 : τ / 2 * c ≤ exp (τ / 2 * c - 1) := by
      have := add_one_le_exp (τ / 2 * c - 1)
      linarith
    have h2 : τ * c ≤ exp (τ / 2 * c) := by
      have he : 2 ≤ exp 1 := by
        have := add_one_le_exp (1 : ℝ)
        linarith
      rw [exp_sub, le_div_iff₀ (exp_pos _)] at h1
      have h0 : 0 ≤ τ / 2 * c := mul_nonneg (by positivity) (sub_nonneg.2 (cos_le_one _))
      nlinarith [mul_le_mul_of_nonneg_left he h0]
    have e : exp (-τ * c) = exp (-(τ / 2) * c) * (exp (τ / 2 * c))⁻¹ := by
      rw [← exp_neg, ← exp_add]; congr 1; ring
    rw [e, one_div_mul_eq_div, le_div_iff₀ hτ]
    have h3 : τ * c * (exp (τ / 2 * c))⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (exp_pos _), one_mul]
      exact h2
    calc c * (exp (-(τ / 2) * c) * (exp (τ / 2 * c))⁻¹) * τ
        = exp (-(τ / 2) * c) * (τ * c * (exp (τ / 2 * c))⁻¹) := by ring
      _ ≤ exp (-(τ / 2) * c) := mul_le_of_le_one_right (exp_pos _).le h3
  rw [walkSlope, abs_neg, abs_of_nonneg (mul_nonneg (inv_nonneg.2 pi_pos.le) h0)]
  refine (mul_le_mul_of_nonneg_left hle (inv_nonneg.2 pi_pos.le)).trans ?_
  rw [intervalIntegral.integral_const_mul, mul_left_comm, ← walkKernel_zero_eq]
  refine (mul_le_mul_of_nonneg_left (walkKernel_zero_le (half_pos hτ)) (by positivity)).trans ?_
  have h2 : √2 ≤ 2 := by
    have : √2 ≤ √(2 ^ 2) := sqrt_le_sqrt (by norm_num)
    rwa [sqrt_sq zero_le_two] at this
  have e : 1 / τ * (1 / √(τ / 2)) = √2 / (τ * √τ) := by
    rw [sqrt_div hτ.le]
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_right h2 (by positivity)

private theorem integral_Ioi_gaussian_half :
    ∫ u in Ioi (0 : ℝ), exp (-(u ^ 2 / 2)) = √(2 * π) / 2 := by
  have h := integral_gaussian_Ioi (1 / 2)
  rw [show π / (1 / 2) = 2 * π by ring] at h
  rw [← h]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by
    congr 1
    ring

private theorem integral_Ioi_sq_mul_gaussian_half :
    ∫ u in Ioi (0 : ℝ), u ^ 2 / 2 * exp (-(u ^ 2 / 2)) = √(2 * π) / 4 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := 1 / 2) two_pos
    (by norm_num) (by norm_num)
  have hG : Gamma ((2 + 1) / 2) = √π / 2 := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
      Gamma_one_half_eq]
    ring
  have hb : (1 / 2 : ℝ) ^ (-((2 : ℝ) + 1) / 2) = 2 * √2 := by
    rw [one_div, inv_rpow zero_le_two, ← rpow_neg zero_le_two,
      show -(-((2 : ℝ) + 1) / 2) = 1 + 1 / 2 by norm_num, rpow_add two_pos, rpow_one,
      ← sqrt_eq_rpow]
  rw [hG, hb] at h
  have e : ∫ u in Ioi (0 : ℝ), u ^ 2 / 2 * exp (-(u ^ 2 / 2))
      = 1 / 2 * ∫ x in Ioi (0 : ℝ), x ^ (2 : ℝ) * exp (-(1 / 2) * x ^ (2 : ℝ)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    have e2 : u ^ (2 : ℝ) = u ^ 2 := by exact_mod_cast rpow_natCast u 2
    have e3 : -(1 / 2) * u ^ 2 = -(u ^ 2 / 2) := by ring
    rw [e2, e3]
    ring
  rw [e, h, sqrt_mul zero_le_two]
  ring

/-- `√τ q_τ(0) → 1/√(2π)`. -/
theorem tendsto_sqrt_mul_walkKernel_zero :
    Tendsto (fun τ => √τ * walkKernel τ 0) atTop (𝓝 (1 / √(2 * π))) := by
  have h := (tendsto_integral_one_sub_cos_pow (f := fun _ => (1 : ℝ)) continuous_const
    0).const_mul π⁻¹
  simp only [pow_zero, one_mul, integral_Ioi_gaussian_half] at h
  have e : π⁻¹ * (√(2 * π) / 2) = 1 / √(2 * π) := by
    have hp := pi_pos.ne'
    have hs : √(2 * π) ≠ 0 := by positivity
    have hsq : √(2 * π) * √(2 * π) = 2 * π := mul_self_sqrt (by positivity)
    have e2 : √(π * 2) = √(2 * π) := by rw [mul_comm]
    field_simp
    rw [e2]
    linear_combination hsq
  rw [e] at h
  refine h.congr fun τ => ?_
  rw [walkKernel_zero_eq]
  ring

/-- `τ √τ q'_τ(0) → -1/(2√(2π))`. -/
theorem tendsto_rpow_mul_walkSlope :
    Tendsto (fun τ => τ * √τ * walkSlope τ) atTop (𝓝 (-(1 / (2 * √(2 * π))))) := by
  have h := ((tendsto_integral_one_sub_cos_pow (f := fun _ => (1 : ℝ)) continuous_const
    1).const_mul π⁻¹).neg
  simp only [pow_one, one_mul, mul_one, integral_Ioi_sq_mul_gaussian_half] at h
  have e : π⁻¹ * (√(2 * π) / 4) = 1 / (2 * √(2 * π)) := by
    have hp := pi_pos.ne'
    have hs : √(2 * π) ≠ 0 := by positivity
    have hsq : √(2 * π) * √(2 * π) = 2 * π := mul_self_sqrt (by positivity)
    have e2 : √(π * 2) = √(2 * π) := by rw [mul_comm]
    field_simp
    rw [e2]
    linear_combination 2 * hsq
  rw [e] at h
  refine h.congr fun τ => ?_
  rw [walkSlope]
  ring

/-- The mean of a continuous, even, `2π`-periodic function over the angles `2πm/N` tends to its
mean over `[0, π]`. -/
theorem tendsto_sum_angles {f : ℝ → ℝ} (hf : Continuous f) (hsym : ∀ θ, f (2 * π - θ) = f θ) :
    Tendsto (fun N : ℕ => (∑ m ∈ range N, f (2 * π * m / N)) / N) atTop
      (𝓝 (π⁻¹ * ∫ θ in (0 : ℝ)..π, f θ)) := by
  have h := tendsto_cubeRiemannSum (d := 1) (f := fun y => f (2 * π * y 0)) (by fun_prop)
  have hint : ∫ y in Icc (0 : Fin 1 → ℝ) 1, f (2 * π * y 0)
      = ∫ x in (0 : ℝ)..1, f (2 * π * x) := by
    have hmp := volume_preserving_funUnique (Fin 1) ℝ
    have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Icc 0 1
        = Icc (0 : Fin 1 → ℝ) 1 := by
      ext y
      simp [Pi.le_def, Fin.forall_fin_one]
    rw [integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ← hmp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _), hpre]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    rw [MeasurableEquiv.funUnique_apply, Fin.default_eq_zero]
  have e : ∫ x in (0 : ℝ)..1, f (2 * π * x) = π⁻¹ * ∫ θ in (0 : ℝ)..π, f θ := by
    rw [integral_comp_mul_left _ (by positivity : (2 * π : ℝ) ≠ 0), mul_zero, mul_one,
      ← integral_add_adjacent_intervals (hf.intervalIntegrable 0 π)
        (hf.intervalIntegrable π (2 * π))]
    have h2 : ∫ θ in π..(2 * π), f θ = ∫ θ in (0 : ℝ)..π, f θ := by
      have h3 := integral_comp_sub_left f (2 * π) (a := 0) (b := π)
      have e1 : (2 : ℝ) * π - π = π := by ring
      rw [e1, sub_zero] at h3
      rw [← h3]
      exact integral_congr fun θ _ => hsym θ
    rw [h2, smul_eq_mul, mul_inv]
    ring
  rw [hint, e] at h
  refine h.congr fun N => ?_
  rw [pow_one, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin N)) _ _ fun x => ?_
  rw [Equiv.funUnique_apply, Fin.default_eq_zero, mul_div_assoc]

end PhysicsMath.Mathematics
