module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Laplace's method for `e^{-τ(1 - cos θ)}` at the end point

For a continuous `f` on `[0, π]`, `τ^{n+1/2} ∫_0^π (1 - cos θ)^n f(θ) e^{-τ(1 - cos θ)} dθ` tends
to `f(0) ∫_0^∞ (u²/2)^n e^{-u²/2} du`. Pure analysis; no physical assumption is used.

## Main results
- `tendsto_integral_one_sub_cos_pow`
-/

@[expose] public section

open Real Filter MeasureTheory intervalIntegral Set
open scoped Topology

namespace PhysicsMath.Mathematics

theorem one_sub_cos_eq_sinc (x : ℝ) : 1 - cos x = x ^ 2 / 2 * sinc (x / 2) ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have h : cos x = 1 - 2 * sin (x / 2) ^ 2 := by
    have h1 := cos_two_mul (x / 2)
    rw [mul_div_cancel₀ x (two_ne_zero' ℝ)] at h1
    linear_combination h1 + 2 * sin_sq_add_cos_sq (x / 2)
  rw [sinc_of_ne_zero (div_ne_zero hx two_ne_zero), h]
  field_simp
  ring

/-- **Laplace's method at an end point** for the exponent `-τ(1 - cos θ)`. -/
theorem tendsto_integral_one_sub_cos_pow {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) :
    Tendsto (fun τ : ℝ => τ ^ n * √τ
        * ∫ θ in (0 : ℝ)..π, (1 - cos θ) ^ n * f θ * exp (-τ * (1 - cos θ))) atTop
      (𝓝 (f 0 * ∫ u in Ioi (0 : ℝ), (u ^ 2 / 2) ^ n * exp (-(u ^ 2 / 2)))) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := f)
    (s := Icc 0 π) hf.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, pi_pos.le⟩)
  set F : ℝ → ℝ → ℝ := fun τ u => (Ioc 0 (π * √τ)).indicator
    (fun u => (τ * (1 - cos (u / √τ))) ^ n * f (u / √τ) * exp (-τ * (1 - cos (u / √τ)))) u with hF
  have heq : ∀ τ : ℝ, 0 < τ → ∫ u in Ioi (0 : ℝ), F τ u = τ ^ n * √τ
      * ∫ θ in (0 : ℝ)..π, (1 - cos θ) ^ n * f θ * exp (-τ * (1 - cos θ)) := by
    intro τ hτ
    have hs : 0 < √τ := sqrt_pos.2 hτ
    rw [hF]
    simp only []
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self,
      ← integral_of_le (by positivity)]
    have h := integral_comp_div (a := 0) (b := π * √τ)
      (fun θ => (τ * (1 - cos θ)) ^ n * f θ * exp (-τ * (1 - cos θ))) hs.ne'
    rw [h, zero_div, mul_div_cancel_right₀ _ hs.ne', smul_eq_mul]
    simp only [mul_pow, mul_assoc]
    rw [intervalIntegral.integral_const_mul]
    ring
  have hlim : Tendsto (fun τ => ∫ u in Ioi (0 : ℝ), F τ u) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), f 0 * ((u ^ 2 / 2) ^ n * exp (-(u ^ 2 / 2))))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u => M * ((1 / 2) ^ n * (u ^ (2 * n) * exp (-(2 / π ^ 2) * u ^ 2))))
      (Eventually.of_forall fun τ => ?_) ?_ ?_ ?_
    · exact ((Measurable.indicator (by fun_prop) measurableSet_Ioc)).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with τ hτ
      have hs : 0 < √τ := sqrt_pos.2 hτ
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u _ => ?_)
      simp only [hF, indicator]
      split_ifs with h
      · have hx0 : 0 ≤ u / √τ := div_nonneg h.1.le hs.le
        have hxπ : u / √τ ≤ π := (div_le_iff₀ hs).2 h.2
        have hsq : τ * (u / √τ) ^ 2 = u ^ 2 := by
          rw [div_pow, sq_sqrt hτ.le]
          field_simp
        have h1 : τ * (1 - cos (u / √τ)) ≤ u ^ 2 / 2 := by
          have := mul_le_mul_of_nonneg_left
            (show 1 - cos (u / √τ) ≤ (u / √τ) ^ 2 / 2 by
              linarith [one_sub_sq_div_two_le_cos (x := u / √τ)]) hτ.le
          rwa [← mul_div_assoc, hsq] at this
        have h2 : 2 / π ^ 2 * u ^ 2 ≤ τ * (1 - cos (u / √τ)) := by
          have hc := cos_le_one_sub_mul_cos_sq (x := u / √τ)
            (by rw [abs_of_nonneg hx0]; exact hxπ)
          have := mul_le_mul_of_nonneg_left
            (show 2 / π ^ 2 * (u / √τ) ^ 2 ≤ 1 - cos (u / √τ) by linarith) hτ.le
          rwa [mul_left_comm, hsq] at this
        have h0 : 0 ≤ τ * (1 - cos (u / √τ)) := mul_nonneg hτ.le (sub_nonneg.2 (cos_le_one _))
        have hfb : ‖f (u / √τ)‖ ≤ M := hM _ ⟨hx0, hxπ⟩
        rw [norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg h0,
          Real.norm_of_nonneg (exp_pos _).le]
        have e : M * ((1 / 2) ^ n * (u ^ (2 * n) * exp (-(2 / π ^ 2) * u ^ 2)))
            = (u ^ 2 / 2) ^ n * M * exp (-(2 / π ^ 2) * u ^ 2) := by
          rw [pow_mul, div_pow, div_pow, one_pow]
          ring
        rw [e]
        refine mul_le_mul (mul_le_mul (pow_le_pow_left₀ h0 h1 n) hfb (norm_nonneg _)
          (by positivity)) (exp_le_exp.2 ?_) (exp_pos _).le (by positivity)
        rw [neg_mul, neg_mul]
        exact neg_le_neg h2
      · rw [norm_zero]
        have : 0 ≤ u ^ (2 * n) := (even_two_mul n).pow_nonneg u
        positivity
    · refine Integrable.const_mul (Integrable.const_mul ?_ _) _
      have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := 2 / π ^ 2) (by positivity)
        (s := ((2 * n : ℕ) : ℝ)) (by
          have : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith)
      simp only [rpow_natCast] at h
      exact h
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
      have hu0 : 0 < u := hu
      have hx : Tendsto (fun τ : ℝ => u / √τ) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
      have hexp : Tendsto (fun τ : ℝ => τ * (1 - cos (u / √τ))) atTop (𝓝 (u ^ 2 / 2)) := by
        have h : Tendsto (fun τ : ℝ => u ^ 2 / 2 * sinc (u / √τ / 2) ^ 2) atTop
            (𝓝 (u ^ 2 / 2 * sinc (0 / 2) ^ 2)) :=
          (((continuous_sinc.tendsto _).comp (hx.div_const 2)).pow 2).const_mul _
        rw [zero_div, sinc_zero, one_pow, mul_one] at h
        refine h.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with τ hτ
        rw [one_sub_cos_eq_sinc, div_pow u, sq_sqrt hτ.le]
        field_simp
      have h : Tendsto (fun τ : ℝ => (τ * (1 - cos (u / √τ))) ^ n * f (u / √τ)
          * exp (-(τ * (1 - cos (u / √τ))))) atTop
          (𝓝 ((u ^ 2 / 2) ^ n * f 0 * exp (-(u ^ 2 / 2)))) :=
        ((hexp.pow n).mul ((hf.tendsto 0).comp hx)).mul
          ((continuous_exp.tendsto _).comp hexp.neg)
      have e : (u ^ 2 / 2) ^ n * f 0 * exp (-(u ^ 2 / 2))
          = f 0 * ((u ^ 2 / 2) ^ n * exp (-(u ^ 2 / 2))) := by ring
      rw [e] at h
      refine h.congr' ?_
      filter_upwards [(tendsto_sqrt_atTop.const_mul_atTop pi_pos).eventually_ge_atTop u] with τ hτ
      rw [hF]
      simp only []
      rw [indicator_of_mem (show u ∈ Ioc 0 (π * √τ) from ⟨hu0, hτ⟩), neg_mul]
  rw [MeasureTheory.integral_const_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with τ hτ using heq τ hτ

end PhysicsMath.Mathematics
