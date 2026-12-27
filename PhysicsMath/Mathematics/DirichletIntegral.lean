module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Dirichlet integral

`∫₀^∞ sin x / x dx = π/2`, as the limit of the integrals over `[0, R]`. Pure analysis.

## Main results
- `tendsto_integral_sinc`: the Dirichlet integral
- `exists_abs_integral_sinc_le`: the integrals over `[0, R]` are bounded
-/

@[expose] public section

open Real MeasureTheory Set Filter intervalIntegral
open scoped Topology

namespace PhysicsMath.Mathematics

/-- `∫₀^∞ e^{-sx} ds = 1/x`. -/
private theorem integral_exp_neg_mul_Ioi {x : ℝ} (hx : 0 < x) :
    ∫ s in Ioi (0 : ℝ), exp (-x * s) = x⁻¹ := by
  rw [integral_exp_mul_Ioi (neg_lt_zero.2 hx), mul_zero, exp_zero, neg_div_neg_eq, one_div]

/-- `∫₀ᴿ e^{-sx} sin x dx = (1 - e^{-sR} (s sin R + cos R)) / (1 + s²)`. -/
private theorem integral_exp_mul_sin (s R : ℝ) :
    ∫ x in (0 : ℝ)..R, exp (-x * s) * sin x
      = (1 - exp (-R * s) * (s * sin R + cos R)) / (1 + s ^ 2) := by
  have h1 : (1 + s ^ 2) ≠ 0 := by positivity
  have hd : ∀ x, HasDerivAt
      (fun x => -(exp (-x * s) * (s * sin x + cos x)) / (1 + s ^ 2)) (exp (-x * s) * sin x) x := by
    intro x
    have he : HasDerivAt (fun x => exp (-x * s)) (exp (-x * s) * (-1 * s)) x :=
      ((hasDerivAt_id x).neg.mul_const s).exp
    refine ((he.mul (((hasDerivAt_sin x).const_mul s).add (hasDerivAt_cos x))).neg.div_const
      (1 + s ^ 2)).congr_deriv ?_
    simp only [Pi.add_apply]
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((by fun_prop : Continuous fun x => exp (-x * s) * sin x).intervalIntegrable _ _)]
  simp only [neg_zero, zero_mul, exp_zero, sin_zero, mul_zero, cos_zero, zero_add, mul_one]
  ring

/-- `|(s sin R + cos R) / (1 + s²)| ≤ 1`. -/
private theorem abs_trig_div_le (s R : ℝ) : |(s * sin R + cos R) / (1 + s ^ 2)| ≤ 1 := by
  have h1 : (0 : ℝ) < 1 + s ^ 2 := by positivity
  rw [abs_div, abs_of_pos h1, div_le_one h1]
  refine abs_le_of_sq_le_sq ?_ h1.le
  have h2 := sin_sq_add_cos_sq R
  nlinarith [sq_nonneg (sin R - s * cos R), sq_nonneg s, sq_nonneg (s ^ 2)]

private theorem abs_integral_sinc_sub_le {R : ℝ} (hR : 0 < R) :
    |(∫ x in (0 : ℝ)..R, sinc x) - π / 2| ≤ R⁻¹ := by
  -- write `1/x` as an integral and exchange the order of integration
  set F : ℝ → ℝ → ℝ := fun x s => exp (-x * s) * sin x with hF
  have hFc : Continuous (Function.uncurry F) := by
    rw [hF]
    unfold Function.uncurry
    fun_prop
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff hFc.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => ?_)
      have h : IntegrableOn (fun s => exp (-x * s)) (Ioi 0) :=
        integrableOn_exp_mul_Ioi (neg_lt_zero.2 hx.1) 0
      exact h.mul_const (sin x)
    · refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
      · exact hFc.aestronglyMeasurable.norm.integral_prod_right'
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => ?_)
      have h1 : ∫ s in Ioi (0 : ℝ), ‖Function.uncurry F (x, s)‖ = x⁻¹ * |sin x| := by
        rw [← integral_exp_neg_mul_Ioi hx.1, ← MeasureTheory.integral_mul_const]
        congr 1
        funext s
        simp only [Function.uncurry, hF, norm_mul, Real.norm_eq_abs, abs_exp]
      rw [h1, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hx.1.le) (abs_nonneg _)),
        inv_mul_le_iff₀ hx.1, mul_one]
      exact abs_sin_le_abs.trans (abs_of_pos hx.1).le
  have h1 : ∫ x in (0 : ℝ)..R, sinc x = ∫ x in Ioc 0 R, ∫ s in Ioi (0 : ℝ), F x s := by
    rw [integral_of_le hR.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    change sinc x = ∫ s in Ioi (0 : ℝ), exp (-x * s) * sin x
    rw [MeasureTheory.integral_mul_const, integral_exp_neg_mul_Ioi hx.1,
      sinc_of_ne_zero hx.1.ne', div_eq_inv_mul]
  set g := fun s : ℝ => exp (-R * s) * ((s * sin R + cos R) / (1 + s ^ 2)) with hg
  have hgb : ∀ s, ‖g s‖ ≤ exp (-R * s) := fun s => by
    rw [hg, Real.norm_eq_abs, abs_mul, abs_exp]
    exact mul_le_of_le_one_right (exp_pos _).le (abs_trig_div_le s R)
  have hexp : IntegrableOn (fun s => exp (-R * s)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.2 hR) 0
  have hgi : IntegrableOn g (Ioi 0) := by
    refine Integrable.mono' hexp (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall hgb)
    rw [hg]
    refine Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop) fun s => ?_)
    positivity
  have h2 : ∫ x in (0 : ℝ)..R, sinc x = π / 2 - ∫ s in Ioi (0 : ℝ), g s := by
    rw [h1, integral_integral_swap hint]
    have h3 : ∀ s : ℝ, ∫ x in Ioc 0 R, F x s = (1 + s ^ 2)⁻¹ - g s := fun s => by
      rw [← integral_of_le hR.le, hF]
      change ∫ x in (0 : ℝ)..R, exp (-x * s) * sin x = _
      rw [integral_exp_mul_sin, hg]
      ring
    have h4 : ∫ s in Ioi (0 : ℝ), (1 + s ^ 2)⁻¹ = π / 2 := by
      rw [integral_Ioi_inv_one_add_sq, arctan_zero, sub_zero]
    simp only [h3]
    rw [integral_sub integrable_inv_one_add_sq.integrableOn hgi, h4]
  rw [h2, sub_sub_cancel_left, abs_neg, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hexp (Eventually.of_forall hgb)).trans_eq ?_
  exact integral_exp_neg_mul_Ioi hR

/-- **The Dirichlet integral**: `∫₀ᴿ sin x / x dx → π/2`. -/
theorem tendsto_integral_sinc :
    Tendsto (fun R => ∫ x in (0 : ℝ)..R, sinc x) atTop (𝓝 (π / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ tendsto_inv_atTop_zero
  filter_upwards [eventually_gt_atTop 0] with R hR
  exact abs_integral_sinc_sub_le hR

/-- The integrals `∫₀ᴿ sin x / x dx` with `R ≥ 0` are bounded. -/
theorem exists_abs_integral_sinc_le : ∃ C, ∀ R, 0 ≤ R → |∫ x in (0 : ℝ)..R, sinc x| ≤ C := by
  have hc : Continuous fun R => ∫ x in (0 : ℝ)..R, sinc x :=
    continuous_primitive (fun _ _ => continuous_sinc.intervalIntegrable _ _) 0
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M (π / 2 + 1), fun R hR => ?_⟩
  rcases le_total R 1 with h | h
  · exact (hM R ⟨hR, h⟩).trans (le_max_left _ _)
  · have h1 := abs_integral_sinc_sub_le (R := R) (by linarith)
    have h2 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
    have h3 := abs_sub_abs_le_abs_sub (∫ x in (0 : ℝ)..R, sinc x) (π / 2)
    rw [abs_of_pos (by positivity : (0 : ℝ) < π / 2)] at h3
    exact le_trans (by linarith) (le_max_right _ _)

end PhysicsMath.Mathematics
