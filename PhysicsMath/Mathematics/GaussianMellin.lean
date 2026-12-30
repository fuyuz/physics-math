module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The Mellin transform of a shifted Gaussian

`F_s(z) = ∫_0^∞ x^(s-1) e^(-x²/2 - x z) dx` for `Re s > 0` and every complex `z`. Up to the factor
`e^(-z²/4) / Γ(s)` it is the parabolic cylinder function `D_(-s)(z)`. Pure analysis; no physical
assumption is used.

## Main definitions
- `gaussianMellin s z`: `F_s(z)`

## Main results
- `hasDerivAt_gaussianMellin`: `F_s' = -F_(s+1)`
- `mul_gaussianMellin`: `s F_s = F_(s+2) + z F_(s+1)`
- `gaussianMellin_zero`: `F_s(0) = 2^(s/2-1) Γ(s/2)`
- `norm_gaussianMellin_le`: `‖F_s(z)‖ ≤ 1 / Re z` for `Re s = 1`
-/

@[expose] public section

open MeasureTheory Set Filter Complex
open scoped Topology

namespace PhysicsMath.Mathematics

/-- `F_s(z) = ∫_0^∞ x^(s-1) e^(-x²/2 - x z) dx`. The integral converges for `0 < Re s`; for other
`s` the value is meaningless. -/
noncomputable def gaussianMellin (s z : ℂ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * cexp (-((x : ℂ) ^ 2 / 2) - x * z)

private theorem norm_integrand {s z : ℂ} {x : ℝ} (hx : 0 < x) :
    ‖(x : ℂ) ^ (s - 1) * cexp (-((x : ℂ) ^ 2 / 2) - x * z)‖
      = x ^ (s.re - 1) * Real.exp (-(x ^ 2 / 2) - x * z.re) := by
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx, norm_exp, sub_re, one_re]
  congr 2
  have h : ((x : ℂ) ^ 2 / 2) = ((x ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h, sub_re, neg_re, ofReal_re, re_ofReal_mul]

private theorem aestronglyMeasurable_integrand (s z : ℂ) :
    AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (s - 1) * cexp (-((x : ℂ) ^ 2 / 2) - x * z))
      (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi
  refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ (by fun_prop))
  exact continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hx))

/-- The bound that dominates the integrand for all `z` with `a ≤ Re z`. -/
private theorem integrableOn_bound {p a : ℝ} (hp : 0 < p) :
    IntegrableOn (fun x : ℝ => x ^ (p - 1) * Real.exp (-(x ^ 2 / 2) - x * a)) (Ioi 0) := by
  have h := (integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 4) (by norm_num) (s := p - 1)
    (by linarith)).const_mul (Real.exp (a ^ 2))
  refine h.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi
    exact ((Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hx))).mul
      (by fun_prop)).continuousWithinAt
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_)
    have h0 : 0 ≤ x ^ (p - 1) := Real.rpow_nonneg (le_of_lt hx) _
    rw [Real.norm_of_nonneg (mul_nonneg h0 (Real.exp_nonneg _)), mul_left_comm,
      ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h0
    nlinarith [sq_nonneg (x / 2 + a)]

theorem integrableOn_gaussianMellin {s : ℂ} (hs : 0 < s.re) (z : ℂ) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) * cexp (-((x : ℂ) ^ 2 / 2) - x * z)) (Ioi 0) := by
  refine (integrableOn_bound (a := z.re) hs).mono' (aestronglyMeasurable_integrand s z) ?_
  exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => (norm_integrand hx).le)

/-- `F_s' = -F_(s+1)`. -/
theorem hasDerivAt_gaussianMellin {s : ℂ} (hs : 0 < s.re) (z : ℂ) :
    HasDerivAt (gaussianMellin s) (-gaussianMellin (s + 1) z) z := by
  have hs1 : 0 < (s + 1).re := by rw [add_re, one_re]; linarith
  have hpow : ∀ x : ℝ, 0 < x → (x : ℂ) ^ (s + 1 - 1) = (x : ℂ) ^ (s - 1) * x := fun x hx => by
    rw [add_sub_cancel_right]
    conv_rhs => arg 2; rw [← cpow_one (x : ℂ)]
    rw [← cpow_add _ _ (ofReal_ne_zero.2 hx.ne'), sub_add_cancel]
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (x₀ := z) (s := Metric.ball z 1)
    (F := fun w (x : ℝ) => (x : ℂ) ^ (s - 1) * cexp (-((x : ℂ) ^ 2 / 2) - x * w))
    (F' := fun w (x : ℝ) => -((x : ℂ) ^ (s + 1 - 1) * cexp (-((x : ℂ) ^ 2 / 2) - x * w)))
    (bound := fun x : ℝ => x ^ ((s + 1).re - 1) * Real.exp (-(x ^ 2 / 2) - x * (z.re - 1)))
    (Metric.ball_mem_nhds z one_pos)
    (Eventually.of_forall fun w => aestronglyMeasurable_integrand s w)
    (integrableOn_gaussianMellin hs z) (aestronglyMeasurable_integrand (s + 1) z).neg ?_
    (integrableOn_bound hs1) ?_
  · have h2 := h.2
    rw [integral_neg] at h2
    exact h2
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x (hx : 0 < x) w hw => ?_)
    rw [norm_neg, norm_integrand hx]
    have hw' : z.re - 1 ≤ w.re := by
      have h1 := (abs_re_le_norm (w - z)).trans_lt (mem_ball_iff_norm.1 hw)
      rw [sub_re, abs_lt] at h1
      linarith [h1.1]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg hx.le _)
    linarith [mul_le_mul_of_nonneg_left hw' hx.le]
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x (hx : 0 < x) w _ => ?_)
    have h1 : HasDerivAt (fun w : ℂ => -((x : ℂ) ^ 2 / 2) - x * w) (-(x : ℂ)) w := by
      simpa using ((hasDerivAt_id w).const_mul (x : ℂ)).const_sub (-((x : ℂ) ^ 2 / 2))
    refine (h1.cexp.const_mul ((x : ℂ) ^ (s - 1))).congr_deriv ?_
    rw [hpow x hx]
    ring

/-- **The recurrence** `s F_s = F_(s+2) + z F_(s+1)`, by integration by parts. -/
theorem mul_gaussianMellin {s : ℂ} (hs : 0 < s.re) (z : ℂ) :
    s * gaussianMellin s z = gaussianMellin (s + 2) z + z * gaussianMellin (s + 1) z := by
  have hs1 : 0 < (s + 1).re := by rw [add_re, one_re]; linarith
  have hs2 : 0 < (s + 2).re := by rw [add_re, re_ofNat]; linarith
  set f : ℝ → ℂ := fun x => (x : ℂ) ^ s * cexp (-((x : ℂ) ^ 2 / 2) - x * z) with hf
  set I : ℂ → ℝ → ℂ := fun s x => (x : ℂ) ^ (s - 1) * cexp (-((x : ℂ) ^ 2 / 2) - x * z) with hI
  have hd : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt f (s * I s x - (I (s + 2) x + z * I (s + 1) x)) x := by
    intro x (hx : 0 < x)
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ s) (s * (x : ℂ) ^ (s - 1)) x := by
      have h := (hasStrictDerivAt_cpow_const (c := s) (x := (x : ℂ))
        (Or.inl (by rwa [ofReal_re]))).hasDerivAt
      exact h.comp_ofReal
    have h2 : HasDerivAt (fun y : ℝ => -((y : ℂ) ^ 2 / 2) - y * z) (-(x : ℂ) - z) x := by
      have h0 : HasDerivAt (fun w : ℂ => -(w ^ 2 / 2) - w * z) (-(x : ℂ) - z) x := by
        refine ((((hasDerivAt_pow 2 (x : ℂ)).div_const 2).neg).sub
          ((hasDerivAt_id (x : ℂ)).mul_const z)).congr_deriv ?_
        simp
      exact h0.comp_ofReal
    refine (h1.mul h2.cexp).congr_deriv ?_
    have e1 : (x : ℂ) ^ (s + 1 - 1) = (x : ℂ) ^ (s - 1) * x := by
      rw [add_sub_cancel_right]
      conv_rhs => arg 2; rw [← cpow_one (x : ℂ)]
      rw [← cpow_add _ _ hx0, sub_add_cancel]
    have e2 : (x : ℂ) ^ (s + 2 - 1) = (x : ℂ) ^ (s - 1) * x * x := by
      have h : s + 2 - 1 = (s + 1 - 1) + 1 := by ring
      rw [h, cpow_add _ _ hx0, cpow_one, e1]
    have e3 : (x : ℂ) ^ s = (x : ℂ) ^ (s - 1) * x := by rw [← e1, add_sub_cancel_right]
    simp only [hI, e1, e2]
    rw [e3]
    ring
  have hint : ∀ t : ℂ, 0 < t.re → IntegrableOn (I t) (Ioi 0) := fun t ht =>
    integrableOn_gaussianMellin ht z
  have h1 : IntegrableOn (fun x => s * I s x) (Ioi 0) := (hint s hs).const_mul s
  have h2 : IntegrableOn (fun x => I (s + 2) x + z * I (s + 1) x) (Ioi 0) :=
    (hint _ hs2).add ((hint _ hs1).const_mul z)
  have h0 : ContinuousWithinAt f (Ici 0) 0 := by
    refine (ContinuousAt.mul ?_ (by fun_prop)).continuousWithinAt
    exact continuousAt_ofReal_cpow_const _ _ (Or.inl hs)
  have htop : Tendsto f atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb : Tendsto (fun x : ℝ => x ^ s.re * Real.exp (-1 * x)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s.re 1 one_pos
    refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ hb
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2 * (1 - z.re))] with x hx hx2
    have h : ‖f x‖ = x ^ s.re * Real.exp (-(x ^ 2 / 2) - x * z.re) := by
      have h := norm_integrand (s := s + 1) (z := z) hx
      rwa [add_sub_cancel_right, add_re, one_re, add_sub_cancel_right] at h
    rw [h]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg hx.le _)
    nlinarith [mul_le_mul_of_nonneg_left hx2 hx.le]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto h0 hd (h1.sub h2) htop
  have hf0 : f 0 = 0 := by
    have hs0 : s ≠ 0 := fun e => by rw [e, zero_re] at hs; exact hs.false
    simp only [hf, ofReal_zero, zero_cpow hs0, zero_mul]
  rw [hf0, sub_zero, integral_sub h1 h2,
    integral_add (hint _ hs2) ((hint _ hs1).const_mul z), integral_const_mul,
    integral_const_mul] at h
  exact sub_eq_zero.1 h

/-- `F_s(0) = 2^(s/2-1) Γ(s/2)`. -/
theorem gaussianMellin_zero {s : ℂ} (hs : 0 < s.re) :
    gaussianMellin s 0 = 2 ^ (s / 2 - 1) * Gamma (s / 2) := by
  have h1 : gaussianMellin s 0
      = mellin (fun x : ℝ => (fun u : ℝ => cexp (-((1 / 2 : ℝ) * u))) (x ^ (2 : ℝ))) s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [smul_eq_mul, mul_zero, sub_zero, Real.rpow_two]
    congr 2
    push_cast
    ring
  have h2 : mellin (fun u : ℝ => cexp (-((1 / 2 : ℝ) * u))) (s / 2)
      = (1 / ((1 / 2 : ℝ) : ℂ)) ^ (s / 2) * Gamma (s / 2) := by
    have ha : 0 < (s / 2).re := by rw [div_ofNat_re]; positivity
    exact integral_cpow_mul_exp_neg_mul_Ioi ha (by norm_num : (0 : ℝ) < 1 / 2)
  have h3 : (1 / ((1 / 2 : ℝ) : ℂ)) = 2 := by push_cast; norm_num
  rw [h1, mellin_comp_rpow (fun u : ℝ => cexp (-((1 / 2 : ℝ) * u))), ofReal_ofNat, h2, h3,
    cpow_sub _ _ two_ne_zero, cpow_one, abs_two, Complex.real_smul]
  push_cast
  ring

/-- On the line `Re s = 1` the integral is bounded by that of `e^(-x Re z)`. -/
theorem norm_gaussianMellin_le {s z : ℂ} (hs : s.re = 1) (hz : 0 < z.re) :
    ‖gaussianMellin s z‖ ≤ 1 / z.re := by
  have hb : IntegrableOn (fun x : ℝ => Real.exp (-z.re * x)) (Ioi 0) :=
    exp_neg_integrableOn_Ioi 0 hz
  refine (norm_integral_le_of_norm_le hb ?_).trans_eq ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_)
    rw [norm_integrand hx, hs, sub_self, Real.rpow_zero, one_mul]
    refine Real.exp_le_exp.2 ?_
    nlinarith [sq_nonneg x]
  · rw [integral_exp_mul_Ioi (neg_neg_of_pos hz), mul_zero, Real.exp_zero, neg_div_neg_eq]

end PhysicsMath.Mathematics
