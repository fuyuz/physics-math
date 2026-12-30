module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The moments of `e^{κu - u²/2}` on the half line

`m_k(κ) = ∫₀^∞ u^k e^{κu - u²/2} du`, the moments of a Gaussian that is cut off at zero. The ratio
`m₀ m₂/m₁²` is `π/2` at `κ = 0`, tends to `1` for `κ → ∞`, when the cut is far from the peak, and
to `2` for `κ → -∞`, when only the exponential flank is left. Pure analysis; no physical assumption
is used.

## Main definitions
- `tiltedMoment κ k`

## Main results
- `tiltedMoment_one`, `tiltedMoment_two`: the recursion from integration by parts
- `tiltedRatio_zero`, `tendsto_tiltedRatio_atTop`, `tendsto_tiltedRatio_atBot`
-/

@[expose] public section

open MeasureTheory Set Filter Real
open scoped Topology Nat

namespace PhysicsMath.Mathematics

/-- The moment `∫₀^∞ u^k e^{κu - u²/2} du`. -/
noncomputable def tiltedMoment (κ : ℝ) (k : ℕ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), u ^ k * exp (κ * u - u ^ 2 / 2)

/-- The integrand of `tiltedMoment` is integrable. -/
theorem integrableOn_tilted (κ : ℝ) (k : ℕ) :
    IntegrableOn (fun u => u ^ k * exp (κ * u - u ^ 2 / 2)) (Ioi 0) := by
  have h : IntegrableOn (fun u : ℝ => exp (κ ^ 2) * (u ^ (k : ℝ) * exp (-(1 / 4) * u ^ 2)))
      (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
      (neg_one_lt_zero.trans_le (Nat.cast_nonneg k))).const_mul _
  refine h.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : (0 : ℝ) ≤ u := le_of_lt hu
  rw [norm_of_nonneg (mul_nonneg (pow_nonneg hu0 k) (exp_pos _).le), rpow_natCast,
    mul_left_comm, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (pow_nonneg hu0 k)
  nlinarith [sq_nonneg (κ - u / 2)]

theorem tiltedMoment_nonneg (κ : ℝ) (k : ℕ) : 0 ≤ tiltedMoment κ k :=
  setIntegral_nonneg measurableSet_Ioi fun _ hu =>
    mul_nonneg (pow_nonneg (le_of_lt hu) k) (exp_pos _).le

private theorem hasDerivAt_tilted (κ u : ℝ) :
    HasDerivAt (fun u => exp (κ * u - u ^ 2 / 2)) ((κ - u) * exp (κ * u - u ^ 2 / 2)) u := by
  refine ((((hasDerivAt_id u).const_mul κ).sub
    ((hasDerivAt_pow 2 u).div_const 2)).exp).congr_deriv ?_
  simp only [id_eq, Pi.sub_apply]
  push_cast
  ring

private theorem tendsto_pow_tilted (κ : ℝ) (k : ℕ) :
    Tendsto (fun u => u ^ k * exp (κ * u - u ^ 2 / 2)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_pow_mul_exp_neg_atTop_nhds_zero k)
  · filter_upwards [eventually_ge_atTop 0] with u hu
    exact mul_nonneg (pow_nonneg hu k) (exp_pos _).le
  · filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (2 * (κ + 1))] with u hu h2
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (pow_nonneg hu k)
    nlinarith [mul_nonneg hu (sub_nonneg.2 h2)]

/-- Integration by parts once: `m₁ = κ m₀ + 1`. -/
theorem tiltedMoment_one (κ : ℝ) : tiltedMoment κ 1 = κ * tiltedMoment κ 0 + 1 := by
  have h0 := integrableOn_tilted κ 0
  have h1 := integrableOn_tilted κ 1
  have hi : IntegrableOn (fun u => (κ - u) * exp (κ * u - u ^ 2 / 2)) (Ioi 0) := by
    refine IntegrableOn.congr_fun ((h0.const_mul κ).sub h1) (fun u _ => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]
    ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (fun u _ => hasDerivAt_tilted κ u) hi (m := 0) (by simpa using tendsto_pow_tilted κ 0)
  have e : ∫ u in Ioi (0 : ℝ), (κ - u) * exp (κ * u - u ^ 2 / 2)
      = κ * tiltedMoment κ 0 - tiltedMoment κ 1 := by
    rw [tiltedMoment, tiltedMoment, ← integral_const_mul, ← integral_sub (h0.const_mul κ) h1]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring
  rw [e] at h
  norm_num at h
  linarith

/-- Integration by parts twice: `m₂ = κ m₁ + m₀`. -/
theorem tiltedMoment_two (κ : ℝ) :
    tiltedMoment κ 2 = κ * tiltedMoment κ 1 + tiltedMoment κ 0 := by
  have h0 := integrableOn_tilted κ 0
  have h1 := integrableOn_tilted κ 1
  have h2 := integrableOn_tilted κ 2
  have h01 : IntegrableOn (fun u => u ^ 0 * exp (κ * u - u ^ 2 / 2)
      + κ * (u ^ 1 * exp (κ * u - u ^ 2 / 2))) (Ioi 0) := h0.add (h1.const_mul κ)
  have hd : ∀ u : ℝ, HasDerivAt (fun u => u * exp (κ * u - u ^ 2 / 2))
      (u ^ 0 * exp (κ * u - u ^ 2 / 2) + κ * (u ^ 1 * exp (κ * u - u ^ 2 / 2))
        - u ^ 2 * exp (κ * u - u ^ 2 / 2)) u := fun u => by
    refine ((hasDerivAt_id u).mul (hasDerivAt_tilted κ u)).congr_deriv ?_
    simp only [id_eq]
    ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun u _ => hd u)
    (h01.sub h2) (m := 0) (by simpa using tendsto_pow_tilted κ 1)
  rw [integral_sub h01 h2, integral_add h0 (h1.const_mul κ), integral_const_mul] at h
  simp only [← tiltedMoment.eq_def] at h
  rw [zero_mul, sub_zero] at h
  linarith

/-- The ratio `m₀ m₂/m₁²`. -/
noncomputable def tiltedRatio (κ : ℝ) : ℝ :=
  tiltedMoment κ 0 * tiltedMoment κ 2 / tiltedMoment κ 1 ^ 2

theorem tiltedMoment_zero_zero : tiltedMoment 0 0 = √(π / 2) := by
  have h := integral_gaussian_Ioi (1 / 2)
  have e : √(π / (1 / 2)) / 2 = √(π / 2) := by
    rw [show π / (1 / 2) = 2 ^ 2 * (π / 2) by ring, sqrt_mul (sq_nonneg _), sqrt_sq two_pos.le]
    ring
  rw [e] at h
  refine (setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_).trans h
  rw [pow_zero, one_mul]
  ring_nf

/-- **At `κ = 0` the ratio is `π/2`.** -/
theorem tiltedRatio_zero : tiltedRatio 0 = π / 2 := by
  have h1 : tiltedMoment 0 1 = 1 := by rw [tiltedMoment_one, zero_mul, zero_add]
  have h2 : tiltedMoment 0 2 = tiltedMoment 0 0 := by rw [tiltedMoment_two, zero_mul, zero_add]
  rw [tiltedRatio, h1, h2, one_pow, div_one, tiltedMoment_zero_zero,
    mul_self_sqrt (by positivity)]

private theorem one_le_tiltedMoment_zero {κ : ℝ} (hκ : 0 ≤ κ) : 1 ≤ tiltedMoment κ 0 := by
  have h1 : 1 ≤ tiltedMoment 0 0 := by
    rw [tiltedMoment_zero_zero]
    exact one_le_sqrt.2 (by linarith [two_le_pi])
  refine h1.trans (setIntegral_mono_on (integrableOn_tilted 0 0) (integrableOn_tilted κ 0)
    measurableSet_Ioi fun u hu => ?_)
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (pow_nonneg (le_of_lt hu) 0)
  linarith [mul_nonneg hκ (le_of_lt hu)]

/-- **For `κ → ∞` the ratio tends to `1`.** -/
theorem tendsto_tiltedRatio_atTop : Tendsto tiltedRatio atTop (𝓝 1) := by
  have hbdd : Tendsto (fun κ => κ⁻¹ * (tiltedMoment κ 0)⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
    · filter_upwards [eventually_ge_atTop 0] with κ hκ
      exact mul_nonneg (inv_nonneg.2 hκ) (inv_nonneg.2 (tiltedMoment_nonneg _ _))
    · filter_upwards [eventually_ge_atTop 0] with κ hκ
      exact mul_le_of_le_one_right (inv_nonneg.2 hκ)
        (inv_le_one_of_one_le₀ (one_le_tiltedMoment_zero hκ))
  have h := (((tendsto_inv_atTop_zero.pow 2).const_add (1 : ℝ)).add hbdd).div
    ((hbdd.const_add 1).pow 2) (by norm_num : ((1 : ℝ) + 0) ^ 2 ≠ 0)
  norm_num only at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with κ hκ
  have hm : 0 < tiltedMoment κ 0 := one_pos.trans_le (one_le_tiltedMoment_zero hκ.le)
  have := hm.ne'
  have := hκ.ne'
  have hd : κ * tiltedMoment κ 0 + 1 ≠ 0 := by positivity
  rw [Pi.div_apply, tiltedRatio, tiltedMoment_two, tiltedMoment_one]
  field_simp
  ring

/-- The moments of the exponential flank, `∫₀^∞ v^k e^{-v - εv²/2} dv`, tend to `k!`. -/
private theorem tendsto_flankMoment (k : ℕ) :
    Tendsto (fun ε : ℝ => ∫ v in Ioi (0 : ℝ), v ^ k * exp (-v - ε * v ^ 2 / 2)) (𝓝[>] 0)
      (𝓝 (k ! : ℝ)) := by
  have hg : ∫ v in Ioi (0 : ℝ), v ^ k * exp (-v) = k ! := by
    rw [← Gamma_nat_eq_factorial, Gamma_eq_integral (by positivity)]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    rw [add_sub_cancel_right, rpow_natCast, mul_comm]
  have hint : IntegrableOn (fun v : ℝ => v ^ k * exp (-v)) (Ioi 0) := by
    have h := GammaIntegral_convergent (s := (k : ℝ) + 1) (by positivity)
    refine h.congr_fun (fun v _ => ?_) measurableSet_Ioi
    simp only [add_sub_cancel_right, rpow_natCast, mul_comm]
  rw [← hg]
  refine tendsto_integral_filter_of_dominated_convergence (fun v => v ^ k * exp (-v))
    (Eventually.of_forall fun ε => by fun_prop) ?_ hint ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : (0 : ℝ) ≤ v := le_of_lt hv
    rw [norm_of_nonneg (mul_nonneg (pow_nonneg hv0 k) (exp_pos _).le)]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (pow_nonneg hv0 k)
    linarith [mul_nonneg (le_of_lt (mem_Ioi.1 hε)) (sq_nonneg v)]
  · refine Eventually.of_forall fun v => ?_
    have : Continuous fun ε : ℝ => v ^ k * exp (-v - ε * v ^ 2 / 2) := by fun_prop
    have h := this.tendsto 0
    rw [zero_mul, zero_div, sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds

/-- **For `κ → -∞` the ratio tends to `2`**, the value of an exponential distribution. -/
theorem tendsto_tiltedRatio_atBot : Tendsto tiltedRatio atBot (𝓝 2) := by
  set n : ℕ → ℝ → ℝ := fun k ε => ∫ v in Ioi (0 : ℝ), v ^ k * exp (-v - ε * v ^ 2 / 2)
  -- the substitution `u = v/λ` with `λ = -κ`
  have hsub : ∀ (l : ℝ), 0 < l → ∀ k, tiltedMoment (-l) k = (l ^ (k + 1))⁻¹ * n k (l ^ 2)⁻¹ := by
    intro l hl k
    have h := integral_comp_mul_left_Ioi (fun u => u ^ k * exp (-l * u - u ^ 2 / 2)) 0
      (inv_pos.2 hl)
    rw [mul_zero, inv_inv, smul_eq_mul] at h
    have e : ∫ v in Ioi (0 : ℝ), (l⁻¹ * v) ^ k * exp (-l * (l⁻¹ * v) - (l⁻¹ * v) ^ 2 / 2)
        = (l ^ k)⁻¹ * n k (l ^ 2)⁻¹ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
      have e1 : -l * (l⁻¹ * v) - (l⁻¹ * v) ^ 2 / 2 = -v - (l ^ 2)⁻¹ * v ^ 2 / 2 := by
        rw [neg_mul, mul_inv_cancel_left₀ hl.ne', mul_pow, inv_pow]
      rw [mul_pow, inv_pow, e1, mul_assoc]
    rw [e] at h
    rw [tiltedMoment, pow_succ, mul_inv, mul_comm (l ^ k)⁻¹, mul_assoc, h,
      inv_mul_cancel_left₀ hl.ne']
  have hε : Tendsto (fun κ : ℝ => ((-κ) ^ 2)⁻¹) atBot (𝓝[>] 0) := by
    refine tendsto_inv_atTop_nhdsGT_zero.comp ?_
    exact (tendsto_pow_atTop two_ne_zero).comp tendsto_neg_atBot_atTop
  have h := (((tendsto_flankMoment 0).comp hε).mul ((tendsto_flankMoment 2).comp hε)).div
    (((tendsto_flankMoment 1).comp hε).pow 2) (by norm_num : ((1 ! : ℕ) : ℝ) ^ 2 ≠ 0)
  have e2 : ((0 ! : ℕ) : ℝ) * ((2 ! : ℕ) : ℝ) / ((1 ! : ℕ) : ℝ) ^ 2 = 2 := by
    norm_num [Nat.factorial]
  rw [e2] at h
  refine h.congr' ?_
  filter_upwards [eventually_lt_atBot 0] with κ hκ
  have hl : 0 < -κ := neg_pos.2 hκ
  have h0 := hsub (-κ) hl 0
  have h1 := hsub (-κ) hl 1
  have h2 := hsub (-κ) hl 2
  rw [neg_neg] at h0 h1 h2
  simp only [Pi.div_apply, Function.comp_apply, tiltedRatio, h0, h1, h2]
  have := hl.ne'
  have : κ ≠ 0 := hκ.ne
  simp only [n]
  field_simp
  ring

end PhysicsMath.Mathematics
