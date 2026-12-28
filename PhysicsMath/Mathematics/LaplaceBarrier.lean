module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PhysicsMath.Mathematics.LaplaceMethod

/-!
# Laplace's method for a barrier between two points

For `U` of class `C²` the integral `∫_{x_m}^b ∫_a^y e^{(U(y) - U(z))/T} dz dy` is dominated by the
pairs `(y, z)` with the largest difference `U(y) - U(z)`. If this difference is largest only for
`(y, z) = (x_M, x_m)`, with `U''(x_m) > 0` and `U''(x_M) < 0`, then the integral is asymptotically
`(2πT/√(U''(x_m) |U''(x_M)|)) e^{(U(x_M) - U(x_m))/T}` as `T → 0⁺`. Pure analysis; no physical
assumption is used.

## Main results
- `isEquivalent_integral_integral_exp_sub`

## References
- N. G. de Bruijn, *Asymptotic Methods in Analysis*, North-Holland (1958), Ch. 4
-/

@[expose] public section

open MeasureTheory Set Filter Asymptotics
open scoped Topology

namespace PhysicsMath.Mathematics

variable {U : ℝ → ℝ} {a b xm xM : ℝ}

/-- `e^{-η/T}/T → 0` as `T → 0⁺`. -/
private theorem tendsto_exp_neg_div_div {η : ℝ} (hη : 0 < η) :
    Tendsto (fun T => Real.exp (-η / T) / T) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 η hη).comp
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  refine h.congr fun T => ?_
  rw [Function.comp_apply, Real.rpow_one, div_eq_inv_mul (Real.exp _), div_eq_mul_inv (-η)]

/-- **Laplace's method for a barrier**: if `U(y) - U(z)` over `a ≤ z ≤ y ≤ b`, `x_m ≤ y`, is
largest only for `(y, z) = (x_M, x_m)`, then
`∫_{x_m}^b ∫_a^y e^{(U y - U z)/T} ~ (2πT/√(U''(x_m) |U''(x_M)|)) e^{(U x_M - U x_m)/T}`. -/
theorem isEquivalent_integral_integral_exp_sub (hU : ContDiff ℝ 2 U) (ha : a < xm)
    (hmM : xm < xM) (hb : xM < b) (h2m : 0 < deriv (deriv U) xm)
    (h2M : deriv (deriv U) xM < 0)
    (hmax : ∀ y z, a ≤ z → z ≤ y → y ≤ b → xm ≤ y → (y, z) ≠ (xM, xm) →
      U y - U z < U xM - U xm) :
    (fun T => ∫ y in xm..b, ∫ z in a..y, Real.exp ((U y - U z) / T)) ~[𝓝[>] 0]
      fun T => 2 * Real.pi * T / √(deriv (deriv U) xm * |deriv (deriv U) xM|)
        * Real.exp ((U xM - U xm) / T) := by
  have hUc : Continuous U := hU.continuous
  obtain ⟨δ, hδ, hδm, hδM, hδb⟩ : ∃ δ > 0, δ < xm - a ∧ δ < (xM - xm) / 2 ∧ δ < b - xM := by
    have h : 0 < min (xm - a) (min ((xM - xm) / 2) (b - xM)) :=
      lt_min (sub_pos.2 ha) (lt_min (by linarith) (sub_pos.2 hb))
    refine ⟨_, half_pos h, ?_, ?_, ?_⟩
    · exact (half_lt_self h).trans_le (min_le_left _ _)
    · exact (half_lt_self h).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    · exact (half_lt_self h).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  -- the two one-dimensional integrals near the maximum and near the minimum
  set P : ℝ → ℝ := fun T => ∫ y in (xM - δ)..(xM + δ), Real.exp (U y / T) with hP
  set Q : ℝ → ℝ := fun T => ∫ z in (xm - δ)..(xm + δ), Real.exp (-U z / T) with hQ
  have hPe := isEquivalent_integral_exp_div (g := U) (a := xM - δ) (b := xM + δ) (c := xM)
    hUc.continuousOn ⟨by linarith, by linarith⟩ (fun y hy hne => by
      have h := hmax y xm ha.le (by linarith [hy.1]) (by linarith [hy.2])
        (by linarith [hy.1]) (by simp [hne])
      linarith) hU.contDiffAt h2M
  have hneg : deriv (deriv fun x => -U x) xm = -deriv (deriv U) xm := by
    have h : deriv (fun x => -U x) = fun x => -deriv U x := funext fun x => deriv.fun_neg
    rw [h, deriv.fun_neg]
  have hQe := isEquivalent_integral_exp_div (g := fun x => -U x) (a := xm - δ) (b := xm + δ)
    (c := xm) hUc.neg.continuousOn ⟨by linarith, by linarith⟩ (fun z hz hne => by
      have h := hmax xM z (by linarith [hz.1]) (by linarith [hz.2]) hb.le hmM.le (by simp [hne])
      linarith) hU.neg.contDiffAt (by rw [hneg]; exact neg_neg_of_pos h2m)
  rw [hneg, abs_neg, abs_of_pos h2m] at hQe
  set main : ℝ → ℝ := fun T => 2 * Real.pi * T
    / √(deriv (deriv U) xm * |deriv (deriv U) xM|) * Real.exp ((U xM - U xm) / T) with hmain
  have hPQ : (fun T => P T * Q T) ~[𝓝[>] 0] main := by
    refine (hPe.mul hQe).congr_right ?_
    filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
    have hsqrt : √(2 * Real.pi * T / |deriv (deriv U) xM|)
          * √(2 * Real.pi * T / deriv (deriv U) xm)
        = 2 * Real.pi * T / √(deriv (deriv U) xm * |deriv (deriv U) xM|) := by
      have h0 : 0 ≤ 2 * Real.pi * T := mul_nonneg Real.two_pi_pos.le hT.le
      rw [← Real.sqrt_mul (div_nonneg h0 (abs_nonneg _)), div_mul_div_comm,
        Real.sqrt_div (mul_nonneg h0 h0), Real.sqrt_mul_self h0,
        mul_comm |deriv (deriv U) xM|]
    have hexp : Real.exp (U xM / T) * Real.exp (-U xm / T) = Real.exp ((U xM - U xm) / T) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [Pi.mul_apply, hmain]
    rw [← hsqrt, ← hexp]
    ring
  -- the pairs away from `(x_M, x_m)`
  obtain ⟨η, hη, hgap⟩ : ∃ η > 0, ∀ y ∈ Icc xm b, ∀ z ∈ Icc a y,
      (δ ≤ |y - xM| ∨ δ ≤ |z - xm|) → U y - U z ≤ U xM - U xm - η := by
    set S : Set (ℝ × ℝ) := (Icc xm b ×ˢ Icc a b) ∩ {q | q.2 ≤ q.1}
      ∩ {q | δ ≤ |q.1 - xM| ∨ δ ≤ |q.2 - xm|} with hS
    have hScpt : IsCompact S := by
      refine ((isCompact_Icc.prod isCompact_Icc).inter_right
        (isClosed_le continuous_snd continuous_fst)).inter_right ?_
      exact (isClosed_le continuous_const (continuous_fst.sub continuous_const).abs).union
        (isClosed_le continuous_const (continuous_snd.sub continuous_const).abs)
    have hne : S.Nonempty := by
      refine ⟨(xm, xm), ⟨⟨⟨⟨le_rfl, by linarith⟩, ha.le, by linarith⟩, show xm ≤ xm from le_rfl⟩,
        Or.inl ?_⟩⟩
      change δ ≤ |xm - xM|
      rw [abs_of_neg (sub_neg.2 hmM)]
      linarith
    obtain ⟨q, hq, hqmax⟩ := hScpt.exists_isMaxOn hne (f := fun q => U q.1 - U q.2)
      ((hUc.comp continuous_fst).sub (hUc.comp continuous_snd)).continuousOn
    have hlt : U q.1 - U q.2 < U xM - U xm := by
      refine hmax q.1 q.2 hq.1.1.2.1 hq.1.2 hq.1.1.1.2 hq.1.1.1.1 fun h => ?_
      rw [Prod.mk.injEq] at h
      have h2 := hq.2
      change δ ≤ |q.1 - xM| ∨ δ ≤ |q.2 - xm| at h2
      rw [h.1, h.2, sub_self, sub_self, abs_zero, or_self] at h2
      exact h2.not_gt hδ
    refine ⟨_, sub_pos.2 hlt, fun y hy z hz h => ?_⟩
    have hmem : (y, z) ∈ S := ⟨⟨⟨hy, hz.1, hz.2.trans hy.2⟩, hz.2⟩, h⟩
    have h' : U y - U z ≤ U q.1 - U q.2 := hqmax hmem
    linarith
  set R : ℝ → ℝ := fun T => (∫ y in xm..b, ∫ z in a..y, Real.exp ((U y - U z) / T)) - P T * Q T
    with hR
  have hRbound : ∀ T, 0 < T → ‖R T‖
      ≤ (b - a) * (b - xm) * Real.exp ((U xM - U xm - η) / T) := by
    intro T hT
    set E := Real.exp ((U xM - U xm - η) / T) with hE
    have hc : Continuous fun z => Real.exp (-U z / T) := (hUc.neg.div_const T).rexp
    have hi : ∀ c d : ℝ, IntervalIntegrable (fun z => Real.exp (-U z / T)) volume c d :=
      fun c d => hc.intervalIntegrable c d
    set f : ℝ → ℝ := fun y => ∫ z in a..y, Real.exp ((U y - U z) / T) with hf
    have hfac : ∀ y c d : ℝ, ∫ z in c..d, Real.exp ((U y - U z) / T)
        = Real.exp (U y / T) * ∫ z in c..d, Real.exp (-U z / T) := by
      intro y c d
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z _ => ?_
      rw [← Real.exp_add]
      congr 1
      ring
    have hfc : Continuous f := by
      simp only [hf, hfac]
      exact (hUc.div_const T).rexp.mul (intervalIntegral.continuous_primitive hi a)
    have hfi : ∀ c d : ℝ, IntervalIntegrable f volume c d := fun c d => hfc.intervalIntegrable c d
    -- the integrand below the gap
    have hsmall : ∀ y ∈ Icc xm b, ∀ c d, a ≤ c → c ≤ d → d ≤ y →
        (∀ z ∈ Icc c d, δ ≤ |y - xM| ∨ δ ≤ |z - xm|) →
        ‖∫ z in c..d, Real.exp ((U y - U z) / T)‖ ≤ E * (d - c) := by
      intro y hy c d hac hcd hdy h
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun z hz => ?_).trans_eq
        (by rw [abs_of_nonneg (sub_nonneg.2 hcd)])
      rw [uIoc_of_le hcd] at hz
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, hE, Real.exp_le_exp]
      exact div_le_div_of_nonneg_right
        (hgap y hy z ⟨hac.trans hz.1.le, hz.2.trans hdy⟩ (h z (Ioc_subset_Icc_self hz))) hT.le
    have hout : ∀ c d, xm ≤ c → c ≤ d → d ≤ b → (∀ y ∈ Icc c d, δ ≤ |y - xM|) →
        ‖∫ y in c..d, f y‖ ≤ (b - a) * E * (d - c) := by
      intro c d hc1 hcd hdb h
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_).trans_eq
        (by rw [abs_of_nonneg (sub_nonneg.2 hcd)])
      rw [uIoc_of_le hcd] at hy
      have hy' : y ∈ Icc xm b := ⟨hc1.trans hy.1.le, hy.2.trans hdb⟩
      refine (hsmall y hy' a y le_rfl (ha.le.trans hy'.1) le_rfl
        fun z _ => Or.inl (h y (Ioc_subset_Icc_self hy))).trans ?_
      rw [mul_comm (b - a)]
      exact mul_le_mul_of_nonneg_left (by linarith [hy'.2]) (Real.exp_pos _).le
    have hmid : ‖(∫ y in (xM - δ)..(xM + δ), f y) - P T * Q T‖ ≤ (b - a) * E * (2 * δ) := by
      have hPQ' : P T * Q T = ∫ y in (xM - δ)..(xM + δ), Real.exp (U y / T) * Q T := by
        rw [intervalIntegral.integral_mul_const]
      have hQc : IntervalIntegrable (fun y => Real.exp (U y / T) * Q T) volume (xM - δ) (xM + δ) :=
        (((hUc.div_const T).rexp).mul continuous_const).intervalIntegrable _ _
      rw [hPQ', ← intervalIntegral.integral_sub (hfi _ _) hQc]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (b - a) * E)
        fun y hy => ?_).trans_eq
          (by rw [abs_of_nonneg (by linarith)]; ring)
      rw [uIoc_of_le (by linarith)] at hy
      have hy' : y ∈ Icc xm b := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hsplit : f y - Real.exp (U y / T) * Q T
          = (∫ z in a..(xm - δ), Real.exp ((U y - U z) / T))
            + ∫ z in (xm + δ)..y, Real.exp ((U y - U z) / T) := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals (hi a (xm - δ))
          (hi (xm - δ) (xm + δ))
        have h2 := intervalIntegral.integral_add_adjacent_intervals (hi a (xm + δ))
          (hi (xm + δ) y)
        simp only [hf, hfac, hQ]
        rw [← h2, ← h1]
        ring
      have hfar : ∀ z, z ≤ xm - δ ∨ xm + δ ≤ z → δ ≤ |y - xM| ∨ δ ≤ |z - xm| := by
        rintro z (h | h)
        · exact Or.inr (le_abs.2 (Or.inr (by linarith)))
        · exact Or.inr (le_abs.2 (Or.inl (by linarith)))
      have hxy : xm + δ ≤ y := by linarith [hy.1]
      have h1 := hsmall y hy' a (xm - δ) le_rfl (by linarith) (by linarith)
        fun z hz => hfar z (Or.inl hz.2)
      have h2 := hsmall y hy' (xm + δ) y (by linarith) hxy le_rfl
        fun z hz => hfar z (Or.inr hz.1)
      rw [hsplit]
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
      rw [← mul_add, mul_comm (b - a)]
      exact mul_le_mul_of_nonneg_left (by linarith [hy'.2]) (Real.exp_pos _).le
    have h1 := hout xm (xM - δ) le_rfl (by linarith) (by linarith)
      fun y hy => le_abs.2 (Or.inr (by linarith [hy.2]))
    have h3 := hout (xM + δ) b (by linarith) (by linarith) le_rfl
      fun y hy => le_abs.2 (Or.inl (by linarith [hy.1]))
    have hsum : R T = (∫ y in xm..(xM - δ), f y)
        + ((∫ y in (xM - δ)..(xM + δ), f y) - P T * Q T) + ∫ y in (xM + δ)..b, f y := by
      have e1 := intervalIntegral.integral_add_adjacent_intervals (hfi xm (xM - δ))
        (hfi (xM - δ) (xM + δ))
      have e2 := intervalIntegral.integral_add_adjacent_intervals (hfi xm (xM + δ))
        (hfi (xM + δ) b)
      simp only [hR]
      rw [← e2, ← e1]
      ring
    rw [hsum]
    refine (norm_add₃_le.trans (add_le_add (add_le_add h1 hmid) h3)).trans_eq ?_
    ring
  -- hence the rest is negligible
  have hsqrt : 0 < √(deriv (deriv U) xm * |deriv (deriv U) xM|) :=
    Real.sqrt_pos.2 (mul_pos h2m (abs_pos.2 h2M.ne))
  have hmain0 : ∀ T, 0 < T → 0 < main T := fun T hT =>
    mul_pos (div_pos (mul_pos Real.two_pi_pos hT) hsqrt) (Real.exp_pos _)
  have hRo : R =o[𝓝[>] 0] main := by
    refine (isLittleO_iff_tendsto' ?_).2 ?_
    · filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T) h
      exact absurd h (hmain0 T hT).ne'
    set C := (b - a) * (b - xm) * √(deriv (deriv U) xm * |deriv (deriv U) xM|) / (2 * Real.pi)
    have hlim : Tendsto (fun T => C * (Real.exp (-η / T) / T)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_exp_neg_div_div hη).const_mul C
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
    rw [norm_div, Real.norm_of_nonneg (hmain0 T hT).le, div_le_iff₀ (hmain0 T hT)]
    refine (hRbound T hT).trans_eq ?_
    have hexp : Real.exp ((U xM - U xm - η) / T)
        = Real.exp (-η / T) * Real.exp ((U xM - U xm) / T) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hs := hsqrt.ne'
    have hT0 := hT.ne'
    have hπ := Real.pi_ne_zero
    simp only [hmain, C]
    rw [hexp]
    field_simp
  refine (hPQ.add_isLittleO hRo).congr_left (Eventually.of_forall fun T => ?_)
  simp only [Pi.add_apply, hR]
  ring

end PhysicsMath.Mathematics
