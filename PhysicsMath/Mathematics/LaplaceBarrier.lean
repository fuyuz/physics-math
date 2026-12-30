module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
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
    -- the double integral over the triangle, and the product over a box inside it
    set F : ℝ × ℝ → ℝ := fun q => Real.exp ((U q.1 - U q.2) / T) with hF
    set S : Set (ℝ × ℝ) := {q | q.1 ∈ Ioc xm b ∧ q.2 ∈ Ioc a q.1} with hS
    set B := Ioc (xM - δ) (xM + δ) ×ˢ Ioc (xm - δ) (xm + δ) with hB
    have hSm : MeasurableSet S :=
      (measurable_fst measurableSet_Ioc).inter
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd measurable_fst))
    have hSsub : S ⊆ Ioc xm b ×ˢ Ioc a b := fun q hq => ⟨hq.1, hq.2.1, hq.2.2.trans hq.1.2⟩
    have hBS : B ⊆ S := fun q hq => by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have hbox : volume (Ioc xm b ×ˢ Ioc a b) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
    have hFc : Continuous F :=
      (((hUc.comp continuous_fst).sub (hUc.comp continuous_snd)).div_const T).rexp
    have hFi : IntegrableOn F S :=
      (hFc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (hSsub.trans (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
    have hI : ∫ q in S, F q = ∫ y in xm..b, ∫ z in a..y, Real.exp ((U y - U z) / T) := by
      have h : ∀ y, ∫ z, S.indicator F (y, z)
          = (Ioc xm b).indicator (fun y => ∫ z in a..y, F (y, z)) y := by
        intro y
        by_cases hy : y ∈ Ioc xm b
        · rw [indicator_of_mem hy, intervalIntegral.integral_of_le (ha.trans hy.1).le,
            ← integral_indicator measurableSet_Ioc]
          congr 1
          funext z
          by_cases hz : z ∈ Ioc a y
          · rw [indicator_of_mem (show (y, z) ∈ S from ⟨hy, hz⟩), indicator_of_mem hz]
          · rw [indicator_of_notMem (show (y, z) ∉ S from fun h => hz h.2),
              indicator_of_notMem hz]
        · rw [indicator_of_notMem hy]
          exact integral_eq_zero_of_ae (ae_of_all _ fun z => indicator_of_notMem
            (show (y, z) ∉ S from fun h => hy h.1) _)
      rw [← integral_indicator hSm, Measure.volume_eq_prod,
        integral_prod _ ((integrable_indicator_iff hSm).2 hFi)]
      simp only [h]
      rw [integral_indicator measurableSet_Ioc,
        intervalIntegral.integral_of_le (hmM.trans hb).le]
    have hPQ' : ∫ q in B, F q = P T * Q T := by
      simp only [hP, hQ]
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith), ← setIntegral_prod_mul,
        ← Measure.volume_eq_prod]
      refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) fun q _ => ?_
      simp only [hF]
      rw [← Real.exp_add]
      congr 1
      ring
    have hdiff : R T = ∫ q in S \ B, F q := by
      rw [setIntegral_sdiff (measurableSet_Ioc.prod measurableSet_Ioc) hFi hBS, hI, hPQ']
    have hvol : volume.real (S \ B) ≤ (b - a) * (b - xm) := by
      refine (measureReal_mono (sdiff_subset.trans hSsub) hbox.ne).trans_eq ?_
      rw [Measure.volume_eq_prod, measureReal_prod_prod,
        Real.volume_real_Ioc_of_le (hmM.trans hb).le,
        Real.volume_real_Ioc_of_le (ha.trans (hmM.trans hb)).le, mul_comm]
    rw [hdiff, mul_comm]
    refine (norm_setIntegral_le_of_norm_le_const
      ((measure_mono (sdiff_subset.trans hSsub)).trans_lt hbox) fun q hq => ?_).trans
      (mul_le_mul_of_nonneg_left hvol (Real.exp_pos _).le)
    obtain ⟨⟨hy, hz⟩, hqB⟩ := hq
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    refine div_le_div_of_nonneg_right (hgap q.1 (Ioc_subset_Icc_self hy) q.2
      (Ioc_subset_Icc_self hz) ?_) hT.le
    by_contra h
    rw [not_or, not_le, not_le, abs_lt, abs_lt] at h
    exact hqB ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩,
      by linarith [h.2.1], by linarith [h.2.2]⟩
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
