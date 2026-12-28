module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul
public import PhysicsMath.Mathematics.VectorBrownian

/-!
# The size of the noise on a short time interval

The moments of the increment of a vector of Brownian motions, taken at the end of a short time
interval and averaged over it. They bound the error terms in Itô's formula in the mean
(`ItoMean.lean`). Pure probability; no physical assumption is used.

## Main definitions
- `meanIncrementSize W t h`: the average over `[t, t + h]` of the size of `W s - W t`

## Main results
- `integral_meanIncrementSize_pow_le`: its moments
- `integral_noiseSize_le`: the moments of the total size of the noise

## References
- E. Nelson, *Dynamical Theories of Brownian Motion*, Princeton University Press (1967)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Metric intervalIntegral
open scoped Topology NNReal

namespace PhysicsMath.Mathematics

variable {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {W : ℝ≥0 → Ω → Fin k → ℝ}

/-- The average over `[t, t + h]` of the size of the increment of the noise since `t`. -/
noncomputable def meanIncrementSize (W : ℝ≥0 → Ω → Fin k → ℝ) (t h : ℝ≥0) (ω : Ω) : ℝ :=
  (h : ℝ)⁻¹ * ∫ s in (t : ℝ)..t + h, ∑ i, |W s.toNNReal ω i - W t ω i|

theorem meanIncrementSize_nonneg (t h : ℝ≥0) (ω : Ω) : 0 ≤ meanIncrementSize W t h ω :=
  mul_nonneg (inv_nonneg.2 h.coe_nonneg)
      (intervalIntegral.integral_nonneg (le_add_of_nonneg_right h.coe_nonneg)
    fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)

variable (hW : IsVectorBrownian W P)

include hW

/-- The moments of the averaged increment, by Jensen's inequality and Fubini's theorem. -/
theorem integral_meanIncrementSize_pow_le (p : ℕ) : ∃ C, 0 ≤ C ∧ ∀ t h : ℝ≥0, 0 < h →
    Integrable (fun ω => meanIncrementSize W t h ω ^ (p + 1)) P ∧
      ∫ ω, meanIncrementSize W t h ω ^ (p + 1) ∂P ≤ C * √(h : ℝ) ^ (p + 1) := by
  have := hW.isProbabilityMeasure
  obtain ⟨C, hC0, hC⟩ := hW.integral_sum_abs_increment_pow_le p
  refine ⟨C, hC0, fun t h hh => ?_⟩
  have hhr : (0 : ℝ) < h := hh
  set g : ℝ → Ω → ℝ := fun s ω => ∑ i, |W s.toNNReal ω i - W t ω i| with hg
  have hgc : ∀ ω, Continuous fun s => g s ω := fun ω =>
    continuous_finsetSum _ fun i _ => ((((continuous_apply i).comp
      ((hW.continuous ω).comp continuous_real_toNNReal))).sub continuous_const).abs
  have hgm : ∀ s, Measurable (g s) := fun s => Finset.measurable_sum _ fun i _ =>
    continuous_abs.measurable.comp ((hW.measurable_eval _ i).sub (hW.measurable_eval _ i))
  have hg0 : ∀ s ω, 0 ≤ g s ω := fun s ω => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hjoint : StronglyMeasurable (Function.uncurry g) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hgc
      fun s => (hgm s).stronglyMeasurable
  have hle : (t : ℝ) ≤ t + h := le_add_of_nonneg_right h.coe_nonneg
  set μ := volume.restrict (Ioc (t : ℝ) (t + h)) with hμ
  have hinc : ∀ s ∈ Ioc (t : ℝ) (t + h), Integrable (fun ω => g s ω ^ (p + 1)) P ∧
      ∫ ω, g s ω ^ (p + 1) ∂P ≤ C * √(h : ℝ) ^ (p + 1) := by
    intro s hs
    have hs0 : 0 ≤ s := t.coe_nonneg.trans hs.1.le
    set r : ℝ≥0 := s.toNNReal - t with hr
    have hts : t + r = s.toNNReal := by
      refine add_tsub_cancel_of_le ?_
      exact (Real.le_toNNReal_iff_coe_le hs0).2 hs.1.le
    have hrh : (r : ℝ) ≤ h := by
      have h1 : ((t + r : ℝ≥0) : ℝ) = s := by rw [hts, Real.coe_toNNReal s hs0]
      rw [NNReal.coe_add] at h1
      linarith [hs.2]
    have heq : (fun ω => g s ω ^ (p + 1))
        = fun ω => IsVectorBrownian.incrementSize W t r ω ^ (p + 1) := by
      funext ω
      simp only [hg, IsVectorBrownian.incrementSize, hts]
    rw [heq]
    refine ⟨hW.integrable_incrementSize_pow t r _, (hC t r).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt hrh) _) hC0
  have hjm : AEStronglyMeasurable (Function.uncurry fun s ω => g s ω ^ (p + 1)) (μ.prod P) :=
    (hjoint.pow (p + 1)).aestronglyMeasurable
  have hprod : Integrable (Function.uncurry fun s ω => g s ω ^ (p + 1)) (μ.prod P) := by
    rw [integrable_prod_iff hjm]
    refine ⟨?_, ?_⟩
    · rw [hμ]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using (hinc s hs).1
    · refine Integrable.mono' (g := fun _ => C * √(h : ℝ) ^ (p + 1)) (integrable_const _)
        hjm.norm.integral_prod_right' ?_
      rw [hμ]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have : ∀ ω, ‖Function.uncurry (fun s ω => g s ω ^ (p + 1)) (s, ω)‖ = g s ω ^ (p + 1) :=
        fun ω => Real.norm_of_nonneg (pow_nonneg (hg0 s ω) _)
      simp only [this]
      rw [Real.norm_of_nonneg (MeasureTheory.integral_nonneg fun ω => pow_nonneg (hg0 s ω) _)]
      exact (hinc s hs).2
  -- Jensen's inequality for the average over the time interval.
  have hjensen : ∀ ω, meanIncrementSize W t h ω ^ (p + 1) ≤ (h : ℝ)⁻¹
        * ∫ s, g s ω ^ (p + 1) ∂μ := by
    intro ω
    have hvol : volume.real (Ioc (t : ℝ) (t + h)) = h := by
      rw [Real.volume_real_Ioc_of_le hle, add_sub_cancel_left]
    have havg : ∀ f : ℝ → ℝ, (⨍ s in Ioc (t : ℝ) (t + h), f s)
        = (h : ℝ)⁻¹ * ∫ s in Ioc (t : ℝ) (t + h), f s := by
      intro f
      rw [setAverage_eq, hvol, smul_eq_mul]
    have hj := (convexOn_pow (p + 1)).map_set_average_le (μ := volume) (t := Ioc (t : ℝ) (t + h))
      (f := fun s => g s ω) (continuous_pow _).continuousOn isClosed_Ici
      (by rw [Real.volume_Ioc, add_sub_cancel_left]; simpa using hh.ne')
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (ae_of_all _ fun s => hg0 s ω) (hgc ω).integrableOn_Ioc
      ((hgc ω).pow _).integrableOn_Ioc
    rw [havg, havg] at hj
    unfold meanIncrementSize
    rw [intervalIntegral.integral_of_le hle]
    exact hj
  have hright : Integrable (fun ω => (h : ℝ)⁻¹ * ∫ s, g s ω ^ (p + 1) ∂μ) P :=
    hprod.integral_prod_right.const_mul _
  have hAm : AEStronglyMeasurable (fun ω => meanIncrementSize W t h ω ^ (p + 1)) P := by
    have h1 : StronglyMeasurable fun ω => ∫ s, g s ω ∂μ := hjoint.integral_prod_left'
    have h2 : (fun ω => meanIncrementSize W t h ω) = fun ω => (h : ℝ)⁻¹ * ∫ s, g s ω ∂μ := by
      funext ω
      rw [meanIncrementSize, intervalIntegral.integral_of_le hle]
    exact ((h2 ▸ h1.const_mul _).pow _).aestronglyMeasurable
  have hint : Integrable (fun ω => meanIncrementSize W t h ω ^ (p + 1)) P := by
    refine hright.mono' hAm (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (meanIncrementSize_nonneg t h ω) _)]
    exact hjensen ω
  refine ⟨hint, (MeasureTheory.integral_mono hint hright hjensen).trans ?_⟩
  rw [MeasureTheory.integral_const_mul, ← integral_integral_swap hprod]
  have h1 : ∫ s, ∫ ω, g s ω ^ (p + 1) ∂P ∂μ ≤ ∫ _ in Ioc (t : ℝ) (t + h),
      C * √(h : ℝ) ^ (p + 1) := by
    refine integral_mono_ae hprod.integral_prod_left (integrable_const _) ?_
    rw [hμ]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using (hinc s hs).2
  rw [setIntegral_const, Real.volume_real_Ioc_of_le hle, add_sub_cancel_left, smul_eq_mul] at h1
  refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 h.coe_nonneg)).trans_eq ?_
  field_simp

/-- The moments of the total size of the noise on a short time interval. -/
theorem integral_noiseSize_le : ∃ C, 0 ≤ C ∧ ∀ t h : ℝ≥0, 0 < h → h ≤ 1 →
    let Z := fun ω => meanIncrementSize W t h ω + IsVectorBrownian.incrementSize W t h ω
    Integrable Z P ∧ Integrable (fun ω => Z ω ^ 2) P ∧ Integrable (fun ω => Z ω ^ 3) P ∧
      ∫ ω, (1 + Z ω) * (h + Z ω) ∂P ≤ C * √(h : ℝ) ∧
      ∫ ω, (h + Z ω) ^ 2 ∂P ≤ C * h ∧
      ∫ ω, (h + Z ω) ^ 3 ∂P ≤ C * h * √(h : ℝ) := by
  have := hW.isProbabilityMeasure
  -- the moments of the sum
  have hmom : ∀ p : ℕ, ∃ C, 0 ≤ C ∧ ∀ t h : ℝ≥0, 0 < h →
      Integrable (fun ω => (meanIncrementSize W t h ω
        + IsVectorBrownian.incrementSize W t h ω) ^ (p + 1)) P ∧
      ∫ ω, (meanIncrementSize W t h ω + IsVectorBrownian.incrementSize W t h ω) ^ (p + 1) ∂P
        ≤ C * √(h : ℝ) ^ (p + 1) := by
    intro p
    obtain ⟨C1, hC1, h1⟩ := integral_meanIncrementSize_pow_le hW p
    obtain ⟨C2, hC2, h2⟩ := hW.integral_sum_abs_increment_pow_le p
    refine ⟨2 ^ p * (C1 + C2), by positivity, fun t h hh => ?_⟩
    obtain ⟨hA, hAle⟩ := h1 t h hh
    have hV := hW.integrable_incrementSize_pow t h (p + 1)
    have hle : ∀ ω, (meanIncrementSize W t h ω + IsVectorBrownian.incrementSize W t h ω) ^ (p + 1)
        ≤ 2 ^ p * (meanIncrementSize W t h ω ^ (p + 1)
          + IsVectorBrownian.incrementSize W t h ω ^ (p + 1)) := fun ω =>
      add_pow_le (meanIncrementSize_nonneg t h ω)
        (IsVectorBrownian.incrementSize_nonneg t h ω) (p + 1)
    have hAm : AEStronglyMeasurable (fun ω => meanIncrementSize W t h ω) P := by
      obtain ⟨_, _, h0⟩ := integral_meanIncrementSize_pow_le hW 0
      have := (h0 t h hh).1.aestronglyMeasurable
      simpa using this
    have hVm : AEStronglyMeasurable (fun ω => IsVectorBrownian.incrementSize W t h ω) P := by
      have := (hW.integrable_incrementSize_pow t h 1).aestronglyMeasurable
      simpa using this
    have hsum : Integrable (fun ω => 2 ^ p * (meanIncrementSize W t h ω ^ (p + 1)
        + IsVectorBrownian.incrementSize W t h ω ^ (p + 1))) P := (hA.add hV).const_mul _
    have hint : Integrable (fun ω => (meanIncrementSize W t h ω
        + IsVectorBrownian.incrementSize W t h ω) ^ (p + 1)) P := by
      refine hsum.mono' ((hAm.add hVm).pow _) (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg (pow_nonneg (add_nonneg (meanIncrementSize_nonneg t h ω)
        (IsVectorBrownian.incrementSize_nonneg t h ω)) _)]
      exact hle ω
    refine ⟨hint, (MeasureTheory.integral_mono hint hsum hle).trans ?_⟩
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hA hV, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [add_mul]
    exact add_le_add hAle (h2 t h)
  obtain ⟨C1, hC1, m1⟩ := hmom 0
  obtain ⟨C2, hC2, m2⟩ := hmom 1
  obtain ⟨C3, hC3, m3⟩ := hmom 2
  set C := (1 + 2 * C1 + C2) + (1 + 2 * C1 + C2) + (1 + 3 * C1 + 3 * C2 + C3) with hC
  refine ⟨C, by positivity, fun t h hh hh1 => ?_⟩
  intro Z
  obtain ⟨i1, l1⟩ := m1 t h hh
  obtain ⟨i2, l2⟩ := m2 t h hh
  obtain ⟨i3, l3⟩ := m3 t h hh
  simp only [zero_add, pow_one] at i1 l1
  change Integrable Z P at i1
  change ∫ ω, Z ω ∂P ≤ _ at l1
  change Integrable (fun ω => Z ω ^ 2) P at i2
  change ∫ ω, Z ω ^ 2 ∂P ≤ _ at l2
  change Integrable (fun ω => Z ω ^ 3) P at i3
  change ∫ ω, Z ω ^ 3 ∂P ≤ _ at l3
  set q := √(h : ℝ) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q ≤ 1 := by
    rw [hq, Real.sqrt_le_one]
    exact_mod_cast hh1
  have hqh : q ^ 2 = h := Real.sq_sqrt h.coe_nonneg
  have hh1r : (h : ℝ) ≤ 1 := by exact_mod_cast hh1
  have hhq : (h : ℝ) ≤ q := by
    rw [← hqh]
    nlinarith
  have hl2 : ∫ ω, Z ω ^ 2 ∂P ≤ C2 * h := by rwa [hqh] at l2
  have hl3 : ∫ ω, Z ω ^ 3 ∂P ≤ C3 * h * q := by
    rw [pow_succ, hqh, ← mul_assoc] at l3
    exact l3
  have hh0 : (0 : ℝ) ≤ h := h.coe_nonneg
  have e1 : ∫ ω, (1 + Z ω) * (h + Z ω) ∂P
      = h + (1 + h) * ∫ ω, Z ω ∂P + ∫ ω, Z ω ^ 2 ∂P := by
    have : ∀ ω, (1 + Z ω) * (h + Z ω) = h + (1 + h) * Z ω + Z ω ^ 2 := fun ω => by ring
    simp only [this]
    rw [MeasureTheory.integral_add ((integrable_const _).fun_add (i1.const_mul _)) i2,
      MeasureTheory.integral_add (integrable_const _) (i1.const_mul _),
        MeasureTheory.integral_const, MeasureTheory.integral_const_mul,
      probReal_univ, one_smul]
  have e2 : ∫ ω, (h + Z ω) ^ 2 ∂P = h ^ 2 + 2 * h * ∫ ω, Z ω ∂P + ∫ ω, Z ω ^ 2 ∂P := by
    have : ∀ ω, (h + Z ω) ^ 2 = h ^ 2 + 2 * h * Z ω + Z ω ^ 2 := fun ω => by ring
    simp only [this]
    rw [MeasureTheory.integral_add ((integrable_const _).fun_add (i1.const_mul _)) i2,
      MeasureTheory.integral_add (integrable_const _) (i1.const_mul _),
        MeasureTheory.integral_const, MeasureTheory.integral_const_mul,
      probReal_univ, one_smul]
  have e3 : ∫ ω, (h + Z ω) ^ 3 ∂P = h ^ 3 + 3 * h ^ 2 * ∫ ω, Z ω ∂P
      + 3 * h * ∫ ω, Z ω ^ 2 ∂P + ∫ ω, Z ω ^ 3 ∂P := by
    have : ∀ ω, (h + Z ω) ^ 3 = h ^ 3 + 3 * h ^ 2 * Z ω + 3 * h * Z ω ^ 2 + Z ω ^ 3 :=
      fun ω => by ring
    simp only [this]
    rw [MeasureTheory.integral_add (((integrable_const _).fun_add (i1.const_mul _)).fun_add
        (i2.const_mul _)) i3,
      MeasureTheory.integral_add ((integrable_const _).fun_add (i1.const_mul _)) (i2.const_mul _),
      MeasureTheory.integral_add (integrable_const _) (i1.const_mul _),
        MeasureTheory.integral_const, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, probReal_univ, one_smul]
  have hz : ∫ ω, Z ω ∂P ≤ C1 * q := l1
  refine ⟨i1, i2, i3, ?_, ?_, ?_⟩
  · rw [e1]
    have h1 : (1 + (h : ℝ)) * ∫ ω, Z ω ∂P ≤ 2 * (C1 * q) := by
      refine (mul_le_mul_of_nonneg_left hz (by positivity)).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hC1 hq0)
    have h2 : C2 * (h : ℝ) ≤ C2 * q := mul_le_mul_of_nonneg_left hhq hC2
    have h3 : (1 + 2 * C1 + C2) * q ≤ C * q := by
      refine mul_le_mul_of_nonneg_right ?_ hq0
      rw [hC]
      linarith
    linear_combination hhq + h1 + h2 + h3 + hl2
  · rw [e2]
    have h1 : 2 * (h : ℝ) * ∫ ω, Z ω ∂P ≤ 2 * h * C1 := by
      refine mul_le_mul_of_nonneg_left (hz.trans ?_) (by positivity)
      exact mul_le_of_le_one_right hC1 hq1
    have h2 : (h : ℝ) ^ 2 ≤ h := by nlinarith
    have h3 : (1 + 2 * C1 + C2) * h ≤ C * h := by
      refine mul_le_mul_of_nonneg_right ?_ hh0
      rw [hC]
      linarith
    linear_combination h1 + h2 + h3 + hl2
  · rw [e3]
    have h0 : (h : ℝ) ^ 2 ≤ h := by nlinarith
    have h1 : (h : ℝ) ^ 3 ≤ h * q := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (h0.trans hhq) hh0
    have h2 : 3 * (h : ℝ) ^ 2 * ∫ ω, Z ω ∂P ≤ 3 * C1 * (h * q) := by
      have := mul_le_mul_of_nonneg_left hz (by positivity : (0 : ℝ) ≤ 3 * h ^ 2)
      have h4 := mul_le_mul_of_nonneg_right h0 (by positivity : (0 : ℝ) ≤ 3 * C1 * q)
      linear_combination this + h4
    have h3 : 3 * (h : ℝ) * ∫ ω, Z ω ^ 2 ∂P ≤ 3 * C2 * (h * q) := by
      have := mul_le_mul_of_nonneg_left hl2 (by positivity : (0 : ℝ) ≤ 3 * h)
      have h4 := mul_le_mul_of_nonneg_left hhq (by positivity : (0 : ℝ) ≤ 3 * C2 * h)
      linear_combination this + h4
    have h4 : (1 + 3 * C1 + 3 * C2 + C3) * (h * q) ≤ C * (h * q) := by
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hh0 hq0)
      rw [hC]
      linarith
    linear_combination h1 + h2 + h3 + h4 + hl3

end PhysicsMath.Mathematics
