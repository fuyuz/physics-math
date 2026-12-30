module

public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The renewal equation for waiting times with a density

Let `U` be a measure on `[0, ∞)` that satisfies the renewal equation
`U(φ) = φ(0) + ∫∫_0^∞ φ(x + u) k(u) du U(dx)`: apart from the start, every point of a renewal
process is a waiting time of density `k` after another one. Then `U = δ_0 + m(t) dt` with
`m(t) = ∫_{[0,t)} k(t - x) U(dx)`, and `U` has no atoms after the start. Pure analysis; nothing is
assumed about nature.

## Main results
- `lintegral_eq_of_renewalEquation`
- `measure_singleton_of_renewalEquation`

## References
- W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II, Ch. XI
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Set
open scoped ENNReal

variable {U : Measure ℝ} [SFinite U] {k : ℝ → ℝ≥0∞}

/-- **The density of a renewal measure**: apart from the start it is
`m(t) = ∫_{(-∞,t)} k(t - x) U(dx)`. -/
theorem lintegral_eq_of_renewalEquation (hk : Measurable k) (hU : ∀ᵐ x ∂U, 0 ≤ x)
    (heq : ∀ φ : ℝ → ℝ≥0∞, Measurable φ →
      ∫⁻ x, φ x ∂U = φ 0 + ∫⁻ x, (∫⁻ u in Ioi 0, φ (x + u) * k u) ∂U)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, φ x ∂U = φ 0 + ∫⁻ t in Ioi 0, φ t * ∫⁻ x in Iio t, k (t - x) ∂U := by
  set F : ℝ → ℝ → ℝ≥0∞ := fun x t => (Ioi x).indicator (fun t => φ t * k (t - x)) t with hF
  have hFm : Measurable (Function.uncurry F) := by
    have h : Function.uncurry F = {p : ℝ × ℝ | p.1 < p.2}.indicator
        fun p => φ p.2 * k (p.2 - p.1) := by
      funext p
      simp only [Function.uncurry, hF, indicator, mem_Ioi, mem_ofPred_eq]
    rw [h]
    exact ((hφ.comp measurable_snd).mul (hk.comp (measurable_snd.sub measurable_fst))).indicator
      (measurableSet_lt measurable_fst measurable_snd)
  have hinner : ∀ x, ∫⁻ u in Ioi 0, φ (x + u) * k u = ∫⁻ t, F x t := fun x => by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_sub_right_eq_self _ x]
    refine lintegral_congr fun t => ?_
    have hiff : t - x ∈ Ioi (0 : ℝ) ↔ t ∈ Ioi x := sub_pos
    simp only [hF]
    by_cases ht : t ∈ Ioi x
    · rw [indicator_of_mem (hiff.mpr ht), indicator_of_mem ht, add_sub_cancel]
    · rw [indicator_of_notMem (mt hiff.mp ht), indicator_of_notMem ht]
  rw [heq φ hφ, lintegral_congr hinner, lintegral_lintegral_swap hFm.aemeasurable]
  congr 1
  have h : ∀ t, ∫⁻ x, F x t ∂U = φ t * ∫⁻ x in Iio t, k (t - x) ∂U := fun t => by
    have h1 : ∀ x, F x t = (Iio t).indicator (fun x => φ t * k (t - x)) x := fun x => by
      simp only [hF, indicator, mem_Ioi, mem_Iio]
    rw [lintegral_congr h1, lintegral_indicator measurableSet_Iio,
      lintegral_const_mul _ (show Measurable fun x => k (t - x) from
        hk.comp (measurable_const.sub measurable_id))]
  rw [lintegral_congr h, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr_ae (ae_of_all _ fun t => ?_)
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem ht]
  rw [indicator_of_notMem ht]
  -- nothing happens before the start
  have h0 : ∫⁻ x in Iio t, k (t - x) ∂U = 0 := by
    refine setLIntegral_measure_zero _ _ (measure_mono_null ?_ (ae_iff.mp hU))
    exact fun x (hx : x < t) => not_le.mpr (hx.trans_le (not_lt.mp ht))
  dsimp only
  rw [h0, mul_zero]

/-- A renewal measure has no atoms after the start. -/
theorem measure_singleton_of_renewalEquation (hk : Measurable k) (hU : ∀ᵐ x ∂U, 0 ≤ x)
    (heq : ∀ φ : ℝ → ℝ≥0∞, Measurable φ →
      ∫⁻ x, φ x ∂U = φ 0 + ∫⁻ x, (∫⁻ u in Ioi 0, φ (x + u) * k u) ∂U)
    {t : ℝ} (ht : t ≠ 0) : U {t} = 0 := by
  rw [← lintegral_indicator_one (measurableSet_singleton t),
    lintegral_eq_of_renewalEquation hk hU heq
      (measurable_one.indicator (measurableSet_singleton t)),
    indicator_of_notMem (by simpa using ht.symm), zero_add]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  have h : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), x ≠ t :=
    ae_restrict_of_ae (by simp [ae_iff])
  filter_upwards [h] with x hx
  rw [indicator_of_notMem (by simpa using hx), zero_mul]

end PhysicsMath.Mathematics
