module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The integral of a fractional power of a singularity

For a probability measure on the line with a density at most `R` and `0 < s < 1`, the integral of
`|v - β|^{-s}` is bounded uniformly in `β ∈ ℂ`.

## Main results
- `lintegral_enorm_sub_rpow_neg_le`

## References
- M. Aizenman, S. Molchanov, *Localization at large disorder and at extreme energies: an
  elementary derivation*, Commun. Math. Phys. **157**, 245 (1993)
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Set Metric
open scoped ENNReal

/-- `∫_{-r}^{r} |t|^{-s} dt = 2 r^{1-s}/(1-s)`, as an upper bound for the Lebesgue integral. -/
private theorem lintegral_closedBall_rpow_neg {s r : ℝ} (hs1 : s < 1) (hr : 0 < r)
    (a : ℝ) :
    ∫⁻ v in closedBall a r, ENNReal.ofReal (|v - a| ^ (-s))
      = ENNReal.ofReal (2 * (r ^ (1 - s) / (1 - s))) := by
  have hint : IntervalIntegrable (fun t : ℝ => t ^ (-s)) volume 0 r :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hval : ∫ t in (0 : ℝ)..r, t ^ (-s) = r ^ (1 - s) / (1 - s) := by
    rw [integral_rpow (Or.inl (by linarith)), show -s + 1 = 1 - s by ring,
      Real.zero_rpow (by linarith), sub_zero]
  have hright : ∫⁻ t in Ioc (0 : ℝ) r, ENNReal.ofReal (|t| ^ (-s))
      = ENNReal.ofReal (r ^ (1 - s) / (1 - s)) := by
    rw [← hval, intervalIntegral.integral_of_le hr.le,
      ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).1
        hint) ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht =>
          Real.rpow_nonneg ht.1.le _))]
    exact setLIntegral_congr_fun measurableSet_Ioc fun t ht => by rw [abs_of_pos ht.1]
  have hleft : ∫⁻ t in Ico (-r) (0 : ℝ), ENNReal.ofReal (|t| ^ (-s))
      = ENNReal.ofReal (r ^ (1 - s) / (1 - s)) := by
    rw [← hright, ← (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding _ (Ico (-r) (0 : ℝ))]
    simp only [abs_neg]
    congr 2
    rw [show (Neg.neg : ℝ → ℝ) ⁻¹' Ico (-r) 0 = Ioc 0 r by
      ext t
      simp only [mem_preimage, mem_Ico, mem_Ioc, neg_le_neg_iff, neg_lt_zero, and_comm]]
  have hball : ∫⁻ v in closedBall a r, ENNReal.ofReal (|v - a| ^ (-s))
      = ∫⁻ t in Icc (-r) r, ENNReal.ofReal (|t| ^ (-s)) := by
    rw [← (measurePreserving_add_right volume a).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.addRight a).measurableEmbedding _ (closedBall a r)]
    simp only [add_sub_cancel_right]
    congr 2
    rw [show (fun t => t + a) ⁻¹' closedBall a r = Icc (-r) r by
      ext t
      rw [mem_preimage, mem_closedBall, Real.dist_eq, add_sub_cancel_right, abs_le, mem_Icc]]
  rw [hball, ← Ico_union_Icc_eq_Icc (neg_nonpos.2 hr.le) hr.le,
    lintegral_union measurableSet_Icc
      (disjoint_left.2 fun t (h : t ∈ Ico (-r) 0) (h' : t ∈ Icc 0 r) => not_le.2 h.2 h'.1),
    hleft, setLIntegral_congr Ioc_ae_eq_Icc.symm, hright,
    ← ENNReal.ofReal_add (div_nonneg (Real.rpow_nonneg hr.le _) (by linarith))
      (div_nonneg (Real.rpow_nonneg hr.le _) (by linarith)), two_mul]

/-- **A fractional singularity is integrable, uniformly in its position**: for a probability
measure `ν` with a density at most `R`, `∫ |v - β|^{-s} dν(v) ≤ (2R)^s (2 - s)/(1 - s)`. -/
theorem lintegral_enorm_sub_rpow_neg_le {ν : Measure ℝ} [IsProbabilityMeasure ν] {R s : ℝ}
    (hR : 0 < R) (hν : ν ≤ ENNReal.ofReal R • volume) (hs : 0 < s) (hs1 : s < 1) (β : ℂ) :
    ∫⁻ v : ℝ, ‖(v : ℂ) - β‖ₑ ^ (-s) ∂ν ≤ ENNReal.ofReal ((2 * R) ^ s * (2 - s) / (1 - s)) := by
  set r : ℝ := (2 * R)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  set a := β.re with ha
  have hna : ∀ᵐ v ∂ν, v ≠ a := by
    have h0 : ν {a} = 0 := by
      refine le_antisymm ((hν {a}).trans ?_) zero_le
      simp
    exact (measure_eq_zero_iff_ae_notMem.1 h0).mono fun v hv => hv
  have hpt : ∀ᵐ v : ℝ ∂ν, ‖(v : ℂ) - β‖ₑ ^ (-s)
      ≤ (closedBall a r).indicator (fun v => ENNReal.ofReal (|v - a| ^ (-s))) v
        + ENNReal.ofReal (r ^ (-s)) := by
    filter_upwards [hna] with v hv
    have hva : 0 < |v - a| := abs_pos.2 (sub_ne_zero.2 hv)
    have h1 : ‖(v : ℂ) - β‖ₑ ^ (-s) ≤ ENNReal.ofReal (|v - a| ^ (-s)) := by
      have hle : |v - a| ≤ ‖(v : ℂ) - β‖ := by
        simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm ((v : ℂ) - β)
      rw [← ENNReal.ofReal_rpow_of_pos hva, ← ofReal_norm, ENNReal.rpow_neg,
        ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle) hs.le)
    by_cases hvr : v ∈ closedBall a r
    · rw [indicator_of_mem hvr]
      exact h1.trans le_self_add
    · rw [indicator_of_notMem hvr, zero_add]
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [mem_closedBall, Real.dist_eq, not_le] at hvr
      exact Real.rpow_le_rpow_of_nonpos hr0 hvr.le (neg_nonpos.2 hs.le)
  have hball : ∫⁻ v in closedBall a r, ENNReal.ofReal (|v - a| ^ (-s)) ∂ν
      ≤ ENNReal.ofReal R * ENNReal.ofReal (2 * (r ^ (1 - s) / (1 - s))) := by
    refine (lintegral_mono' (Measure.restrict_mono subset_rfl hν) le_rfl).trans_eq ?_
    rw [Measure.restrict_smul, lintegral_smul_measure,
      lintegral_closedBall_rpow_neg hs1 hr0, smul_eq_mul]
  have hrs : r ^ (-s) = (2 * R) ^ s := by
    rw [hr, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
  have hr1s : R * (2 * (r ^ (1 - s) / (1 - s))) = r ^ (-s) / (1 - s) := by
    have h : r ^ (1 - s) = r * r ^ (-s) := by
      rw [sub_eq_add_neg, Real.rpow_add hr0, Real.rpow_one]
    have h2 : R * 2 * r = 1 := by
      rw [hr]
      field_simp
    rw [h, show R * (2 * (r * r ^ (-s) / (1 - s))) = R * 2 * r * (r ^ (-s) / (1 - s)) by ring,
      h2, one_mul]
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_indicator measurableSet_closedBall]
  have h1s : 0 < 1 - s := by linarith
  refine (add_le_add_left hball _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hR.le, hr1s, ← ENNReal.ofReal_add
    (div_nonneg (Real.rpow_nonneg hr0.le _) h1s.le) (Real.rpow_nonneg hr0.le _), hrs]
  congr 1
  field_simp
  ring

end PhysicsMath.Mathematics
