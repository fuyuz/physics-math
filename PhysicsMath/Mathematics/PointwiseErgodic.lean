module

public import Mathlib.Dynamics.BirkhoffSum.Maximal
public import Mathlib.Dynamics.Ergodic.Ergodic

/-!
# The pointwise ergodic theorem for ergodic maps

For an ergodic measure-preserving map `T` of a probability space and an integrable `f`, the
averages `(1/n) ∑_{k<n} f(T^k x)` tend to `∫ f` for almost every `x` (Birkhoff). It follows from
the maximal ergodic theorem of Mathlib. Pure mathematics; no physical assumption is used.

## Main results
- `Ergodic.ae_tendsto_birkhoffAverage`

## Not covered
Maps that are not ergodic, where the limit is a conditional expectation.

## References
- G. D. Birkhoff, *Proof of the ergodic theorem*, Proc. Natl. Acad. Sci. **17**, 656 (1931)
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped Topology

namespace PhysicsMath.Mathematics

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {T : α → α} {f : α → ℝ}

/-- The average over `n + 1` steps in terms of the average over `n` steps from the next point. -/
theorem birkhoffAverage_succ_eq (T : α → α) (f : α → ℝ) (n : ℕ) (x : α) :
    birkhoffAverage ℝ T f (n + 1) x
      = (f x + n * birkhoffAverage ℝ T f n (T x)) / (n + 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [birkhoffAverage, birkhoffSum_one]
  have h : (n : ℝ) * birkhoffAverage ℝ T f n (T x) = birkhoffSum T f n (T x) := by
    rw [birkhoffAverage, smul_eq_mul, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hn)]
  rw [h, birkhoffAverage, birkhoffSum_succ', smul_eq_mul, Nat.cast_succ, inv_mul_eq_div]
  rfl

/-- The points whose averages exceed some number larger than `a` again and again. -/
private def frequentlyAbove (T : α → α) (f : α → ℝ) (a : ℝ) : Set α :=
  {x | ∃ b > a, ∃ᶠ n in atTop, b < birkhoffAverage ℝ T f n x}

private theorem preimage_frequentlyAbove (T : α → α) (f : α → ℝ) (a : ℝ) :
    T ⁻¹' frequentlyAbove T f a = frequentlyAbove T f a := by
  ext x
  -- both `((n + 1) c - n b)` and `(n c - n b)` tend to `-∞` for `c < b`
  have large : ∀ {b c : ℝ}, c < b → ∀ d : ℝ, ∀ᶠ n : ℕ in atTop, d < n * (b - c) := by
    intro b c h d
    exact (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 h)).eventually_gt_atTop d
  constructor
  · rintro ⟨b, hb, h⟩
    obtain ⟨c, hac, hcb⟩ := exists_between hb
    refine ⟨c, hac, (tendsto_add_atTop_nat 1).frequently ?_⟩
    refine (h.and_eventually (large hcb (c - f x))).mono fun n hn => ?_
    rw [birkhoffAverage_succ_eq, lt_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hn.1.le n.cast_nonneg (α := ℝ)
    linarith [hn.2]
  · rintro ⟨b, hb, h⟩
    obtain ⟨c, hac, hcb⟩ := exists_between hb
    refine ⟨c, hac, ?_⟩
    have h' : ∃ᶠ n in atTop, b < birkhoffAverage ℝ T f (n + 1) x := by
      rw [← map_add_atTop_eq_nat 1] at h
      exact h
    refine (h'.and_eventually ((large hcb (f x - b)).and (eventually_gt_atTop 0))).mono
      fun n hn => ?_
    obtain ⟨h1, h2, h3⟩ := hn
    rw [birkhoffAverage_succ_eq, lt_div_iff₀ (by positivity)] at h1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast h3
    refine lt_of_mul_lt_mul_left ?_ hn0.le
    linarith

private theorem measurableSet_frequentlyAbove (hT : Measurable T) (hf : Measurable f) (a : ℝ) :
    MeasurableSet (frequentlyAbove T f a) := by
  have h : frequentlyAbove T f a = ⋃ q : {q : ℚ // a < q}, ⋂ N : ℕ, ⋃ n ≥ N,
      {x | ((q : ℚ) : ℝ) < birkhoffAverage ℝ T f n x} := by
    ext x
    simp only [frequentlyAbove, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter,
      frequently_atTop, Subtype.exists, exists_prop]
    constructor
    · rintro ⟨b, hb, h⟩
      obtain ⟨q, haq, hqb⟩ := exists_rat_btwn hb
      exact ⟨q, haq, fun N => (h N).imp fun n hn => ⟨hn.1, hqb.trans hn.2⟩⟩
    · rintro ⟨q, haq, h⟩
      exact ⟨q, haq, fun N => (h N).imp fun n hn => ⟨hn.1, hn.2⟩⟩
  rw [h]
  have hm : ∀ n, Measurable fun x => birkhoffAverage ℝ T f n x := by
    intro n
    simp only [birkhoffAverage, birkhoffSum]
    exact measurable_const.mul (Finset.measurable_fun_sum _ fun k _ => hf.comp (hT.iterate k))
  exact .iUnion fun q => .iInter fun N => .biUnion (Set.to_countable _) fun n _ =>
    measurableSet_lt measurable_const (hm n)

variable [IsProbabilityMeasure μ]

/-- The averages do not stay above a number larger than the integral. -/
private theorem measure_frequentlyAbove (hT : Ergodic T μ) (hf : Measurable f)
    (hfi : Integrable f μ) {a : ℝ} (ha : ∫ x, f x ∂μ < a) :
    ∀ᵐ x ∂μ, x ∉ frequentlyAbove T f a := by
  have hE := measurableSet_frequentlyAbove hT.measurable hf a
  rcases hT.toPreErgodic.ae_mem_or_ae_notMem hE.nullMeasurableSet
    (by rw [preimage_frequentlyAbove]) with h | h
  swap
  · exact h
  exfalso
  have hpos : ∀ᵐ x ∂μ, x ∈ {x | 0 < birkhoffSumSup T (f - fun _ => a) x} := by
    filter_upwards [h] with x hx
    obtain ⟨b, hb, hfr⟩ := hx
    obtain ⟨n, hn1, hn⟩ := frequently_atTop.1 hfr 1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [birkhoffAverage, smul_eq_mul, inv_mul_eq_div, lt_div_iff₀ hn0] at hn
    have h2 : birkhoffSum T (f - fun _ => a) n x = birkhoffSum T f n x - n * a := by
      simp only [birkhoffSum, Pi.sub_apply, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    refine lt_iSup_iff.2 ⟨n, EReal.coe_pos.2 ?_⟩
    rw [h2, sub_pos, mul_comm]
    exact (mul_lt_mul_of_pos_right hb hn0).trans hn
  have key := setIntegral_birkhoffSumSup_nonneg μ hT.toMeasurePreserving
    (g := f - fun _ => a) (hfi.sub (integrable_const a))
  rw [Measure.restrict_eq_self_of_ae_mem hpos, integral_sub' hfi (integrable_const a),
    integral_const, probReal_univ,
    one_smul] at key
  linarith

/-- **Birkhoff's pointwise ergodic theorem** for an ergodic map: for almost every point the
averages along the orbit tend to the integral. -/
theorem _root_.Ergodic.ae_tendsto_birkhoffAverage (hT : Ergodic T μ) (hfi : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T f n x) atTop (𝓝 (∫ y, f y ∂μ)) := by
  -- it is enough to treat a measurable function
  obtain ⟨g, hg, hfg⟩ := hfi.aestronglyMeasurable.aemeasurable
  have hgi : Integrable g μ := hfi.congr hfg
  have hsum : ∀ᵐ x ∂μ, ∀ n, birkhoffAverage ℝ T f n x = birkhoffAverage ℝ T g n x := by
    have h : ∀ᵐ x ∂μ, ∀ k, f (T^[k] x) = g (T^[k] x) :=
      ae_all_iff.2 fun k =>
        (hT.toMeasurePreserving.iterate k).quasiMeasurePreserving.ae hfg
    filter_upwards [h] with x hx n
    simp only [birkhoffAverage, birkhoffSum, hx]
  -- the upper bound, for `g` and for `-g`
  have upper : ∀ h : α → ℝ, Measurable h → Integrable h μ → ∀ᵐ x ∂μ, ∀ k : ℕ,
      ∀ᶠ n in atTop, birkhoffAverage ℝ T h n x ≤ ∫ y, h y ∂μ + 1 / (k + 1) := by
    intro h hm hi
    refine ae_all_iff.2 fun k => ?_
    have hk : (0 : ℝ) < 1 / (k + 1) := by positivity
    have hk2 : (0 : ℝ) < 1 / (k + 1) / 2 := by positivity
    filter_upwards [measure_frequentlyAbove hT hm hi (a := ∫ y, h y ∂μ + 1 / (k + 1) / 2)
      (by linarith)] with x hx
    by_contra hcon
    refine hx ⟨∫ y, h y ∂μ + 1 / (k + 1), by linarith, ?_⟩
    exact (not_eventually.1 hcon).mono fun n hn => not_le.1 hn
  filter_upwards [hsum, upper g hg hgi, upper (-g) hg.neg hgi.neg] with x hx hu hl
  rw [integral_congr_ae hfg]
  simp only [hx]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hu k, hl k] with n h1 h2
  rw [birkhoffAverage_neg, integral_neg'] at h2
  simp only [Pi.neg_apply] at h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end PhysicsMath.Mathematics
