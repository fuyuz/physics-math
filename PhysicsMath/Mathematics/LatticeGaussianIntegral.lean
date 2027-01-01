module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.Mathematics.GaussianLatticeSum

/-!
# The integral of the sum of a Gaussian over the square lattice

The sum of `e^{-x|n|²}` over `n ∈ ℤ²`, `n ≠ 0`, is `θ(x)² - 1`. It behaves like `π/x` as `x → 0`
and decays exponentially, so its integral from `s` to `∞` grows like `π log (1/s)`. Pure analysis;
no physical assumption is used.

## Main results
- `integrableOn_latticeTheta_sq_sub_one`
- `tendsto_integral_latticeTheta_sq_sub_one_div_log`
-/

@[expose] public section

open Real MeasureTheory Filter Set intervalIntegral
open scoped Topology Interval

namespace PhysicsMath.Mathematics

variable {s x : ℝ}

/-- For `x ≥ 1` the terms `n ≠ 0` of `θ` decay like `e^{-x}`. -/
private theorem latticeTheta_sub_one_le (hx : 1 ≤ x) :
    latticeTheta x - 1 ≤ exp (1 - x) * (latticeTheta 1 - 1) := by
  have hsplit : ∀ t : ℝ, 0 < t → latticeTheta t - 1
      = ∑' n : ℤ, if n = 0 then 0 else exp (-t * (n : ℝ) ^ 2) := by
    intro t ht
    rw [latticeTheta, (summable_latticeTheta ht).tsum_eq_add_tsum_ite 0, Int.cast_zero,
      zero_pow two_ne_zero, mul_zero, exp_zero, add_sub_cancel_left]
  have hsum : ∀ t : ℝ, 0 < t →
      Summable fun n : ℤ => if n = 0 then (0 : ℝ) else exp (-t * (n : ℝ) ^ 2) := by
    intro t ht
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (summable_latticeTheta ht)
    · split_ifs <;> positivity
    · split_ifs
      · positivity
      · exact le_rfl
  have hx0 : 0 < x := one_pos.trans_le hx
  rw [hsplit x hx0, hsplit 1 one_pos, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun n => ?_) (hsum x hx0) ((hsum 1 one_pos).mul_left _)
  split_ifs with hn
  · rw [mul_zero]
  rw [← exp_add, exp_le_exp]
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ n ^ 2 := by
      have := sq_pos_of_ne_zero hn
      omega
    exact_mod_cast this
  nlinarith

private theorem aestronglyMeasurable_latticeTheta :
    AEStronglyMeasurable latticeTheta (volume.restrict (Ioi 0)) := by
  have h : AntitoneOn latticeTheta (Ioi 0) := fun a ha _ _ hab => latticeTheta_le_of_le ha hab
  exact (aemeasurable_restrict_of_antitoneOn measurableSet_Ioi h).aestronglyMeasurable

/-- `θ(x)² - 1` is integrable away from zero. -/
theorem integrableOn_latticeTheta_sq_sub_one (hs : 0 < s) :
    IntegrableOn (fun x => latticeTheta x ^ 2 - 1) (Ioi s) := by
  have hm : AEStronglyMeasurable (fun x => latticeTheta x ^ 2 - 1) (volume.restrict (Ioi 0)) :=
    (aestronglyMeasurable_latticeTheta.pow 2).sub aestronglyMeasurable_const
  have hnonneg : ∀ x : ℝ, 0 < x → 0 ≤ latticeTheta x ^ 2 - 1 := fun x hx =>
    sub_nonneg.2 (one_le_pow₀ (one_le_latticeTheta hx))
  -- the tail from `1` on
  have htail : IntegrableOn (fun x => latticeTheta x ^ 2 - 1) (Ioi 1) := by
    set K := exp 1 * (latticeTheta 1 - 1) * (latticeTheta 1 + 1) with hK
    refine Integrable.mono' ((integrableOn_exp_neg_Ioi 1).const_mul K)
      (hm.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x (hx : 1 < x) => ?_)
    have hx0 : 0 < x := one_pos.trans hx
    have h1 := latticeTheta_sub_one_le hx.le
    have h2 : latticeTheta x + 1 ≤ latticeTheta 1 + 1 :=
      add_le_add (latticeTheta_le_of_le one_pos hx.le) le_rfl
    have h3 := one_le_latticeTheta hx0
    have h4 := one_le_latticeTheta one_pos
    rw [norm_of_nonneg (hnonneg x hx0)]
    refine le_trans (le_of_eq (show latticeTheta x ^ 2 - 1
      = (latticeTheta x - 1) * (latticeTheta x + 1) by ring)) ?_
    refine (mul_le_mul h1 h2 (by linarith) (mul_nonneg (exp_pos _).le (by linarith))).trans_eq ?_
    rw [hK, sub_eq_add_neg, exp_add]
    ring
  rcases le_or_gt 1 s with h1 | h1
  · exact htail.mono_set (Ioi_subset_Ioi h1)
  rw [← Ioc_union_Ioi_eq_Ioi h1.le]
  refine IntegrableOn.union ?_ htail
  refine Integrable.mono' (integrableOn_const (C := latticeTheta s ^ 2) measure_Ioc_lt_top.ne)
    (hm.mono_set fun x hx => hs.trans hx.1) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx => ?_)
  have hx0 : 0 < x := hs.trans hx.1
  rw [norm_of_nonneg (hnonneg x hx0)]
  have h := pow_le_pow_left₀ (zero_le_one.trans (one_le_latticeTheta hx0))
    (latticeTheta_le_of_le hs hx.1.le) 2
  linarith

/-- **The integral of the lattice sum grows logarithmically**:
`∫_s^∞ (θ(x)² - 1) dx / log (1/s) → π` as `s → 0`. -/
theorem tendsto_integral_latticeTheta_sq_sub_one_div_log :
    Tendsto (fun s => (∫ x in Ioi s, (latticeTheta x ^ 2 - 1)) / -log s) (𝓝[>] 0) (𝓝 π) := by
  obtain ⟨K, hK0, hK⟩ := exists_latticeTheta_pow_sub_one_le 2
  -- near zero the sum is `π/x` up to a bounded error
  have hbound : ∀ x : ℝ, 0 < x → |latticeTheta x ^ 2 - π / x| ≤ K / π := by
    intro x hx
    have hp : 0 < π ^ 2 / x := by positivity
    have h := hK _ hp
    rw [sq_sqrt hp.le] at h
    have heq : latticeTheta x ^ 2 = π / x * latticeTheta (π ^ 2 / x) ^ 2 := by
      rw [latticeTheta_eq_poisson hx, mul_pow, sq_sqrt (by positivity)]
    have h1 : (1 : ℝ) ≤ latticeTheta (π ^ 2 / x) ^ 2 := one_le_pow₀ (one_le_latticeTheta hp)
    have hpx : 0 ≤ π / x := by positivity
    have h2 : latticeTheta x ^ 2 - π / x = π / x * (latticeTheta (π ^ 2 / x) ^ 2 - 1) := by
      rw [heq]
      ring
    rw [h2, abs_of_nonneg (mul_nonneg hpx (sub_nonneg.2 h1))]
    refine (mul_le_mul_of_nonneg_left h hpx).trans_eq ?_
    have := hx.ne'
    have := pi_ne_zero
    field_simp
  set J := fun s => ∫ x in Ioi s, (latticeTheta x ^ 2 - 1) with hJ
  have herr : ∀ s, 0 < s → s < 1 → |J s - π * -log s| ≤ K / π + 1 + |J 1| := by
    intro s hs hs1
    have hint := integrableOn_latticeTheta_sq_sub_one hs
    have hsplit : J s = (∫ x in s..1, (latticeTheta x ^ 2 - 1)) + J 1 :=
      (integral_interval_add_Ioi hint (integrableOn_latticeTheta_sq_sub_one one_pos)).symm
    have h0 : (0 : ℝ) ∉ uIcc s 1 := by
      rw [uIcc_of_le hs1.le]
      exact fun h => (hs.trans_le h.1).false
    have hinv : IntervalIntegrable (fun x : ℝ => π / x) volume s 1 :=
      (continuousOn_const.div continuousOn_id
        fun x hx => ne_of_mem_of_not_mem hx h0).intervalIntegrable
    have hf : IntervalIntegrable (fun x => latticeTheta x ^ 2 - 1) volume s 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs1.le).2
        (hint.mono_set Ioc_subset_Ioi_self)
    have hlog : ∫ x in s..1, π / x = π * -log s := by
      simp_rw [div_eq_mul_inv]
      rw [intervalIntegral.integral_const_mul, integral_inv h0, one_div, log_inv]
    have hle : ‖∫ x in s..1, (latticeTheta x ^ 2 - 1 - π / x)‖ ≤ (K / π + 1) * |1 - s| := by
      refine norm_integral_le_of_norm_le_const fun x hx => ?_
      rw [uIoc_of_le hs1.le] at hx
      have h := abs_le.1 (hbound x (hs.trans hx.1))
      rw [norm_eq_abs, abs_le]
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [intervalIntegral.integral_sub hf hinv, hlog, norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 hs1.le)] at hle
    have hK1 : (K / π + 1) * (1 - s) ≤ K / π + 1 :=
      mul_le_of_le_one_right (by positivity) (sub_le_self _ hs.le)
    rw [hsplit, add_sub_right_comm]
    exact (abs_add_le _ _).trans (add_le_add (hle.trans hK1) le_rfl)
  have hlog : Tendsto (fun s => -log s) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  have hrem : Tendsto (fun s => (J s - π * -log s) / -log s) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := K / π + 1 + |J 1|)).div_atTop hlog)
    filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
    have hl : 0 < -log s := neg_pos.2 (log_neg hs.1 hs.2)
    rw [norm_div, norm_of_nonneg hl.le]
    exact div_le_div_of_nonneg_right (herr s hs.1 hs.2) hl.le
  have h := hrem.add_const π
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
  have hl : log s ≠ 0 := (log_neg hs.1 hs.2).ne
  have : -log s ≠ 0 := neg_ne_zero.2 hl
  rw [sub_div, mul_div_cancel_right₀ _ this, sub_add_cancel]

end PhysicsMath.Mathematics
