module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# The sum of the products `s^n / ((s+1) ⋯ (s+n))` for large `s`

`∑_n s^n / ((s+1) ⋯ (s+n)) ~ √(π s/2)` for `s → ∞` (the sum is one plus the function `Q` of
Ramanujan for integral `s`). The terms lie between `e^{-n(n+1)/(2s)}` and `e^{-n(n+1)/(2(s+n))}`,
so for `n = ⌊t√s⌋` they tend to `e^{-t²/2}`; dominated convergence gives the integral of a
Gaussian. Pure analysis; no physical assumption is used.

## Main results
- `tendsto_tsum_risingRatio_div_sqrt`
-/

@[expose] public section

open Real Set Filter Finset MeasureTheory
open scoped Topology

namespace PhysicsMath.Mathematics

/-- The product `s^n / ((s+1) ⋯ (s+n))`. -/
private noncomputable def risingRatio (s : ℝ) (n : ℕ) : ℝ := ∏ k ∈ range n, s / (s + k + 1)

private theorem sum_range_add_one (n : ℕ) :
    ∑ k ∈ range n, ((k : ℝ) + 1) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private theorem exp_le_risingRatio {s : ℝ} (hs : 0 < s) (n : ℕ) :
    exp (-(n * (n + 1) / (2 * s))) ≤ risingRatio s n := by
  have e : -((n : ℝ) * (n + 1) / (2 * s)) = ∑ k ∈ range n, -(((k : ℝ) + 1) / s) := by
    rw [sum_neg_distrib, ← sum_div, sum_range_add_one, div_div]
  rw [e, exp_sum]
  refine prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun k _ => ?_
  have h : 0 < s + k + 1 := by positivity
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (div_pos hs h), inv_div]
  refine le_trans (le_of_eq ?_) (add_one_le_exp _)
  field_simp
  ring

private theorem risingRatio_le_exp {s : ℝ} (hs : 0 < s) (n : ℕ) :
    risingRatio s n ≤ exp (-(n * (n + 1) / (2 * (s + n)))) := by
  have e : -((n : ℝ) * (n + 1) / (2 * (s + n))) = ∑ k ∈ range n, -(((k : ℝ) + 1) / (s + n)) := by
    rw [sum_neg_distrib, ← sum_div, sum_range_add_one, div_div]
  rw [e, exp_sum]
  refine prod_le_prod₀ (fun k _ => div_nonneg hs.le (by positivity)) fun k hk => ?_
  have h : 0 < s + k + 1 := by positivity
  have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.1 hk
  have h1 : s / (s + k + 1) = -(((k : ℝ) + 1) / (s + k + 1)) + 1 := by
    field_simp
    ring
  rw [h1]
  refine (add_one_le_exp _).trans (exp_le_exp.2 (neg_le_neg ?_))
  exact div_le_div_of_nonneg_left (by positivity) h (by linarith)

private theorem risingRatio_nonneg {s : ℝ} (hs : 0 < s) (n : ℕ) : 0 ≤ risingRatio s n :=
  (exp_pos _).le.trans (exp_le_risingRatio hs n)

/-- The integrable bound for `t ↦ risingRatio s ⌊t√s⌋`, uniform in `s ≥ 1`. -/
private theorem risingRatio_floor_le {s t : ℝ} (hs : 1 ≤ s) (ht : 0 ≤ t) :
    risingRatio s ⌊t * √s⌋₊ ≤ 2 * exp (-(1 / 4) * (t - 2)) := by
  have hs0 : 0 < s := one_pos.trans_le hs
  have hr : 1 ≤ √s := one_le_sqrt.2 hs
  set n := ⌊t * √s⌋₊ with hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlow : t * √s - 1 ≤ n := by
    have := Nat.lt_floor_add_one (t * √s)
    rw [← hn] at this
    linarith
  refine (risingRatio_le_exp hs0 n).trans ?_
  have hsum : 0 < 2 * (s + n) := by positivity
  rw [two_mul (exp _)]
  rcases le_total (n : ℝ) s with h | h
  · refine le_add_of_le_of_nonneg (exp_le_exp.2 ?_) (exp_pos _).le
    have h1 : (n : ℝ) ^ 2 / (4 * s) ≤ n * (n + 1) / (2 * (s + n)) := by
      rw [div_le_div_iff₀ (by positivity) hsum]
      nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (sub_nonneg.2 h), mul_nonneg hn0 hs0.le]
    set u := (n : ℝ) / √s with hu
    have hu2 : u ^ 2 / 4 = (n : ℝ) ^ 2 / (4 * s) := by
      rw [hu, div_pow, sq_sqrt hs0.le, div_div, mul_comm s]
    have hut : t - 1 ≤ u := by
      rw [hu, le_div_iff₀ (by positivity)]
      linarith [mul_comm (t - 1) √s]
    nlinarith [sq_nonneg (u - 1 / 2)]
  · refine le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.2 ?_)
    have h1 : (n : ℝ) / 4 ≤ n * (n + 1) / (2 * (s + n)) := by
      rw [div_le_div_iff₀ (by norm_num) hsum]
      nlinarith [mul_nonneg hn0 (sub_nonneg.2 h)]
    have h2 : t - 1 ≤ (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hr ht
      linarith
    linarith

private theorem tendsto_risingRatio_floor {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun s => risingRatio s ⌊t * √s⌋₊) atTop (𝓝 (exp (-(t ^ 2 / 2)))) := by
  set n : ℝ → ℝ := fun s => (⌊t * √s⌋₊ : ℝ) with hn
  have hinv : Tendsto (fun s : ℝ => (√s)⁻¹) atTop (𝓝 0) :=
    tendsto_sqrt_atTop.inv_tendsto_atTop
  have hratio : Tendsto (fun s => n s / √s) atTop (𝓝 t) := by
    have := (tendsto_nat_floor_mul_div_atTop ht).comp tendsto_sqrt_atTop
    simpa only [Function.comp_def] using this
  have hsmall : Tendsto (fun s => n s / s) atTop (𝓝 0) := by
    have := hratio.mul hinv
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    rw [← div_eq_mul_inv, div_div, mul_self_sqrt hs.le]
  have hlo : Tendsto (fun s => n s * (n s + 1) / (2 * s)) atTop (𝓝 (t ^ 2 / 2)) := by
    have := (hratio.mul (hratio.add hinv)).div_const 2
    rw [add_zero, ← sq] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    have h1 : (√s) ^ 2 = s := sq_sqrt hs.le
    have h2 : √s ≠ 0 := (sqrt_pos.2 hs).ne'
    have h3 := hs.ne'
    rw [eq_div_iff (by positivity : (2 : ℝ) * s ≠ 0)]
    field_simp
    rw [h1]
    ring
  have hhi : Tendsto (fun s => n s * (n s + 1) / (2 * (s + n s))) atTop (𝓝 (t ^ 2 / 2)) := by
    have := hlo.div (hsmall.const_add 1) (by norm_num : (1 : ℝ) + 0 ≠ 0)
    rw [add_zero, div_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    have h1 : 0 < s + n s := add_pos_of_pos_of_nonneg hs (Nat.cast_nonneg _)
    have h3 := hs.ne'
    simp only [Pi.div_apply]
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((continuous_exp.tendsto _).comp hlo.neg) ((continuous_exp.tendsto _).comp hhi.neg) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with s hs
    exact exp_le_risingRatio hs _
  · filter_upwards [eventually_gt_atTop 0] with s hs
    exact risingRatio_le_exp hs _

private theorem integrableOn_risingBound :
    IntegrableOn (fun t : ℝ => 2 * exp (-(1 / 4) * (t - 2))) (Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ => 2 * exp (1 / 2) * exp (-(1 / 4) * t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (2 * exp (1 / 2))
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  change 2 * exp (1 / 2) * exp (-(1 / 4) * t) = 2 * exp (-(1 / 4) * (t - 2))
  rw [mul_assoc, ← exp_add]
  ring_nf

/-- The sum of the products as an integral over a step function. -/
private theorem tsum_risingRatio_div_sqrt {s : ℝ} (hs : 1 ≤ s) :
    (∑' n, risingRatio s n) / √s = ∫ t in Ioi (0 : ℝ), risingRatio s ⌊t * √s⌋₊ := by
  have hs0 : 0 < s := one_pos.trans_le hs
  have hr : 0 < √s := sqrt_pos.2 hs0
  set f : ℝ → ℝ := fun u => risingRatio s ⌊u⌋₊ with hf
  have hfm : Measurable f := (measurable_from_nat (f := risingRatio s)).comp Nat.measurable_floor
  have hint : IntegrableOn (fun t => f (t * √s)) (Ioi 0) := by
    refine integrableOn_risingBound.mono'
      (hfm.comp (measurable_id.mul_const _)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_of_nonneg (risingRatio_nonneg hs0 _)]
    exact risingRatio_floor_le hs (le_of_lt ht)
  have hfi : IntegrableOn f (Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_right_iff f 0 hr).1 hint
    rwa [zero_mul] at this
  have hU : (⋃ n : ℕ, Set.Ico (n : ℝ) (n + 1)) = Set.Ici 0 := by
    ext u
    simp only [mem_iUnion, Set.mem_Ico, Set.mem_Ici]
    constructor
    · rintro ⟨n, h1, _⟩
      exact (Nat.cast_nonneg n).trans h1
    · intro hu
      exact ⟨⌊u⌋₊, Nat.floor_le hu, Nat.lt_floor_add_one u⟩
  have hsum := hasSum_integral_iUnion (f := f) (μ := volume)
    (s := fun n : ℕ => Set.Ico (n : ℝ) (n + 1)) (fun _ => measurableSet_Ico)
    (fun m n h => by
      have := pairwise_disjoint_Ico_intCast ℝ (Nat.cast_injective.ne h : (m : ℤ) ≠ n)
      simpa only [Function.onFun, Int.cast_natCast] using this)
    (hU ▸ (integrableOn_Ici_iff_integrableOn_Ioi).2 hfi)
  have hterm : ∀ n : ℕ, ∫ u in Set.Ico (n : ℝ) (n + 1), f u = risingRatio s n := fun n => by
    rw [setIntegral_congr_fun (g := fun _ => risingRatio s n) measurableSet_Ico
      fun u hu => by simp only [hf, Nat.floor_eq_on_Ico n u hu]]
    simp
  simp only [hterm, hU, integral_Ici_eq_integral_Ioi] at hsum
  rw [hsum.tsum_eq, integral_comp_mul_right_Ioi f 0 hr, zero_mul, smul_eq_mul, inv_mul_eq_div]

/-- **`∑ s^n / ((s+1) ⋯ (s+n)) ~ √(π s/2)`**. -/
theorem tendsto_tsum_risingRatio_div_sqrt :
    Tendsto (fun s : ℝ => (∑' n : ℕ, ∏ k ∈ range n, s / (s + k + 1)) / √s) atTop
      (𝓝 (√(π / 2))) := by
  have hg : ∫ t in Ioi (0 : ℝ), exp (-(t ^ 2 / 2)) = √(π / 2) := by
    have h := integral_gaussian_Ioi (1 / 2)
    have e : √(π / (1 / 2)) / 2 = √(π / 2) := by
      rw [show π / (1 / 2) = 2 ^ 2 * (π / 2) by ring, sqrt_mul (sq_nonneg _),
        sqrt_sq two_pos.le]
      ring
    rw [e] at h
    refine (setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_).trans h
    ring_nf
  rw [← hg]
  have hdom : Tendsto (fun s => ∫ t in Ioi (0 : ℝ), risingRatio s ⌊t * √s⌋₊) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), exp (-(t ^ 2 / 2)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => 2 * exp (-(1 / 4) * (t - 2))) (Eventually.of_forall fun s => ?_) ?_
      integrableOn_risingBound ?_
    · exact ((measurable_from_nat (f := risingRatio s)).comp
        (Nat.measurable_floor.comp (measurable_id.mul_const _))).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 1] with s hs
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_of_nonneg (risingRatio_nonneg (one_pos.trans_le hs) _)]
      exact risingRatio_floor_le hs (le_of_lt ht)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact tendsto_risingRatio_floor (le_of_lt ht)
  refine hdom.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with s hs
  exact (tsum_risingRatio_div_sqrt hs).symm

end PhysicsMath.Mathematics
