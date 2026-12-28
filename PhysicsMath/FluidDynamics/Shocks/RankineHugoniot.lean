module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import PhysicsMath.FluidDynamics.Shocks.ConservationLaw

/-!
# Shocks: the condition of Rankine and Hugoniot, and the non-uniqueness of weak solutions

A step from `u_l` to `u_r` that moves with the speed `s` satisfies the balance in integral form
exactly if `s (u_l - u_r) = j(u_l) - j(u_r)`. For Burgers' current `j = u²/2` and the initial step
from `0` to `1` there are two solutions: the moving step with speed `1/2`, and the fan `u = x/t`.
So the integral form does not determine the solution. Lax's entropy condition
`c(u_l) > s > c(u_r)`, with `c = j'`, excludes the first: a shock must be run into by the
characteristics from both sides.

## Physical assumptions
The balance in integral form (`ConservationLaw.lean`). The condition of Lax is a criterion that
selects among the solutions; it is stated as a definition and not derived from the balance.

## Main definitions
- `shockStep u_l u_r s`: the moving step
- `burgersFan`: the fan from `0` to `1`
- `LaxCondition c u_l u_r s`: `c(u_r) < s < c(u_l)`

## Main results
- `integralBalance_shockStep_iff`: **the condition of Rankine and Hugoniot**
- `integralBalance_burgersFan`: the fan is a solution
- `two_solutions_of_burgers`: two different solutions with the same initial data
- `laxCondition_burgers_iff`: for Burgers' current and the speed of Rankine and Hugoniot, the
  condition of Lax says `u_l > u_r`

## Not covered
The existence and uniqueness of entropy solutions (Lax, Oleinik, Kruzkov).

## References
- P. D. Lax, *Hyperbolic systems of conservation laws II*, Commun. Pure Appl. Math. **10**, 537
  (1957)
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace PhysicsMath.FluidDynamics.Shocks

/-- The step from `u_l` on the left to `u_r` on the right, which moves with the speed `s`. -/
noncomputable def shockStep (ul ur s : ℝ) : ℝ → ℝ → ℝ :=
  fun t x => if x < s * t then ul else ur

private theorem intervalIntegrable_of_bounded {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (h : ∀ x, ‖f x‖ ≤ C) (a b : ℝ) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_const (c := C)).mono_fun' hf.aestronglyMeasurable (ae_of_all _ h)

/-- A step between two values, as a function of the position of the step, is integrable. -/
private theorem intervalIntegrable_ite {p : ℝ → Prop} [DecidablePred p]
    (hp : MeasurableSet {x | p x}) (c d a b : ℝ) :
    IntervalIntegrable (fun x => if p x then c else d) volume a b :=
  intervalIntegrable_of_bounded (Measurable.ite hp measurable_const measurable_const)
    (C := max ‖c‖ ‖d‖) (fun x => by
      split_ifs
      exacts [le_max_left _ _, le_max_right _ _]) a b

/-- The content of `[a, b]` for a step at `p` is given by the position `p` cut off to `[a, b]`. -/
private theorem integral_ite_lt {a b : ℝ} (hab : a ≤ b) (ul ur p : ℝ) :
    ∫ x in a..b, (if x < p then ul else ur)
      = ul * (max a (min b p) - a) + ur * (b - max a (min b p)) := by
  set m := max a (min b p) with hm
  have ham : a ≤ m := le_max_left _ _
  have hmb : m ≤ b := max_le hab (min_le_left _ _)
  have hi : ∀ c d : ℝ, IntervalIntegrable (fun x => if x < p then ul else ur) volume c d :=
    intervalIntegrable_ite measurableSet_Iio ul ur
  have h1 : ∫ x in a..m, (if x < p then ul else ur) = ∫ _ in a..m, ul := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume m] with x hx hxm
    rw [uIoc_of_le ham] at hxm
    have hxm' : x < m := lt_of_le_of_ne hxm.2 hx
    have : x < p := by
      rcases lt_max_iff.1 hxm' with h | h
      · exact absurd h (not_lt.2 hxm.1.le)
      · exact h.trans_le (min_le_right _ _)
    exact ite_eq_left this
  have h2 : ∫ x in m..b, (if x < p then ul else ur) = ∫ _ in m..b, ur := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [uIoc_of_le hmb] at hx
    refine ite_eq_right (not_lt.2 ?_)
    have h3 : min b p < x := lt_of_le_of_lt (le_max_right _ _) hx.1
    rcases min_lt_iff.1 h3 with h | h
    · exact absurd h (not_lt.2 hx.2)
    · exact h.le
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi a m) (hi m b), h1, h2,
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  ring

/-- `+1` if the step is in `(a, b]`: the indicator of `a < st` minus that of `b < st`. -/
private noncomputable def inside (s a b t : ℝ) : ℝ :=
  (if a < s * t then 1 else 0) - (if b < s * t then 1 else 0)

private theorem intervalIntegrable_inside (s a b c d : ℝ) :
    IntervalIntegrable (inside s a b) volume c d := by
  have hm : ∀ e : ℝ, Measurable fun t => if e < s * t then (1 : ℝ) else 0 := fun e =>
    Measurable.ite (measurableSet_lt measurable_const (measurable_const.mul measurable_id))
      measurable_const measurable_const
  refine intervalIntegrable_of_bounded ((hm a).sub (hm b)) (C := 2) (fun t => ?_) c d
  simp only [Pi.sub_apply]
  split_ifs <;> norm_num

/-- The cut-off position changes with the speed `s` while the step is inside the interval. -/
private theorem integral_speed_inside {a b s t₁ t₂ : ℝ} (hab : a < b) (ht : t₁ ≤ t₂) :
    ∫ t in t₁..t₂, s * inside s a b t
      = max a (min b (s * t₂)) - max a (min b (s * t₁)) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  refine MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le
    (fun t => max a (min b (s * t))) _ ht
    (s := {a / s, b / s}) ((countable_singleton _).insert _) (by fun_prop) (fun t ht' => ?_)
    ((intervalIntegrable_inside s a b _ _).const_mul s)
  have hne : ∀ e : ℝ, t ≠ e / s → s * t ≠ e := fun e h h' =>
    h (by rw [← h', mul_div_cancel_left₀ _ hs])
  simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or] at ht'
  have hlin : HasDerivAt (fun t => s * t) s t := by
    simpa using (hasDerivAt_id t).const_mul s
  have hc : ContinuousAt (fun t => s * t) t := hlin.continuousAt
  unfold inside
  rcases lt_or_gt_of_ne (hne a ht'.2.1) with h1 | h1
  · rw [ite_eq_right h1.not_gt, ite_eq_right (h1.trans hab).not_gt, sub_self, mul_zero]
    refine (hasDerivAt_const t a).congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually_lt_const h1] with r hr
    exact max_eq_left ((min_le_right _ _).trans hr.le)
  rcases lt_or_gt_of_ne (hne b ht'.2.2) with h2 | h2
  · rw [ite_eq_left h1, ite_eq_right h2.not_gt, sub_zero, mul_one]
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually_const_lt h1, hc.eventually_lt_const h2] with r hr hr'
    rw [min_eq_right hr'.le, max_eq_right hr.le]
  · rw [ite_eq_left h1, ite_eq_left h2, sub_self, mul_zero]
    refine (hasDerivAt_const t b).congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually_const_lt h2] with r hr
    rw [min_eq_left hr.le, max_eq_right hab.le]

private theorem flux_shockStep (j : ℝ → ℝ) (ul ur s a b t : ℝ) :
    j (shockStep ul ur s t a) - j (shockStep ul ur s t b) = (j ul - j ur) * inside s a b t := by
  unfold shockStep inside
  split_ifs <;> ring

/-- The two sides of the balance for a moving step. -/
private theorem balance_shockStep (j : ℝ → ℝ) (ul ur s : ℝ) {a b t₁ t₂ : ℝ} (hab : a < b)
    (ht : t₁ ≤ t₂) :
    ((∫ x in a..b, shockStep ul ur s t₂ x) - ∫ x in a..b, shockStep ul ur s t₁ x)
        - ∫ t in t₁..t₂, (j (shockStep ul ur s t a) - j (shockStep ul ur s t b))
      = (s * (ul - ur) - (j ul - j ur)) * ∫ t in t₁..t₂, inside s a b t := by
  have h := integral_speed_inside (s := s) hab ht
  rw [intervalIntegral.integral_const_mul] at h
  simp only [flux_shockStep, intervalIntegral.integral_const_mul]
  simp only [shockStep, integral_ite_lt hab.le]
  linear_combination (ur - ul) * h

/-- **The condition of Rankine and Hugoniot**: a step that moves with the speed `s` satisfies the
balance exactly if `s (u_l - u_r) = j(u_l) - j(u_r)`. -/
theorem integralBalance_shockStep_iff (j : ℝ → ℝ) (ul ur s : ℝ) :
    IntegralBalance j (shockStep ul ur s) ↔ s * (ul - ur) = j ul - j ur := by
  constructor
  · intro h
    set τ : ℝ := 1 / (|s| + 1) with hτ
    have hτ0 : 0 < τ := by positivity
    have hI : ∫ t in 0..τ, inside s (-1) 1 t = τ := by
      have h1 : EqOn (inside s (-1) 1) (fun _ => 1) (uIcc 0 τ) := by
        intro t ht
        rw [uIcc_of_le hτ0.le] at ht
        have h2 : |s * t| < 1 := by
          rw [abs_mul, abs_of_nonneg ht.1]
          refine (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg s)).trans_lt ?_
          rw [hτ, mul_one_div, div_lt_one (by positivity)]
          exact lt_add_one _
        rw [abs_lt] at h2
        rw [inside, ite_eq_left h2.1, ite_eq_right h2.2.not_gt, sub_zero]
      rw [intervalIntegral.integral_congr h1]
      simp
    have key := balance_shockStep j ul ur s (a := -1) (b := 1) (by norm_num) hτ0.le
    rw [h.balance (-1) 1 0 τ (by norm_num) le_rfl hτ0, sub_self, hI, eq_comm, mul_eq_zero,
      sub_eq_zero] at key
    exact key.resolve_right hτ0.ne'
  · refine fun h => ⟨fun t _ => intervalIntegrable_ite measurableSet_Iio ul ur,
      fun x t₁ t₂ _ _ => ?_, fun a b t₁ t₂ hab _ ht => ?_⟩
    · simp only [shockStep, apply_ite j]
      exact intervalIntegrable_ite (measurableSet_lt measurable_const
        (measurable_const.mul measurable_id)) _ _ _ _
    rw [← sub_eq_zero, balance_shockStep j ul ur s hab ht.le, h, sub_self, zero_mul]

/-! ### The fan -/

/-- The fan of Burgers' equation: `0` for `x ≤ 0`, `x/t` for `0 < x < t`, and `1` beyond. -/
noncomputable def burgersFan : ℝ → ℝ → ℝ :=
  fun t x => if x ≤ 0 then 0 else if x < t then x / t else 1

/-- An antiderivative of the fan in `x`. -/
private noncomputable def fanPrimitive (t x : ℝ) : ℝ :=
  max 0 (min x t) ^ 2 / (2 * t) + max 0 (x - t)

private theorem measurable_burgersFan : Measurable ↿burgersFan := by
  refine Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
    (measurable_snd.div measurable_fst) measurable_const

private theorem norm_burgersFan_le {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : ‖burgersFan t x‖ ≤ 1 := by
  unfold burgersFan
  split_ifs with h1 h2
  · simp
  · rw [not_le] at h1
    rw [Real.norm_of_nonneg (div_nonneg h1.le ht)]
    exact div_le_one_of_le₀ h2.le ht
  · simp

private theorem fanPrimitive_of_nonpos {t x : ℝ} (ht : 0 ≤ t) (hx : x ≤ 0) :
    fanPrimitive t x = 0 := by
  rw [fanPrimitive, max_eq_left ((min_le_left _ _).trans hx), max_eq_left (by linarith)]
  simp

private theorem fanPrimitive_of_lt {t x : ℝ} (hx : 0 < x) (h : x < t) :
    fanPrimitive t x = x ^ 2 / (2 * t) := by
  rw [fanPrimitive, min_eq_left h.le, max_eq_right hx.le, max_eq_left (by linarith), add_zero]

private theorem fanPrimitive_of_gt {t x : ℝ} (ht : 0 ≤ t) (h : t < x) :
    fanPrimitive t x = t ^ 2 / (2 * t) + (x - t) := by
  rw [fanPrimitive, min_eq_right h.le, max_eq_right ht, max_eq_right (by linarith)]

private theorem hasDerivAt_fanPrimitive_space {t x : ℝ} (ht : 0 ≤ t) (h0 : x ≠ 0) (h1 : x ≠ t) :
    HasDerivAt (fanPrimitive t) (burgersFan t x) x := by
  unfold burgersFan
  rcases lt_or_gt_of_ne h0 with hx | hx
  · rw [ite_eq_left hx.le]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact fanPrimitive_of_nonpos ht (le_of_lt hy)
  rw [ite_eq_right hx.not_ge]
  rcases lt_or_gt_of_ne h1 with h | h
  · rw [ite_eq_left h]
    have ht0 : t ≠ 0 := (hx.trans h).ne'
    have hd : HasDerivAt (fun y => y ^ 2 / (2 * t)) (x / t) x := by
      refine ((hasDerivAt_pow 2 x).div_const (2 * t)).congr_deriv ?_
      norm_num
      field_simp
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx, Iio_mem_nhds h] with y hy hy'
    exact fanPrimitive_of_lt hy hy'
  · rw [ite_eq_right h.not_gt]
    refine (((hasDerivAt_id x).sub_const t).const_add (t ^ 2 / (2 * t))).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact fanPrimitive_of_gt ht hy

private theorem hasDerivAt_fanPrimitive_time {t x : ℝ} (ht : 0 < t) (h : t ≠ x) :
    HasDerivAt (fun s => fanPrimitive s x) (-(burgersFan t x ^ 2 / 2)) t := by
  unfold burgersFan
  rcases le_or_gt x 0 with hx | hx
  · rw [ite_eq_left hx]
    refine ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_).congr_deriv (by simp)
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact fanPrimitive_of_nonpos (le_of_lt hs) hx
  rw [ite_eq_right hx.not_ge]
  rcases lt_or_gt_of_ne h with h | h
  · rw [ite_eq_right h.le.not_gt]
    have hd : HasDerivAt (fun s => x - s / 2) (-(1 ^ 2 / 2)) t := by
      refine (((hasDerivAt_id t).div_const 2).const_sub x).congr_deriv ?_
      norm_num
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht, Iio_mem_nhds h] with s hs hs'
    rw [fanPrimitive_of_gt (le_of_lt hs) hs']
    have : s ≠ 0 := ne_of_gt hs
    field_simp
    ring
  · rw [ite_eq_left h]
    have hd : HasDerivAt (fun s => x ^ 2 / (2 * s)) (-((x / t) ^ 2 / 2)) t := by
      refine ((hasDerivAt_const t (x ^ 2)).fun_div ((hasDerivAt_id t).const_mul 2)
        (by simpa using ht.ne')).congr_deriv ?_
      have := ht.ne'
      simp only [id]
      field_simp
      ring
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with s hs
    exact fanPrimitive_of_lt hx hs

private theorem continuousOn_fanPrimitive_time (x : ℝ) :
    ContinuousOn (fun t => fanPrimitive t x) (Ici 0) := by
  intro t (ht : 0 ≤ t)
  have h2 : Continuous fun s : ℝ => max 0 (x - s) := by fun_prop
  refine ContinuousWithinAt.add ?_ h2.continuousWithinAt
  have h1 : Continuous fun s : ℝ => max 0 (min x s) ^ 2 := by fun_prop
  rcases ht.eq_or_lt with rfl | ht
  · have h0 : max 0 (min x 0) ^ 2 / (2 * 0) = (0 : ℝ) := by simp
    rw [ContinuousWithinAt, h0]
    refine squeeze_zero_norm' ?_ ((continuous_id.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ici (0 : ℝ))))
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
    have hm0 : 0 ≤ max 0 (min x s) := le_max_left _ _
    have hms : max 0 (min x s) ≤ s := max_le hs (min_le_right _ _)
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (by linarith)), id]
    refine div_le_of_le_mul₀ (by linarith) hs ?_
    nlinarith
  · exact (h1.continuousAt.div (by fun_prop) (by positivity)).continuousWithinAt

/-- **The fan satisfies the balance** for Burgers' current `u²/2`. -/
theorem integralBalance_burgersFan : IntegralBalance (fun u => u ^ 2 / 2) burgersFan := by
  have hdens : ∀ t, 0 ≤ t → ∀ a b, IntervalIntegrable (burgersFan t) volume a b :=
    fun t ht0 => intervalIntegrable_of_bounded
      (measurable_burgersFan.comp measurable_prodMk_left) (norm_burgersFan_le ht0)
  have hflux : ∀ x t₁ t₂, 0 ≤ t₁ → 0 ≤ t₂ →
      IntervalIntegrable (fun t => burgersFan t x ^ 2 / 2) volume t₁ t₂ := by
    intro x t₁ t₂ ht₁ ht₂
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
      (((measurable_burgersFan.comp measurable_prodMk_right).pow_const 2).div_const
        2).aestronglyMeasurable ((ae_restrict_iff' measurableSet_uIoc).2
        (ae_of_all _ fun t htm => ?_))
    have h := norm_burgersFan_le ((le_min ht₁ ht₂).trans htm.1.le) x
    beta_reduce
    rw [norm_div, norm_pow, Real.norm_ofNat]
    have := pow_le_one₀ (n := 2) (norm_nonneg _) h
    linarith
  refine ⟨hdens, hflux, fun a b t₁ t₂ _ ht₁ ht => ?_⟩
  have ht₂ : 0 ≤ t₂ := ht₁.trans ht.le
  have hspace : ∀ t, 0 ≤ t → ∫ x in a..b, burgersFan t x
      = fanPrimitive t b - fanPrimitive t a := by
    intro t ht0
    refine MeasureTheory.integral_eq_of_hasDerivAt_off_countable (fanPrimitive t) _
      (s := {0, t}) ((countable_singleton _).insert _) (by unfold fanPrimitive; fun_prop)
      (fun x hx => ?_) ?_
    · simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or] at hx
      exact hasDerivAt_fanPrimitive_space ht0 hx.2.1 hx.2.2
    · exact hdens t ht0 a b
  have htime : ∀ x, ∫ t in t₁..t₂, -(burgersFan t x ^ 2 / 2)
      = fanPrimitive t₂ x - fanPrimitive t₁ x := by
    intro x
    refine MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le
      (fun t => fanPrimitive t x) _ ht.le
      (s := {x}) (countable_singleton x)
      ((continuousOn_fanPrimitive_time x).mono fun t h => ht₁.trans h.1) (fun t h => ?_)
      (hflux x t₁ t₂ ht₁ ht₂).neg
    exact hasDerivAt_fanPrimitive_time (ht₁.trans_lt h.1.1) h.2
  have ha := htime a
  have hb := htime b
  rw [intervalIntegral.integral_neg] at ha hb
  rw [hspace t₂ ht₂, hspace t₁ ht₁, intervalIntegral.integral_sub (hflux a t₁ t₂ ht₁ ht₂)
    (hflux b t₁ t₂ ht₁ ht₂)]
  linarith

/-! ### Two solutions, and the condition of Lax -/

/-- **Lax's entropy condition** for a shock with speed `s`: the characteristics, which move with the
speed `c(u)`, run into the shock from both sides. -/
def LaxCondition (c : ℝ → ℝ) (ul ur s : ℝ) : Prop :=
  c ur < s ∧ s < c ul

/-- **The integral form does not determine the solution**: the moving step and the fan both satisfy
it, have the same initial values away from `x = 0`, and differ at every later time. The step
violates the condition of Lax. -/
theorem two_solutions_of_burgers :
    IntegralBalance (fun u => u ^ 2 / 2) (shockStep 0 1 (1 / 2))
      ∧ IntegralBalance (fun u => u ^ 2 / 2) burgersFan
      ∧ (∀ x, x ≠ 0 → shockStep 0 1 (1 / 2) 0 x = burgersFan 0 x)
      ∧ (∀ t, 0 < t → ∃ x, shockStep 0 1 (1 / 2) t x ≠ burgersFan t x)
      ∧ ¬LaxCondition id 0 1 (1 / 2) := by
  refine ⟨(integralBalance_shockStep_iff _ _ _ _).2 (by norm_num), integralBalance_burgersFan,
    fun x hx => ?_, fun t ht => ⟨t / 4, ?_⟩, fun h => ?_⟩
  · unfold shockStep burgersFan
    rw [mul_zero]
    rcases lt_or_gt_of_ne hx with h | h
    · rw [ite_eq_left h, ite_eq_left h.le]
    · rw [ite_eq_right h.not_gt, ite_eq_right h.not_ge, ite_eq_right h.not_gt]
  · have h1 : t / 4 < 1 / 2 * t := by linarith
    have h2 : ¬t / 4 ≤ 0 := by linarith
    have h3 : t / 4 < t := by linarith
    rw [shockStep, burgersFan, ite_eq_left h1, ite_eq_right h2, ite_eq_left h3]
    exact (div_ne_zero (by positivity) ht.ne').symm
  · exact absurd h.2 (by norm_num)

/-- For Burgers' current the speed of Rankine and Hugoniot is `(u_l + u_r)/2`, and then the
condition of Lax holds exactly for a step downwards, `u_r < u_l`. -/
theorem laxCondition_burgers_iff (ul ur : ℝ) :
    LaxCondition id ul ur ((ul + ur) / 2) ↔ ur < ul := by
  simp only [LaxCondition, id]
  constructor
  · rintro ⟨h1, h2⟩
    exact h1.trans h2
  · intro h
    constructor <;> linarith

end PhysicsMath.FluidDynamics.Shocks
