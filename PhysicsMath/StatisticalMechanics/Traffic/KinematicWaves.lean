module

public import Mathlib.Topology.Order.OrderClosed
public import PhysicsMath.FluidDynamics.Shocks.RankineHugoniot

/-!
# Kinematic waves: a traffic light

On a long road the density `ρ` of cars obeys `∂ₜρ + ∂ₓ Q(ρ) = 0` with the flow `Q = ρ V(ρ)`,
where the speed `V` of the drivers decreases with the density. Waves travel with `Q'(ρ) < V(ρ)`:
information never overtakes the cars.

For `V = v (1 - ρ/ρm)` with `r = ρ/ρm`:
- the end of a queue at a red light moves backwards with the speed `v r₀`;
- at green the density is `(ρm/2)(1 - x/(vt))` for `|x| ≤ vt`, and the flow at the light is the
  largest possible one, `v ρm / 4`;

A light that was red for a finite time is treated in `RedLight.lean`.

All these densities satisfy the balance of cars in integral form over every interval and time.

## Physical assumptions
The conservation of cars (`FluidDynamics/Shocks/ConservationLaw.lean`) and the assumption that the
speed of the cars is a function of the local density, here Greenshields' linear one.

## Main definitions
- `flow v ρm`: `Q(ρ) = v ρ (1 - ρ/ρm)`
- `greenDensity`: the density after the light turns green
- `greenCount`: the number of cars in front of a point, a primitive of the density

## Main results
- `deriv_flow_lt_speed`: information never overtakes the cars
- `integralBalance_queueEnd`, `laxCondition_queueEnd`: the end of the queue
- `integralBalance_greenDensity`, `flow_greenDensity_zero`, `flow_le`: the green light
- `integralBalance_of_primitive`: a density with a primitive satisfies the balance

## Not covered
The solution for general initial data.

## References
- M. J. Lighthill, G. B. Whitham, *On kinematic waves II. A theory of traffic flow on long crowded
  roads*, Proc. R. Soc. Lond. A **229**, 317 (1955)
- P. I. Richards, *Shock Waves on the Highway*, Oper. Res. **4**, 42 (1956)
-/

@[expose] public section

open MeasureTheory Set Filter PhysicsMath.Mathematics PhysicsMath.FluidDynamics.Shocks
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.Traffic

variable {v ρm r₀ T : ℝ}

/-- **Waves are slower than cars**: for the flow `Q = ρ V(ρ)` with `V'(ρ) < 0` and `ρ > 0`,
`Q'(ρ) < V(ρ)`. -/
theorem deriv_flow_lt_speed {V : ℝ → ℝ} {V' ρ : ℝ} (hV : HasDerivAt V V' ρ) (hV' : V' < 0)
    (hρ : 0 < ρ) : deriv (fun r => r * V r) ρ < V ρ := by
  rw [((hasDerivAt_id' ρ).fun_mul hV).deriv, one_mul]
  exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hρ hV')

/-- **Greenshields' flow** `Q(ρ) = v ρ (1 - ρ/ρm)`: the speed falls linearly from `v` on the empty
road to `0` at the jam density `ρm`. -/
noncomputable def flow (v ρm ρ : ℝ) : ℝ := v * ρ * (1 - ρ / ρm)

/-- The largest possible flow is `v ρm / 4`. -/
theorem flow_le (hv : 0 ≤ v) (hρm : 0 < ρm) (ρ : ℝ) : flow v ρm ρ ≤ v * ρm / 4 := by
  have e : v * ρm / 4 - flow v ρm ρ = v / ρm * (ρ - ρm / 2) ^ 2 := by
    unfold flow
    field_simp
    ring
  have := mul_nonneg (div_nonneg hv hρm.le) (sq_nonneg (ρ - ρm / 2))
  linarith

/-! ### The end of a queue -/

/-- **The end of the queue moves backwards with the speed `v r₀`**: cars with the density
`r₀ ρm` behind it, the jam density `ρm` in front. -/
theorem integralBalance_queueEnd (hρm : ρm ≠ 0) :
    IntegralBalance (flow v ρm) (shockStep (r₀ * ρm) ρm (-(v * r₀))) := by
  rw [integralBalance_shockStep_iff]
  simp only [flow, div_self hρm, mul_div_cancel_right₀ _ hρm]
  ring

/-- The end of the queue is a true shock: the waves run into it from both sides. -/
theorem laxCondition_queueEnd (hv : 0 < v) (hρm : ρm ≠ 0) (h : r₀ < 1) :
    LaxCondition (deriv (flow v ρm)) (r₀ * ρm) ρm (-(v * r₀)) := by
  have hd : ∀ ρ, deriv (flow v ρm) ρ = v * (1 - 2 * (ρ / ρm)) := fun ρ => by
    have h := (((hasDerivAt_id' ρ).const_mul v).fun_mul
      (((hasDerivAt_id' ρ).div_const ρm).const_sub 1))
    unfold flow
    rw [h.deriv]
    ring
  rw [LaxCondition, hd, hd, div_self hρm, mul_div_cancel_right₀ _ hρm]
  constructor <;> nlinarith [mul_pos hv (sub_pos.2 h)]

/-! ### Densities with a primitive -/

/-- A density satisfies the balance if it is the derivative in `x` of a function `P` whose
derivative in `t` is minus the flow, both up to countably many points. -/
theorem integralBalance_of_primitive {j : ℝ → ℝ} {u P : ℝ → ℝ → ℝ} {C D : ℝ}
    (hj : Measurable j) (hu : Measurable ↿u) (hC : ∀ t x, ‖u t x‖ ≤ C)
    (hD : ∀ t x, ‖j (u t x)‖ ≤ D) (hPx : ∀ t, 0 ≤ t → Continuous (P t))
    (hPt : ∀ x, ContinuousOn (fun t => P t x) (Ici 0))
    (hdx : ∀ t, 0 ≤ t → ∃ s : Set ℝ, s.Countable ∧ ∀ x ∉ s, HasDerivAt (P t) (u t x) x)
    (hdt : ∀ x, ∃ s : Set ℝ, s.Countable ∧ ∀ t, 0 < t → t ∉ s →
      HasDerivAt (fun t => P t x) (-j (u t x)) t) :
    IntegralBalance j u := by
  have hux : ∀ t a b, IntervalIntegrable (u t) volume a b := fun t =>
    intervalIntegrable_of_bounded (hu.comp measurable_prodMk_left) (hC t)
  have hjt : ∀ x a b, IntervalIntegrable (fun t => j (u t x)) volume a b := fun x =>
    intervalIntegrable_of_bounded (hj.comp (hu.comp measurable_prodMk_right)) fun t => hD t x
  refine ⟨fun t _ => hux t, fun x t₁ t₂ _ _ => hjt x t₁ t₂, fun a b t₁ t₂ hab ht₁ ht => ?_⟩
  have space : ∀ t, 0 ≤ t → ∫ x in a..b, u t x = P t b - P t a := by
    intro t ht
    obtain ⟨s, hs, h⟩ := hdx t ht
    exact MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le (P t) (u t) hab.le hs
      (hPx t ht).continuousOn (fun x hx => h x hx.2) (hux t a b)
  have time : ∀ x, ∫ t in t₁..t₂, -j (u t x) = P t₂ x - P t₁ x := by
    intro x
    obtain ⟨s, hs, h⟩ := hdt x
    exact MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le (fun t => P t x)
      (fun t => -j (u t x)) ht.le hs
      ((hPt x).mono fun t htm => mem_Ici.2 (ht₁.trans htm.1))
      (fun t htm => h t (ht₁.trans_lt htm.1.1) htm.2) (hjt x t₁ t₂).neg
  have hb := time b
  have ha := time a
  rw [intervalIntegral.integral_neg] at ha hb
  rw [space t₂ (ht₁.trans ht.le), space t₁ ht₁, intervalIntegral.integral_sub (hjt a _ _)
    (hjt b _ _)]
  linarith

/-! ### The green light -/

/-- The density after the light has turned green: a jam of density `ρm` behind, the fan
`(ρm/2)(1 - x/(vt))` for `|x| < vt`, and the empty road ahead. -/
noncomputable def greenDensity (v ρm t x : ℝ) : ℝ :=
  if x ≤ -(v * t) then ρm else if x < v * t then ρm / 2 * (1 - x / (v * t)) else 0

/-- **At the light the flow is the largest possible one**, `v ρm / 4`. -/
theorem flow_greenDensity_zero (hv : 0 < v) (hρm : ρm ≠ 0) {t : ℝ} (ht : 0 < t) :
    flow v ρm (greenDensity v ρm t 0) = v * ρm / 4 := by
  have h := mul_pos hv ht
  have e : greenDensity v ρm t 0 = ρm / 2 := by
    rw [greenDensity, ite_eq_right (by linarith), ite_eq_left h, zero_div, sub_zero, mul_one]
  rw [e, flow]
  field_simp
  ring

/-- The number of cars in front of the point `x`, counted negatively, in units of `ρm`. -/
noncomputable def greenCount (v t x : ℝ) : ℝ :=
  if x ≤ -(v * t) then x else -(min (max 0 (v * t - x)) (2 * (v * t)) ^ 2 / (4 * (v * t)))

/-- The count of cars inside the fan. -/
theorem greenCount_fan {t x : ℝ} (h1 : -(v * t) < x) (h2 : x < v * t) :
    greenCount v t x = -((v * t - x) ^ 2 / (4 * (v * t))) := by
  rw [greenCount, ite_eq_right h1.not_ge, max_eq_right (by linarith), min_eq_left (by linarith)]

/-- There are no cars ahead of the fan. -/
theorem greenCount_ahead {t x : ℝ} (hvt : 0 ≤ v * t) (h : v * t < x) :
    greenCount v t x = 0 := by
  rw [greenCount, ite_eq_right (by linarith), max_eq_left (by linarith),
    min_eq_left (by linarith), zero_pow two_ne_zero, zero_div, neg_zero]

/-- The clipped square divided by the time is continuous up to `t = 0`, where it vanishes. -/
private theorem continuousOn_clip (hv : 0 < v) {s : Set (ℝ × ℝ)} (hs : ∀ p ∈ s, 0 ≤ p.1) :
    ContinuousOn (fun p : ℝ × ℝ => min (max 0 (v * p.1 - p.2)) (2 * (v * p.1)) ^ 2
      / (4 * (v * p.1))) s := by
  intro p hp
  set m : ℝ × ℝ → ℝ := fun p => min (max 0 (v * p.1 - p.2)) (2 * (v * p.1)) with hm
  have hmc : Continuous m := by fun_prop
  rcases (hs p hp).eq_or_lt with h0 | h0
  · have hbound : ∀ q ∈ s, ‖m q ^ 2 / (4 * (v * q.1))‖ ≤ v * q.1 := fun q hq => by
      have hvq : 0 ≤ v * q.1 := mul_nonneg hv.le (hs q hq)
      have h1 : 0 ≤ m q := le_min (le_max_left _ _) (by linarith)
      have h2 : m q ≤ 2 * (v * q.1) := min_le_right _ _
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (by linarith))]
      refine div_le_of_le_mul₀ (by linarith) hvq ?_
      nlinarith [pow_le_pow_left₀ h1 h2 2]
    have hz : m p ^ 2 / (4 * (v * p.1)) = 0 := by rw [← h0, mul_zero, mul_zero, div_zero]
    change Tendsto (fun q => m q ^ 2 / (4 * (v * q.1))) (𝓝[s] p) (𝓝 (m p ^ 2 / (4 * (v * p.1))))
    rw [hz]
    refine squeeze_zero_norm' (a := fun q : ℝ × ℝ => v * q.1)
      (eventually_mem_nhdsWithin.mono hbound) ?_
    have : Continuous fun q : ℝ × ℝ => v * q.1 := by fun_prop
    have h := this.tendsto p
    rw [← h0, mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · exact ((hmc.continuousAt.pow 2).div (by fun_prop)
      (mul_pos four_pos (mul_pos hv h0)).ne').continuousWithinAt

/-- The count of cars is continuous for `t ≥ 0`. -/
theorem continuousOn_greenCount (hv : 0 < v) :
    ContinuousOn (fun p : ℝ × ℝ => greenCount v p.1 p.2) {p | 0 ≤ p.1} := by
  unfold greenCount
  refine ContinuousOn.if (fun p hp => ?_) continuous_snd.continuousOn
    ((continuousOn_clip hv (s := {p | 0 ≤ p.1}) fun _ h => h).neg.mono inter_subset_left)
  have hle : p.2 = -(v * p.1) := frontier_le_subset_eq continuous_snd
    (by fun_prop) hp.2
  have hvt : 0 ≤ v * p.1 := mul_nonneg hv.le hp.1
  rw [hle, sub_neg_eq_add, ← two_mul, max_eq_right (by linarith), min_self]
  rcases hvt.eq_or_lt with h | h
  · simp [← h]
  · have := h.ne'
    field_simp
    ring

/-- The density is the derivative of the count in `x`. -/
theorem hasDerivAt_greenCount_space (hv : 0 < v) (hρm : ρm ≠ 0) {t x : ℝ} (ht : 0 ≤ t)
    (h1 : x ≠ -(v * t)) (h2 : x ≠ v * t) :
    HasDerivAt (greenCount v t) (greenDensity v ρm t x / ρm) x := by
  have hvt : 0 ≤ v * t := mul_nonneg hv.le ht
  rcases lt_or_gt_of_ne h1 with h | h
  · rw [greenDensity, ite_eq_left h.le, div_self hρm]
    refine (hasDerivAt_id' x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    exact ite_eq_left (le_of_lt hy)
  rcases lt_or_gt_of_ne h2 with h' | h'
  · have hvt0 : 0 < v * t := by linarith
    rw [greenDensity, ite_eq_right h.not_ge, ite_eq_left h']
    have hd : HasDerivAt (fun y => -((v * t - y) ^ 2 / (4 * (v * t))))
        (ρm / 2 * (1 - x / (v * t)) / ρm) x := by
      refine ((((hasDerivAt_id' x).const_sub (v * t)).fun_pow 2).div_const _).neg.congr_deriv ?_
      have := hv.ne'
      have : t ≠ 0 := right_ne_zero_of_mul hvt0.ne'
      push_cast
      field_simp
      ring
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h h'] with y hy
    exact greenCount_fan hy.1 hy.2
  · rw [greenDensity, ite_eq_right h.not_ge, ite_eq_right h'.not_gt, zero_div]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h'] with y hy
    exact greenCount_ahead hvt hy

/-- Minus the flow is the derivative of the count in `t`. -/
theorem hasDerivAt_greenCount_time (hv : 0 < v) (hρm : ρm ≠ 0) {t x : ℝ} (ht : 0 < t)
    (h1 : x ≠ -(v * t)) (h2 : x ≠ v * t) :
    HasDerivAt (fun t => greenCount v t x) (-flow v ρm (greenDensity v ρm t x) / ρm) t := by
  have hvt : 0 < v * t := mul_pos hv ht
  have hc : ContinuousAt (fun s => v * s) t := by fun_prop
  have hcn : ContinuousAt (fun s => -(v * s)) t := hc.neg
  rcases lt_or_gt_of_ne h1 with h | h
  · rw [greenDensity, ite_eq_left h.le, flow, div_self hρm, sub_self, mul_zero, neg_zero,
      zero_div]
    refine (hasDerivAt_const t x).congr_of_eventuallyEq ?_
    filter_upwards [hcn.eventually_const_lt h] with s hs
    exact ite_eq_left (le_of_lt hs)
  rcases lt_or_gt_of_ne h2 with h' | h'
  · rw [greenDensity, ite_eq_right h.not_ge, ite_eq_left h']
    have hd : HasDerivAt (fun s => -((v * s - x) ^ 2 / (4 * (v * s))))
        (-flow v ρm (ρm / 2 * (1 - x / (v * t))) / ρm) t := by
      have hl : HasDerivAt (fun s => v * s) v t := by
        simpa using (hasDerivAt_id' t).const_mul v
      refine ((((hl.sub_const x).fun_pow 2).fun_div (hl.const_mul 4)
        (mul_pos four_pos hvt).ne').neg).congr_deriv ?_
      have := hv.ne'
      have := ht.ne'
      have e : flow v ρm (ρm / 2 * (1 - x / (v * t))) / ρm = v / 4 * (1 - (x / (v * t)) ^ 2) := by
        unfold flow
        field_simp
        ring
      rw [neg_div, e]
      push_cast
      field_simp
      ring
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hcn.eventually_lt_const h, hc.eventually_const_lt h'] with s hs hs'
    exact greenCount_fan hs hs'
  · rw [greenDensity, ite_eq_right h.not_ge, ite_eq_right h'.not_gt, flow, mul_zero, zero_mul,
      neg_zero, zero_div]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually_lt_const h', lt_mem_nhds ht] with s hs hs'
    exact greenCount_ahead (mul_pos hv hs').le hs

/-- The density of the green light is measurable. -/
theorem measurable_greenDensity : Measurable ↿(greenDensity v ρm) := by
  have hm : Measurable fun p : ℝ × ℝ => v * p.1 := measurable_fst.const_mul v
  exact Measurable.ite (measurableSet_le measurable_snd hm.neg) measurable_const
    (Measurable.ite (measurableSet_lt measurable_snd hm)
      (measurable_const.mul (measurable_const.sub (measurable_snd.div hm))) measurable_const)

/-- The density lies between `0` and the jam density. -/
theorem greenDensity_mem (hρm : 0 ≤ ρm) (t x : ℝ) :
    greenDensity v ρm t x ∈ Icc 0 ρm := by
  unfold greenDensity
  split_ifs with h1 h2
  · exact ⟨hρm, le_rfl⟩
  · have hvt : 0 < v * t := by
      rw [not_le] at h1
      linarith
    have a : x / (v * t) ≤ 1 := (div_le_one hvt).2 h2.le
    have b : -1 ≤ x / (v * t) := by
      rw [le_div_iff₀ hvt]
      linarith
    constructor
    · exact mul_nonneg (by linarith) (by linarith)
    · nlinarith [mul_le_mul_of_nonneg_left (show 1 - x / (v * t) ≤ 2 by linarith)
        (show 0 ≤ ρm / 2 by linarith)]
  · exact ⟨le_rfl, hρm⟩

/-- The flow of an admissible density is bounded. -/
theorem norm_flow_le (hv : 0 ≤ v) (hρm : 0 < ρm) {ρ : ℝ} (h : ρ ∈ Icc 0 ρm) :
    ‖flow v ρm ρ‖ ≤ v * ρm / 4 := by
  have h0 : 0 ≤ flow v ρm ρ := mul_nonneg (mul_nonneg hv h.1)
    (sub_nonneg.2 ((div_le_one hρm).2 h.2))
  rw [Real.norm_of_nonneg h0]
  exact flow_le hv hρm ρ

/-- The flow is a measurable function of the density. -/
theorem measurable_flow (v ρm : ℝ) : Measurable (flow v ρm) := by
  unfold flow
  fun_prop

/-- A point is passed by an edge of the fan at most twice. -/
theorem countable_eq_mul (hv : v ≠ 0) (x : ℝ) :
    {t : ℝ | x = -(v * t) ∨ x = v * t}.Countable := by
  refine (Set.Finite.subset (Set.toFinite {-x / v, x / v}) fun t ht => ?_).countable
  rcases ht with h | h
  · refine Or.inl ?_
    rw [h, neg_neg, mul_div_cancel_left₀ _ hv]
  · refine Or.inr ?_
    rw [mem_singleton_iff, h, mul_div_cancel_left₀ _ hv]

/-- **The green light**: the fan satisfies the balance of cars. -/
theorem integralBalance_greenDensity (hv : 0 < v) (hρm : 0 < ρm) :
    IntegralBalance (flow v ρm) (greenDensity v ρm) := by
  refine integralBalance_of_primitive (P := fun t x => ρm * greenCount v t x) (C := ρm)
    (D := v * ρm / 4) (measurable_flow v ρm) measurable_greenDensity (fun t x => ?_)
    (fun t x => norm_flow_le hv.le hρm (greenDensity_mem hρm.le t x)) (fun t ht => ?_)
    (fun x => ?_) (fun t ht => ?_) fun x => ?_
  · have h := greenDensity_mem (v := v) hρm.le t x
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  · exact continuous_const.mul ((continuousOn_greenCount hv).comp_continuous
      (Continuous.prodMk_right t) fun _ => ht)
  · exact continuousOn_const.mul ((continuousOn_greenCount hv).comp
      (Continuous.prodMk_left x).continuousOn fun _ h => h)
  · refine ⟨{-(v * t), v * t}, (Set.toFinite _).countable, fun x hx => ?_⟩
    rw [mem_insert_iff, mem_singleton_iff, not_or] at hx
    exact ((hasDerivAt_greenCount_space hv hρm.ne' ht hx.1 hx.2).const_mul ρm).congr_deriv
      (mul_div_cancel₀ _ hρm.ne')
  · refine ⟨_, countable_eq_mul hv.ne' x, fun t ht h => ?_⟩
    rw [mem_ofPred_eq, not_or] at h
    exact ((hasDerivAt_greenCount_time hv hρm.ne' ht h.1 h.2).const_mul ρm).congr_deriv
      (mul_div_cancel₀ _ hρm.ne')

end PhysicsMath.StatisticalMechanics.Traffic
