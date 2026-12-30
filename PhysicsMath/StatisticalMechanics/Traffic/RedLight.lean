module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Roots
public import PhysicsMath.StatisticalMechanics.Traffic.KinematicWaves

/-!
# Kinematic waves: the queue after a red light of finite duration

With Greenshields' flow (`KinematicWaves.lean`) let the light be red for the time `T`, with cars of
the density `r₀ ρm` arriving. From the time `T r₀/(1-r₀)` after green on, the end of the
disturbance is at `x(t) = v (1-2r₀) t - 2 v √(r₀(1-r₀) T t)`. It passes the light at
`t = 4 r₀(1-r₀) T/(1-2r₀)²` for `r₀ < 1/2`, and never for `r₀ ≥ 1/2`.

## Physical assumptions
Those of `KinematicWaves.lean`.

## Main definitions
- `shockPosition`, `disturbance`: the queue of finite length and its end

## Main results
- `integralBalance_disturbance`: **the density satisfies the balance of cars**
- `disturbance_zero`, `shockPosition_of_le`
- `shockPosition_eq_zero_iff`, `shockPosition_neg_of_half_le`: when the end passes the light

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

/-- The end of the disturbance, `t` after the light turned green, after having been red for the
time `T`. Until the time `T r₀/(1-r₀)` it is the end of the queue, which moves uniformly. -/
noncomputable def shockPosition (v r₀ T t : ℝ) : ℝ :=
  if t ≤ T * r₀ / (1 - r₀) then -(v * r₀ * (T + t))
  else v * (1 - 2 * r₀) * t - 2 * v * √(r₀ * (1 - r₀) * T * t)

/-- The density after a red light of the duration `T`: cars with the density `r₀ ρm` behind the end
of the disturbance, the density of the green light ahead of it. -/
noncomputable def disturbance (v ρm r₀ T t x : ℝ) : ℝ :=
  if x ≤ shockPosition v r₀ T t then r₀ * ρm else greenDensity v ρm t x

/-- The count of cars behind the disturbance. -/
private noncomputable def upstreamCount (v r₀ T t x : ℝ) : ℝ :=
  r₀ * x - v * r₀ * (1 - r₀) * (t + T)

private theorem sqrt_at_meeting (h0 : 0 < r₀) (h1 : r₀ < 1) (hT : 0 < T) :
    √(r₀ * (1 - r₀) * T * (T * r₀ / (1 - r₀))) = r₀ * T := by
  have : 1 - r₀ ≠ 0 := (sub_pos.2 h1).ne'
  rw [show r₀ * (1 - r₀) * T * (T * r₀ / (1 - r₀)) = (r₀ * T) ^ 2 by field_simp]
  exact Real.sqrt_sq (mul_pos h0 hT).le

private theorem continuous_shockPosition (h0 : 0 < r₀) (h1 : r₀ < 1) (hT : 0 < T) :
    Continuous (shockPosition v r₀ T) := by
  have : 1 - r₀ ≠ 0 := (sub_pos.2 h1).ne'
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
    fun t ht => ?_
  rw [ht, sqrt_at_meeting h0 h1 hT]
  field_simp
  ring

/-- **At the end of the disturbance the two counts of cars agree**: the cars are conserved across
it. -/
private theorem greenCount_shockPosition (hv : 0 < v) (h0 : 0 < r₀) (h1 : r₀ < 1) (hT : 0 < T)
    {t : ℝ} (ht : 0 ≤ t) :
    upstreamCount v r₀ T t (shockPosition v r₀ T t)
      = greenCount v t (shockPosition v r₀ T t) := by
  have h1' : 0 < 1 - r₀ := sub_pos.2 h1
  unfold shockPosition upstreamCount
  split_ifs with h
  · have hle : -(v * r₀ * (T + t)) ≤ -(v * t) := by
      rw [le_div_iff₀ h1'] at h
      nlinarith [mul_le_mul_of_nonneg_left h hv.le]
    rw [greenCount, ite_eq_left hle]
    ring
  · rw [not_le] at h
    have htpos : 0 < t := lt_of_le_of_lt (div_nonneg (mul_nonneg hT.le h0.le) h1'.le) h
    set q := √(r₀ * (1 - r₀) * T * t) with hq
    have hq2 : q ^ 2 = r₀ * (1 - r₀) * T * t := Real.sq_sqrt (by positivity)
    have hq0 : 0 ≤ q := Real.sqrt_nonneg _
    have hr : r₀ * T < q := by
      rw [hq, ← sqrt_at_meeting h0 h1 hT]
      exact Real.sqrt_lt_sqrt (by positivity)
        (mul_lt_mul_of_pos_left h (mul_pos (mul_pos h0 h1') hT))
    have hrt : q < (1 - r₀) * t := by
      refine (pow_lt_pow_iff_left₀ hq0 (mul_nonneg h1'.le ht) two_ne_zero).1 ?_
      rw [div_lt_iff₀ h1'] at h
      rw [hq2]
      nlinarith [mul_lt_mul_of_pos_left h (mul_pos h1' htpos)]
    have low : -(v * t) < v * (1 - 2 * r₀) * t - 2 * v * q := by
      nlinarith [mul_lt_mul_of_pos_left hrt hv]
    have high : v * (1 - 2 * r₀) * t - 2 * v * q < v * t := by
      nlinarith [mul_nonneg hv.le hq0, mul_pos (mul_pos hv h0) htpos]
    rw [greenCount_fan low high, ← sub_eq_zero]
    have := hv.ne'
    have := htpos.ne'
    have key : r₀ * (v * (1 - 2 * r₀) * t - 2 * v * q) - v * r₀ * (1 - r₀) * (t + T)
        - -((v * t - (v * (1 - 2 * r₀) * t - 2 * v * q)) ^ 2 / (4 * (v * t)))
          = v / t * (q ^ 2 - r₀ * (1 - r₀) * T * t) := by
      field_simp
      ring
    rw [key, hq2, sub_self, mul_zero]

private noncomputable def disturbanceCount (v r₀ T t x : ℝ) : ℝ :=
  if x ≤ shockPosition v r₀ T t then upstreamCount v r₀ T t x else greenCount v t x

private theorem continuousOn_disturbanceCount (hv : 0 < v) (h0 : 0 < r₀) (h1 : r₀ < 1)
    (hT : 0 < T) :
    ContinuousOn (fun p : ℝ × ℝ => disturbanceCount v r₀ T p.1 p.2) {p | 0 ≤ p.1} := by
  have hs : Continuous fun p : ℝ × ℝ => shockPosition v r₀ T p.1 :=
    (continuous_shockPosition h0 h1 hT).comp continuous_fst
  unfold disturbanceCount
  refine ContinuousOn.if (fun p hp => ?_)
    (by unfold upstreamCount; fun_prop) ((continuousOn_greenCount hv).mono fun p hp => hp.1)
  have he : p.2 = shockPosition v r₀ T p.1 := frontier_le_subset_eq continuous_snd hs hp.2
  rw [he]
  exact greenCount_shockPosition hv h0 h1 hT hp.1

private theorem countable_shockPosition (hv : 0 < v) (h0 : 0 < r₀) (h1 : r₀ < 1) (hT : 0 < T)
    (x : ℝ) : {t : ℝ | 0 < t ∧ x = shockPosition v r₀ T t}.Countable := by
  set a := v * (1 - 2 * r₀) with ha
  set c := r₀ * (1 - r₀) * T with hc
  have hc0 : 0 < c := mul_pos (mul_pos h0 (sub_pos.2 h1)) hT
  -- on the first part the position is linear in `t`, on the second quadratic in `√t`
  set p : Polynomial ℝ := Polynomial.C a * Polynomial.X ^ 2
    - Polynomial.C (2 * v * √c) * Polynomial.X - Polynomial.C x with hp
  have hp0 : p ≠ 0 := fun h => by
    have := congrArg (fun q : Polynomial ℝ => q.coeff 1) h
    simp [hp, Polynomial.coeff_X_pow, Polynomial.coeff_C] at this
    rcases this with h | h
    exacts [hv.ne' h, (Real.sqrt_pos.2 hc0).ne' h]
  have hfin : {q : ℝ | p.IsRoot q}.Finite := Polynomial.finite_setOfPred_isRoot hp0
  refine Set.Countable.mono (s₂ := {-x / (v * r₀) - T} ∪ (fun q => q ^ 2) '' {q | p.IsRoot q})
    (fun t ht => ?_) ((countable_singleton _).union (hfin.image _).countable)
  obtain ⟨ht, hx⟩ := ht
  unfold shockPosition at hx
  split_ifs at hx
  · refine Or.inl ?_
    have : v * r₀ ≠ 0 := (mul_pos hv h0).ne'
    rw [mem_singleton_iff, hx, neg_neg, mul_div_cancel_left₀ _ this, add_sub_cancel_left]
  · refine Or.inr ⟨√t, ?_, Real.sq_sqrt ht.le⟩
    rw [Real.sqrt_mul hc0.le] at hx
    simp only [mem_ofPred_eq, Polynomial.IsRoot, hp, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Real.sq_sqrt ht.le]
    linear_combination -hx

private theorem norm_disturbance_mem (hρm : 0 ≤ ρm) (h0 : 0 ≤ r₀) (h1 : r₀ ≤ 1) (t x : ℝ) :
    disturbance v ρm r₀ T t x ∈ Icc 0 ρm := by
  unfold disturbance
  split_ifs
  exacts [⟨mul_nonneg h0 hρm, mul_le_of_le_one_left hρm h1⟩, greenDensity_mem hρm t x]

/-- At the moment of green there is the queue of length `v r₀ T` before the light and the empty
road behind it. -/
theorem disturbance_zero (h0 : 0 < r₀) (h1 : r₀ < 1) (hT : 0 < T) (x : ℝ) :
    disturbance v ρm r₀ T 0 x
      = if x ≤ -(v * r₀ * T) then r₀ * ρm else if x ≤ 0 then ρm else 0 := by
  have h : (0 : ℝ) ≤ T * r₀ / (1 - r₀) :=
    div_nonneg (mul_nonneg hT.le h0.le) (sub_pos.2 h1).le
  have hs : shockPosition v r₀ T 0 = -(v * r₀ * T) := by
    rw [shockPosition, ite_eq_left h, add_zero]
  rw [disturbance, hs, greenDensity]
  simp only [mul_zero, neg_zero]
  congr 1
  split_ifs with h2 h3
  exacts [rfl, absurd h3 (not_lt.2 (not_le.1 h2).le), rfl]

/-- From the time `T r₀/(1-r₀)` on the end of the disturbance is at
`v (1-2r₀) t - 2 v √(r₀(1-r₀) T t)`. -/
theorem shockPosition_of_le (h0 : 0 < r₀) (h1 : r₀ < 1) (hT : 0 < T) {t : ℝ}
    (ht : T * r₀ / (1 - r₀) ≤ t) :
    shockPosition v r₀ T t = v * (1 - 2 * r₀) * t - 2 * v * √(r₀ * (1 - r₀) * T * t) := by
  rcases ht.eq_or_lt with h | h
  · have : 1 - r₀ ≠ 0 := (sub_pos.2 h1).ne'
    rw [shockPosition, ite_eq_left h.ge, ← h, sqrt_at_meeting h0 h1 hT]
    field_simp
    ring
  · rw [shockPosition, ite_eq_right h.not_ge]

/-- **The queue after a red light of finite duration** satisfies the balance of cars. -/
theorem integralBalance_disturbance (hv : 0 < v) (hρm : 0 < ρm) (h0 : 0 < r₀) (h1 : r₀ < 1)
    (hT : 0 < T) : IntegralBalance (flow v ρm) (disturbance v ρm r₀ T) := by
  have hs := continuous_shockPosition (v := v) h0 h1 hT
  have hm : Measurable ↿(disturbance v ρm r₀ T) :=
    Measurable.ite (measurableSet_le measurable_snd (hs.measurable.comp measurable_fst))
      measurable_const measurable_greenDensity
  have mem := norm_disturbance_mem (v := v) (T := T) hρm.le h0.le h1.le
  refine integralBalance_of_primitive (P := fun t x => ρm * disturbanceCount v r₀ T t x) (C := ρm)
    (D := v * ρm / 4) (measurable_flow v ρm) hm (fun t x => ?_)
    (fun t x => norm_flow_le hv.le hρm (mem t x)) (fun t ht => ?_) (fun x => ?_)
    (fun t ht => ?_) fun x => ?_
  · rw [Real.norm_of_nonneg (mem t x).1]
    exact (mem t x).2
  · exact continuous_const.mul ((continuousOn_disturbanceCount hv h0 h1 hT).comp_continuous
      (Continuous.prodMk_right t) fun _ => ht)
  · exact continuousOn_const.mul ((continuousOn_disturbanceCount hv h0 h1 hT).comp
      (Continuous.prodMk_left x).continuousOn fun _ h => h)
  · refine ⟨{shockPosition v r₀ T t, -(v * t), v * t}, (Set.toFinite _).countable,
      fun x hx => ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx
    unfold disturbance
    split_ifs with h
    · have hlt := lt_of_le_of_ne h hx.1
      have hd : HasDerivAt (fun y => ρm * upstreamCount v r₀ T t y) (r₀ * ρm) x := by
        refine (((hasDerivAt_id' x).const_mul r₀).sub_const _ |>.const_mul ρm).congr_deriv ?_
        ring
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with y hy
      rw [disturbanceCount, ite_eq_left (le_of_lt hy)]
    · refine (((hasDerivAt_greenCount_space hv hρm.ne' ht hx.2.1 hx.2.2).const_mul
        ρm).congr_deriv (mul_div_cancel₀ _ hρm.ne')).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (not_le.1 h)] with y hy
      rw [disturbanceCount, ite_eq_right (not_le.2 hy)]
  · refine ⟨_, (countable_eq_mul hv.ne' x).union (countable_shockPosition hv h0 h1 hT x),
      fun t ht h => ?_⟩
    simp only [mem_union, mem_ofPred_eq, not_or, not_and] at h
    have hne : x ≠ shockPosition v r₀ T t := h.2 ht
    unfold disturbance
    split_ifs with hx
    · have hlt := lt_of_le_of_ne hx hne
      have hd : HasDerivAt (fun s => ρm * upstreamCount v r₀ T s x)
          (-flow v ρm (r₀ * ρm)) t := by
        refine ((((hasDerivAt_id' t).add_const T).const_mul (v * r₀ * (1 - r₀))).const_sub
          (r₀ * x) |>.const_mul ρm).congr_deriv ?_
        rw [flow, mul_div_cancel_right₀ _ hρm.ne']
        ring
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [hs.continuousAt.eventually_const_lt hlt] with s hs'
      rw [disturbanceCount, ite_eq_left hs'.le]
    · refine (((hasDerivAt_greenCount_time hv hρm.ne' ht h.1.1 h.1.2).const_mul
        ρm).congr_deriv (mul_div_cancel₀ _ hρm.ne')).congr_of_eventuallyEq ?_
      filter_upwards [hs.continuousAt.eventually_lt_const (not_le.1 hx)] with s hs'
      rw [disturbanceCount, ite_eq_right (not_le.2 hs')]

/-- **The disturbance passes the light** at the time `4 r₀(1-r₀) T/(1-2r₀)²`, if `r₀ < 1/2`. -/
theorem shockPosition_eq_zero_iff (hv : 0 < v) (h0 : 0 < r₀) (h : r₀ < 1 / 2) (hT : 0 < T)
    {t : ℝ} (ht : 0 < t) :
    shockPosition v r₀ T t = 0 ↔ t = 4 * r₀ * (1 - r₀) * T / (1 - 2 * r₀) ^ 2 := by
  have h1' : 0 < 1 - r₀ := by linarith
  have h2 : 0 < 1 - 2 * r₀ := by linarith
  unfold shockPosition
  split_ifs with hc
  · have hneg : -(v * r₀ * (T + t)) < 0 :=
      neg_neg_of_pos (mul_pos (mul_pos hv h0) (add_pos hT ht))
    refine iff_of_false hneg.ne fun e => ?_
    rw [le_div_iff₀ h1', e, div_mul_eq_mul_div, div_le_iff₀ (pow_pos h2 2)] at hc
    -- the passage happens after the fan has reached the queue
    nlinarith [mul_pos (mul_pos h0 h1') (mul_pos hT (show 0 < 3 - 4 * r₀ by linarith)),
      mul_pos (mul_pos h0 hT) (pow_pos h2 2)]
  · set c := r₀ * (1 - r₀) * T with hcdef
    have hc0 : 0 < c := mul_pos (mul_pos h0 h1') hT
    have e : v * (1 - 2 * r₀) * t - 2 * v * √(c * t)
        = v * √t * ((1 - 2 * r₀) * √t - 2 * √c) := by
      rw [Real.sqrt_mul hc0.le]
      linear_combination -(v * (1 - 2 * r₀)) * Real.sq_sqrt ht.le
    have hne : v * √t ≠ 0 := (mul_pos hv (Real.sqrt_pos.2 ht)).ne'
    rw [e, mul_eq_zero, or_iff_right hne, sub_eq_zero, eq_div_iff (pow_pos h2 2).ne',
      show 4 * r₀ * (1 - r₀) * T = 4 * c by rw [hcdef]; ring,
      ← pow_left_inj₀ (mul_nonneg h2.le (Real.sqrt_nonneg _))
        (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) two_ne_zero,
      mul_pow, mul_pow, Real.sq_sqrt ht.le, Real.sq_sqrt hc0.le]
    constructor <;> intro h <;> linear_combination h

/-- **For `r₀ ≥ 1/2` the disturbance never passes the light.** -/
theorem shockPosition_neg_of_half_le (hv : 0 < v) (h : 1 / 2 ≤ r₀) (h1 : r₀ < 1) (hT : 0 < T)
    {t : ℝ} (ht : 0 ≤ t) : shockPosition v r₀ T t < 0 := by
  have h0 : 0 < r₀ := lt_of_lt_of_le (by norm_num) h
  unfold shockPosition
  split_ifs with hc
  · exact neg_neg_of_pos (mul_pos (mul_pos hv h0) (add_pos_of_pos_of_nonneg hT ht))
  · have htpos : 0 < t := lt_of_le_of_lt
      (div_nonneg (mul_nonneg hT.le h0.le) (sub_pos.2 h1).le) (not_le.1 hc)
    have hq : 0 < √(r₀ * (1 - r₀) * T * t) :=
      Real.sqrt_pos.2 (mul_pos (mul_pos (mul_pos h0 (sub_pos.2 h1)) hT) htpos)
    have hle : v * (1 - 2 * r₀) * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hv.le (by linarith)) ht
    linarith [mul_pos (mul_pos two_pos hv) hq]

end PhysicsMath.StatisticalMechanics.Traffic
