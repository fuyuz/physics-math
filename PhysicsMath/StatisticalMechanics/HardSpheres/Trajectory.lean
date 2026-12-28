module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.Floor
public import PhysicsMath.StatisticalMechanics.HardSpheres.WeakLiouville

/-!
# The trajectory of a state, measurably in the time and the state

The flow `flow ε t` follows the motion of the spheres for a fixed time and almost every state.
Sums over the collisions of a motion need the states at all times at once. Here they are obtained
as limits of the flow at dyadic times: `trajectory ε t z` is the state at the time `t`,
`incomingState ε t z` the state with the velocities with which the spheres arrive at the time `t`,
and `backState ε t y` the initial state of the motion that arrives in the state `y` at the time
`t`. All three are measurable in the pair of the time and the state.

## Physical assumptions
Those of `Postulates.lean` (`IsHardSphereMotion`).

## Main definitions
- `Follows ε z x v`: `x`, `v` is a motion for all times from `z`, with contacts of two spheres
  only, finitely many in bounded intervals, along which the flow at dyadic times is that of `z`
- `regularSet ε N`: a measurable set of full volume of states with such a motion
- `trajectory`, `incomingState`, `backState`

## Main results
- `ae_mem_regularSet`
- `trajectory_eq`, `incomingState_eq`, `backState_incomingState`

## References
- C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*, Springer,
  1994
- I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, arXiv:1208.5753
-/

@[expose] public section

open MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.HardSpheres

variable {N : ℕ} {ε t : ℝ} {z : State N} {x v : ℝ → Fin N → Space3}

/-! ## Motions for all times -/

theorem IsEternalMotion.shift (h : IsEternalMotion ε x v) (s : ℝ) :
    IsEternalMotion ε (fun t => x (s + t)) (fun t => v (s + t)) := by
  intro a T
  simpa only [add_assoc] using h (s + a) T

/-- The window of length `2` around the time `t`. -/
private theorem IsEternalMotion.window (h : IsEternalMotion ε x v) (t : ℝ) :
    IsHardSphereMotion ε 2 (fun r => x (t - 1 + r)) (fun r => v (t - 1 + r)) :=
  h _ _

theorem IsEternalMotion.outside (h : IsEternalMotion ε x v) (t : ℝ) {i j : Fin N} (hij : i ≠ j) :
    ε ^ 2 ≤ radiusSq (x t i - x t j) := by
  have := (h.window t).outside 1 ⟨zero_le_one, one_le_two⟩ i j hij
  simpa only [sub_add_cancel] using this

/-- After every time the motion is free for a while. -/
theorem IsEternalMotion.eventually_ge (h : IsEternalMotion ε x v) (t : ℝ) :
    ∀ᶠ s in 𝓝[≥] t, v s = v t ∧ x s = x t + (s - t) • v t := by
  have hge : Tendsto (fun s => s - (t - 1)) (𝓝[≥] t) (𝓝[≥] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_mem_nhdsWithin.mono fun s (hs : t ≤ s) => show 1 ≤ s - (t - 1) by linarith)
    have := (by fun_prop : Continuous fun s : ℝ => s - (t - 1)).tendsto t
    rw [sub_sub_cancel] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine (hge.eventually ((h.window t).free_after 1 ⟨zero_le_one, one_lt_two⟩)).mono
    fun s hs => ?_
  simp only [add_sub_cancel, sub_add_cancel] at hs
  refine ⟨hs.1, hs.2.trans ?_⟩
  congr 2
  ring

/-- Before every time the motion is free for a while. -/
theorem IsEternalMotion.exists_incoming (h : IsEternalMotion ε x v) (t : ℝ) :
    ∃ w, IsIncomingVelocity x v t w := by
  have hlt : Tendsto (fun s => s - (t - 1)) (𝓝[<] t) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_mem_nhdsWithin.mono fun s (hs : s < t) => show s - (t - 1) < 1 by linarith)
    have := (by fun_prop : Continuous fun s : ℝ => s - (t - 1)).tendsto t
    rw [sub_sub_cancel] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨w, hw⟩ := (h.window t).free_before 1 ⟨one_pos, one_le_two⟩
  refine ⟨w, (hlt.eventually hw).mono fun s hs => ?_⟩
  simp only [add_sub_cancel, sub_add_cancel] at hs
  refine ⟨hs.1, hs.2.trans ?_⟩
  congr 2
  ring

theorem IsEternalMotion.continuous (h : IsEternalMotion ε x v) : Continuous x := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have hc := (h.window t).continuousOn
  have h1 : ContinuousOn x (Icc (t - 1) (t + 1)) := by
    have h2 := hc.comp (s := Icc (t - 1) (t + 1)) (f := fun s => s - (t - 1))
      (by fun_prop : Continuous fun s : ℝ => s - (t - 1)).continuousOn
      (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    refine h2.congr fun s _ => ?_
    simp only [Function.comp_apply, add_sub_cancel]
  exact h1.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- The velocities are those after the collisions. -/
theorem IsEternalMotion.velocity_eq_afterCollisions (h : IsEternalMotion ε x v) (hε : 0 < ε)
    {w : Fin N → Space3} (hw : IsIncomingVelocity x v t w) (hb : HasBinaryContacts ε (x t)) :
    v t = afterCollisions ε (x t) w := by
  have hlt : Tendsto (fun s => t - 1 + s) (𝓝[<] 1) (𝓝[<] t) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_mem_nhdsWithin.mono fun s (hs : s < 1) => show t - 1 + s < t by linarith)
    have := (continuous_const_add (t - 1)).tendsto 1
    rw [sub_add_cancel] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hw' : IsIncomingVelocity (fun r => x (t - 1 + r)) (fun r => v (t - 1 + r)) 1 w := by
    refine (hlt.eventually hw).mono fun s hs => ⟨hs.1, ?_⟩
    simp only [sub_add_cancel]
    refine hs.2.trans ?_
    congr 2
    ring
  have := (h.window t).velocity_eq_afterCollisions hε ⟨one_pos, one_le_two⟩ hw'
    (by simpa only [sub_add_cancel] using hb)
  simpa only [sub_add_cancel] using this

/-- **Conservation of the kinetic energy** for all times. -/
theorem IsEternalMotion.sum_radiusSq_velocity (h : IsEternalMotion ε x v) (t : ℝ) :
    ∑ i, radiusSq (v t i) = ∑ i, radiusSq (v 0 i) := by
  have hwin := h (-|t|) (2 * |t|)
  have ha : |t| ∈ Icc (0 : ℝ) (2 * |t|) := ⟨abs_nonneg t, by linarith [abs_nonneg t]⟩
  have hb : |t| + t ∈ Icc (0 : ℝ) (2 * |t|) :=
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have e1 := hwin.sum_radiusSq_velocity ha
  have e2 := hwin.sum_radiusSq_velocity hb
  simp only [neg_add_cancel, neg_add_cancel_left] at e1 e2
  exact e2.trans e1.symm

/-! ## Regular states -/

/-- The dyadic time `k / 2ⁿ`. -/
noncomputable def dyadic (n : ℕ) (k : ℤ) : ℝ := k / 2 ^ n

/-- `x`, `v` is a motion for all times from the state `z`, with contacts of two spheres only,
finitely many times of contact in bounded intervals, along which the flow at dyadic times agrees
with the flow of `z`. -/
structure Follows (ε : ℝ) (z : State N) (x v : ℝ → Fin N → Space3) : Prop where
  /-- A motion for all times. -/
  motion : IsEternalMotion ε x v
  /-- It starts in `z`. -/
  init : stateOf (x 0) (v 0) = z
  /-- No sphere touches two others. -/
  binary : ∀ t, HasBinaryContacts ε (x t)
  /-- The contacts do not accumulate. -/
  finite : ∀ T, {t ∈ Icc (-T) T | ∃ i j, InContact ε (x t) i j}.Finite
  /-- The flow at dyadic times is the motion. -/
  flow_eq : ∀ n k, flow ε (dyadic n k) z = stateOf (x (dyadic n k)) (v (dyadic n k))
  /-- The flow leads back from the states at dyadic times. -/
  flow_back : ∀ n k, flow ε (-dyadic n k) (flow ε (dyadic n k) z) = z

theorem ae_exists_follows (hε : 0 < ε) :
    ∀ᵐ z : State N, z ∈ phaseSpace ε N → z ∈ separated ε N ∧ ∃ x v, Follows ε z x v := by
  have h1 : ∀ᵐ z : State N, ∀ n : ℕ, ∀ k : ℤ, z ∈ phaseSpace ε N → ∀ x v,
      IsEternalMotion ε x v → (∀ i, (x 0 i, v 0 i) = z i) →
        (∀ i, flow ε (dyadic n k) z i = (x (dyadic n k) i, v (dyadic n k) i)) :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun k =>
      (ae_flow_eq_motion (N := N) hε (dyadic n k)).mono fun z h hD x v hm h0 =>
        (h hD x v hm h0).1
  have h2 : ∀ᵐ z : State N, ∀ n : ℕ, ∀ k : ℤ, z ∈ phaseSpace ε N →
      flow ε (-dyadic n k) (flow ε (dyadic n k) z) = z :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun k =>
      (ae_flow_add (N := N) hε (-dyadic n k) (dyadic n k)).mono fun z h hD => by
        rw [← h hD, neg_add_cancel, flow_zero]
  filter_upwards [ae_exists_isEternalMotion (N := N) hε, h1, h2, ae_flow_mem (N := N) hε 0]
    with z hA h1 h2 h0 hD
  obtain ⟨x, v, hm, hz, hb, hfin, -⟩ := hA hD
  refine ⟨by simpa only [flow_zero] using h0 hD, x, v, hm, funext hz, hb, hfin, fun n k => ?_,
    fun n k => h2 n k hD⟩
  exact funext (h1 n k hD x v hm hz)

/-- A measurable set of states of full volume in which the motion behaves well. -/
noncomputable def regularSet (ε : ℝ) (N : ℕ) : Set (State N) :=
  phaseSpace ε N \ toMeasurable volume
    {z : State N | ¬(z ∈ phaseSpace ε N → z ∈ separated ε N ∧ ∃ x v, Follows ε z x v)}

theorem measurableSet_regularSet (ε : ℝ) (N : ℕ) : MeasurableSet (regularSet ε N) :=
  (measurableSet_phaseSpace ε N).diff (measurableSet_toMeasurable _ _)

theorem regularSet_subset_phaseSpace : regularSet ε N ⊆ phaseSpace ε N :=
  sdiff_subset

theorem exists_follows_of_mem (h : z ∈ regularSet ε N) :
    z ∈ separated ε N ∧ ∃ x v, Follows ε z x v := by
  by_contra h'
  exact h.2 (subset_toMeasurable volume _ fun h'' => h' (h'' h.1))

/-- Almost every state without overlap is regular. -/
theorem ae_mem_regularSet (hε : 0 < ε) :
    ∀ᵐ z : State N, z ∈ phaseSpace ε N → z ∈ regularSet ε N := by
  have h0 : volume (toMeasurable volume
      {z : State N | ¬(z ∈ phaseSpace ε N → z ∈ separated ε N ∧ ∃ x v, Follows ε z x v)})
      = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 (ae_exists_follows hε)
  exact (measure_eq_zero_iff_ae_notMem.1 h0).mono fun z hz hD => ⟨hD, hz⟩

/-! ## The trajectory -/

/-- The first dyadic time of the mesh `2⁻ⁿ` that is not before `t`. -/
noncomputable def dyadicAbove (n : ℕ) (t : ℝ) : ℝ := dyadic n ⌈t * 2 ^ n⌉

/-- The last dyadic time of the mesh `2⁻ⁿ` before `t`. -/
noncomputable def dyadicBelow (n : ℕ) (t : ℝ) : ℝ := dyadic n (⌈t * 2 ^ n⌉ - 1)

theorem dyadicAbove_mem (n : ℕ) (t : ℝ) :
    dyadicAbove n t ∈ Icc t (t + (1 / 2) ^ n) := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h1 := Int.le_ceil (t * 2 ^ n)
  have h3 := Int.ceil_lt_add_one (t * 2 ^ n)
  have e : t + (1 / 2) ^ n = (t * 2 ^ n + 1) / 2 ^ n := by
    rw [one_div_pow]
    field_simp
  rw [dyadicAbove, dyadic, e]
  exact ⟨(le_div_iff₀ h2).2 h1, div_le_div_of_nonneg_right h3.le h2.le⟩

theorem dyadicBelow_mem (n : ℕ) (t : ℝ) :
    dyadicBelow n t ∈ Ico (t - (1 / 2) ^ n) t := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h1 := Int.le_ceil (t * 2 ^ n)
  have h3 := Int.ceil_lt_add_one (t * 2 ^ n)
  have e : t - (1 / 2) ^ n = (t * 2 ^ n - 1) / 2 ^ n := by
    rw [one_div_pow]
    field_simp
  rw [dyadicBelow, dyadic, e, Int.cast_sub, Int.cast_one]
  exact ⟨div_le_div_of_nonneg_right (by linarith) h2.le, (div_lt_iff₀ h2).2 (by linarith)⟩

private theorem tendsto_half_pow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem tendsto_dyadicAbove (t : ℝ) : Tendsto (fun n => dyadicAbove n t) atTop (𝓝[≥] t) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
    (Eventually.of_forall fun n => (dyadicAbove_mem n t).1)
  have h := (tendsto_half_pow.const_add t)
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => (dyadicAbove_mem n t).1) fun n => (dyadicAbove_mem n t).2

theorem tendsto_dyadicBelow (t : ℝ) : Tendsto (fun n => dyadicBelow n t) atTop (𝓝[<] t) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
    (Eventually.of_forall fun n => (dyadicBelow_mem n t).2)
  have h := (tendsto_half_pow.const_sub t)
  rw [sub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun n => (dyadicBelow_mem n t).1) fun n => (dyadicBelow_mem n t).2.le

/-- A function of a dyadic time and of a parameter is measurable if it is for every time. -/
private theorem measurable_comp_dyadic {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {k : α → ℤ} (hk : Measurable k) {f : ℤ → α → β} (hf : ∀ m, Measurable (f m)) :
    Measurable fun a => f (k a) a := by
  have h : Measurable fun p : α × ℤ => f p.2 p.1 := measurable_from_prod_countable_left hf
  exact h.comp (measurable_id.prodMk hk)

private theorem measurable_index (n : ℕ) :
    Measurable fun p : ℝ × State N => ⌈p.1 * 2 ^ n⌉ :=
  Int.measurable_ceil.comp (measurable_fst.mul_const _)

open Classical in
/-- The approximation of the state at the time `p.1` by the flow at a dyadic time. -/
noncomputable def approx (ε : ℝ) (m : ℕ → ℝ → ℤ) (n : ℕ) (p : ℝ × State N) : State N :=
  if p.2 ∈ regularSet ε N then flow ε (dyadic n (m n p.1)) p.2 else p.2

private theorem measurable_approx (ε : ℝ) {m : ℕ → ℝ → ℤ} (hm : ∀ n, Measurable (m n))
    (n : ℕ) : Measurable (approx (N := N) ε m n) := by
  unfold approx
  refine Measurable.ite (measurable_snd (measurableSet_regularSet ε N)) ?_ measurable_snd
  exact measurable_comp_dyadic ((hm n).comp measurable_fst)
    (f := fun k p => flow ε (dyadic n k) p.2) fun k => (measurable_flow ε _).comp measurable_snd

/-- **The state at the time `t`** of the motion from `z`, for regular states `z`; for the others
it is `z`. -/
noncomputable def trajectory (ε t : ℝ) (z : State N) : State N :=
  limUnder atTop fun n => approx ε (fun n t => ⌈t * 2 ^ n⌉) n (t, z)

/-- The state at the time `t` with the velocities with which the spheres arrive, for regular
states `z`; for the others it is `z`. -/
noncomputable def incomingState (ε t : ℝ) (z : State N) : State N :=
  limUnder atTop fun n => approx ε (fun n t => ⌈t * 2 ^ n⌉ - 1) n (t, z)

private theorem stateOf_continuous :
    Continuous fun p : (Fin N → Space3) × (Fin N → Space3) => stateOf p.1 p.2 := by
  unfold stateOf
  fun_prop

/-- Positions that move freely have the expected limit. -/
private theorem tendsto_stateOf_free (y u : Fin N → Space3) {q : ℕ → ℝ} {t : ℝ}
    (hq : Tendsto q atTop (𝓝 t)) :
    Tendsto (fun n => stateOf (y + (q n - t) • u) u) atTop (𝓝 (stateOf y u)) := by
  have hc : Continuous fun s : ℝ => stateOf (y + (s - t) • u) u :=
    stateOf_continuous.comp (Continuous.prodMk (by fun_prop) continuous_const)
  have := (hc.tendsto t).comp hq
  rwa [sub_self, zero_smul, add_zero] at this

private theorem tendsto_approx_above (hz : z ∈ regularSet ε N) (h : Follows ε z x v) (t : ℝ) :
    Tendsto (fun n => approx ε (fun n t => ⌈t * 2 ^ n⌉) n (t, z)) atTop
      (𝓝 (stateOf (x t) (v t))) := by
  have hq := tendsto_dyadicAbove t
  refine (tendsto_stateOf_free (x t) (v t) (hq.mono_right nhdsWithin_le_nhds)).congr' ?_
  refine (hq.eventually (h.motion.eventually_ge t)).mono fun n hn => ?_
  simp only [approx, ite_eq_left hz, h.flow_eq]
  change _ = stateOf (x (dyadicAbove n t)) (v (dyadicAbove n t))
  rw [hn.1, hn.2]

private theorem tendsto_approx_below (hz : z ∈ regularSet ε N) (h : Follows ε z x v) {t : ℝ}
    {w : Fin N → Space3} (hw : IsIncomingVelocity x v t w) :
    Tendsto (fun n => approx ε (fun n t => ⌈t * 2 ^ n⌉ - 1) n (t, z)) atTop
      (𝓝 (stateOf (x t) w)) := by
  have hq := tendsto_dyadicBelow t
  refine (tendsto_stateOf_free (x t) w (hq.mono_right nhdsWithin_le_nhds)).congr' ?_
  refine (hq.eventually hw).mono fun n hn => ?_
  simp only [approx, ite_eq_left hz, h.flow_eq]
  change _ = stateOf (x (dyadicBelow n t)) (v (dyadicBelow n t))
  rw [hn.1, hn.2]

/-- **The trajectory is the motion.** -/
theorem trajectory_eq (hz : z ∈ regularSet ε N) (h : Follows ε z x v) (t : ℝ) :
    trajectory ε t z = stateOf (x t) (v t) :=
  (tendsto_approx_above hz h t).limUnder_eq

theorem incomingState_eq (hz : z ∈ regularSet ε N) (h : Follows ε z x v) {t : ℝ}
    {w : Fin N → Space3} (hw : IsIncomingVelocity x v t w) :
    incomingState ε t z = stateOf (x t) w :=
  (tendsto_approx_below hz h hw).limUnder_eq

theorem trajectory_zero (hz : z ∈ regularSet ε N) : trajectory ε 0 z = z := by
  obtain ⟨-, x, v, h⟩ := exists_follows_of_mem hz
  rw [trajectory_eq hz h, h.init]

theorem approx_of_not (hz : z ∉ regularSet ε N) (m : ℕ → ℝ → ℤ) (n : ℕ) :
    approx ε m n (t, z) = z :=
  ite_eq_right hz

theorem trajectory_of_not (hz : z ∉ regularSet ε N) : trajectory ε t z = z := by
  unfold trajectory
  simp only [approx_of_not hz]
  exact tendsto_const_nhds.limUnder_eq

theorem incomingState_of_not (hz : z ∉ regularSet ε N) : incomingState ε t z = z := by
  unfold incomingState
  simp only [approx_of_not hz]
  exact tendsto_const_nhds.limUnder_eq

theorem measurable_trajectory (ε : ℝ) :
    Measurable fun p : ℝ × State N => trajectory ε p.1 p.2 := by
  refine measurable_of_tendsto_metrizable
    (f := fun n => approx ε (fun n t => ⌈t * 2 ^ n⌉) n)
    (fun n => measurable_approx ε (fun n => Int.measurable_ceil.comp (measurable_id.mul_const _))
      n) (tendsto_pi_nhds.2 fun p => ?_)
  obtain ⟨t, z⟩ := p
  by_cases hz : z ∈ regularSet ε N
  · obtain ⟨-, x, v, h⟩ := exists_follows_of_mem hz
    rw [trajectory_eq hz h]
    exact tendsto_approx_above hz h t
  · simp only [approx_of_not hz, trajectory_of_not hz]
    exact tendsto_const_nhds

theorem measurable_incomingState (ε : ℝ) :
    Measurable fun p : ℝ × State N => incomingState ε p.1 p.2 := by
  refine measurable_of_tendsto_metrizable
    (f := fun n => approx ε (fun n t => ⌈t * 2 ^ n⌉ - 1) n)
    (fun n => measurable_approx ε (fun n =>
      (Int.measurable_ceil.comp (measurable_id.mul_const _)).sub_const 1) n)
    (tendsto_pi_nhds.2 fun p => ?_)
  obtain ⟨t, z⟩ := p
  by_cases hz : z ∈ regularSet ε N
  · obtain ⟨-, x, v, h⟩ := exists_follows_of_mem hz
    obtain ⟨w, hw⟩ := h.motion.exists_incoming t
    rw [incomingState_eq hz h hw]
    exact tendsto_approx_below hz h hw
  · simp only [approx_of_not hz, incomingState_of_not hz]
    exact tendsto_const_nhds

/-! ## Back to the initial state -/

/-- All spheres in free flight during the time `t`. -/
def freeFlight (t : ℝ) (z : State N) : State N := fun i => drift t (z i)

theorem measurable_freeFlight :
    Measurable fun p : ℝ × State N => freeFlight p.1 p.2 := by
  refine Continuous.measurable ?_
  unfold freeFlight drift
  fun_prop

/-- The approximation of the initial state of the motion that arrives in `p.2` at the time
`p.1`. -/
noncomputable def backApprox (ε : ℝ) (n : ℕ) (p : ℝ × State N) : State N :=
  flow ε (-dyadicBelow n p.1) (freeFlight (dyadicBelow n p.1 - p.1) p.2)

private theorem measurable_backApprox (ε : ℝ) (n : ℕ) :
    Measurable (backApprox (N := N) ε n) := by
  refine measurable_comp_dyadic (k := fun p : ℝ × State N => ⌈p.1 * 2 ^ n⌉ - 1)
    ((measurable_index n).sub_const 1)
    (f := fun k p => flow ε (-dyadic n k) (freeFlight (dyadic n k - p.1) p.2)) fun k => ?_
  exact (measurable_flow ε _).comp (measurable_freeFlight.comp
    ((measurable_const.sub measurable_fst).prodMk measurable_snd))

open Classical in
/-- **The initial state of the motion that arrives in the state `y` at the time `t`.** It is only
meaningful for states `y` through which a motion passes. -/
noncomputable def backState (ε t : ℝ) (y : State N) : State N :=
  if ∃ c, Tendsto (fun n => backApprox ε n (t, y)) atTop (𝓝 c) then
    limUnder atTop fun n => backApprox ε n (t, y) else y

theorem measurable_backState (ε : ℝ) :
    Measurable fun p : ℝ × State N => backState ε p.1 p.2 := by
  classical
  have hS : MeasurableSet {p : ℝ × State N |
      ∃ c, Tendsto (fun n => backApprox ε n p) atTop (𝓝 c)} :=
    measurableSet_exists_tendsto (measurable_backApprox ε)
  refine measurable_of_tendsto_metrizable
    (f := fun n (p : ℝ × State N) =>
      if ∃ c, Tendsto (fun n => backApprox ε n p) atTop (𝓝 c) then backApprox ε n p else p.2)
    (fun n => Measurable.ite hS (measurable_backApprox ε n) measurable_snd)
    (tendsto_pi_nhds.2 fun p => ?_)
  by_cases h : ∃ c, Tendsto (fun n => backApprox ε n p) atTop (𝓝 c)
  · simp only [backState, Prod.mk.eta, ite_eq_left h]
    exact tendsto_nhds_limUnder h
  · simp only [backState, Prod.mk.eta, ite_eq_right h]
    exact tendsto_const_nhds

/-- **Back to the start**: from the state in which a regular state arrives at the time `t`,
`backState` leads back to it. -/
theorem backState_incomingState (hz : z ∈ regularSet ε N) (t : ℝ) :
    backState ε t (incomingState ε t z) = z := by
  obtain ⟨-, x, v, h⟩ := exists_follows_of_mem hz
  obtain ⟨w, hw⟩ := h.motion.exists_incoming t
  rw [incomingState_eq hz h hw]
  have hev : ∀ᶠ n in atTop, backApprox ε n (t, stateOf (x t) w) = z := by
    refine ((tendsto_dyadicBelow t).eventually hw).mono fun n hn => ?_
    have e : freeFlight (dyadicBelow n t - t) (stateOf (x t) w)
        = flow ε (dyadicBelow n t) z := by
      refine Eq.trans ?_ (h.flow_eq n _).symm
      change _ = stateOf (x (dyadicBelow n t)) (v (dyadicBelow n t))
      rw [hn.1, hn.2]
      rfl
    change flow ε (-dyadicBelow n t) (freeFlight (dyadicBelow n t - t) (stateOf (x t) w)) = z
    rw [e]
    exact h.flow_back n _
  have hlim : Tendsto (fun n => backApprox ε n (t, stateOf (x t) w)) atTop (𝓝 z) :=
    tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)
  rw [backState, ite_eq_left ⟨z, hlim⟩, hlim.limUnder_eq]

end PhysicsMath.StatisticalMechanics.HardSpheres
