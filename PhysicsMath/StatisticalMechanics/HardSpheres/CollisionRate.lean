module

public import PhysicsMath.Mathematics.IntervalMeasure
public import PhysicsMath.StatisticalMechanics.HardSpheres.CollisionBounds

/-!
# The rate of collisions

The collisions of the spheres `i` and `j`, counted with their time and the configuration in which
they arrive, summed over the initial states, are distributed as

`dt × ε² ((v_i - v_j)·ω)₋ dω dv_i dv_j dx_j ∏_{k ≠ i, j} dx_k dv_k`

(Santaló's formula). So the average over the phase space of a sum over the collisions is an
integral over the times and the configurations in contact. With a density `f₀` of the initial
state, the integrand on the boundary is multiplied with `f₀` at the initial state of the motion
through the configuration (`backState`), which plays the role of the trace of the density on the
boundary.

The proof is in four steps: `TwoPairs.lean`, `CollisionCount.lean`, `CollisionBounds.lean` and
this file. It compares with the motion in separate pairs for a short time, in which the flux of free
flight is exact (`ContactMeasure.lean`). The states in which two pairs of spheres are close to
contact have a volume of the order of the square of the time step. An upper bound follows by
counting the collisions step by step, a lower bound from the first step and the invariance of the
volume.

## Physical assumptions
Those of `Postulates.lean` (`IsHardSphereMotion`).

## Main definitions
- `collisionEvents ε i j`: the times and incoming states of the collisions, over all initial states

## Main results
- `collisionEvents_eq_prod`: Santaló's formula
- `lintegral_sum_collisions`, `lintegral_mul_sum_collisions`: the same for sums over collisions,
  without and with a density

## References
- C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*, Springer,
  1994
- I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, arXiv:1208.5753
-/

@[expose] public section

open MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology ENNReal

namespace PhysicsMath.StatisticalMechanics.HardSpheres

variable {N : ℕ} {ε t δ L h : ℝ} {i j a b : Fin N} {z w : State N}
  {x v : ℝ → Fin N → Space3} {E : Set (State N)}

/-! ## Additivity in time -/

/-- The collisions after the time `a` are those of the state at that time. -/
private theorem tsum_shift (hε : 0 < ε) (hz : z ∈ regularSet ε N) {a b : ℝ}
    (hz' : trajectory ε a z ∈ regularSet ε N) :
    ∑' s : ↥(contactTimes ε i j z ∩ Ioc a (a + b)),
        E.indicator (1 : State N → ℝ≥0∞) (incomingState ε s z)
      = collisionCount ε b i j E (trajectory ε a z) := by
  obtain ⟨-, x, v, hf⟩ := exists_follows_of_mem hz
  obtain ⟨hsep', x', v', hf'⟩ := exists_follows_of_mem hz'
  have h0 : ∀ i j, ¬InContact ε (x' 0) i j := by
    intro i j hc
    have e : ∀ k, x' 0 k = (trajectory ε a z k).1 := fun k =>
      congrArg Prod.fst (congrFun hf'.init k)
    refine (hsep' i j hc.1).ne' ?_
    rw [← e, ← e]
    exact hc.2
  have hinit : ∀ k, (x' 0 k, v' 0 k) = (x a k, v a k) := fun k => by
    have h1 := congrFun hf'.init k
    rw [trajectory_eq hz hf] at h1
    exact h1
  have huniq := hf'.motion.unique (hf.motion.shift a) hε hf'.binary h0
    (funext fun k => by
      rw [add_zero]
      exact (congrArg Prod.fst (hinit k)).symm)
    (funext fun k => by
      rw [add_zero]
      exact (congrArg Prod.snd (hinit k)).symm)
  have hx : ∀ r, x' r = x (a + r) := fun r => (congrFun huniq.1 r).symm
  have hv : ∀ r, v' r = v (a + r) := fun r => (congrFun huniq.2 r).symm
  have htimes : ∀ r, r ∈ contactTimes ε i j (trajectory ε a z) ∩ Ioc 0 b
      ↔ a + r ∈ contactTimes ε i j z ∩ Ioc a (a + b) := by
    intro r
    refine and_congr ?_ (and_congr (lt_add_iff_pos_right a).symm (add_le_add_iff_left a).symm)
    rw [mem_contactTimes_iff hz' hf', mem_contactTimes_iff hz hf, hx]
  have hstate : ∀ r, incomingState ε r (trajectory ε a z) = incomingState ε (a + r) z := by
    intro r
    obtain ⟨u, hu⟩ := hf'.motion.exists_incoming r
    have hu' : IsIncomingVelocity x v (a + r) u := by
      have hlt : Tendsto (fun q => q - a) (𝓝[<] (a + r)) (𝓝[<] r) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (eventually_mem_nhdsWithin.mono fun q (hq : q < a + r) =>
            show q - a < r by linarith)
        have := (by fun_prop : Continuous fun q : ℝ => q - a).tendsto (a + r)
        rw [add_sub_cancel_left] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine (hlt.eventually hu).mono fun q hq => ?_
      rw [hv, hx, hx, add_sub_cancel] at hq
      refine ⟨hq.1, hq.2.trans ?_⟩
      congr 2
      ring
    rw [incomingState_eq hz' hf' hu, incomingState_eq hz hf hu', hx]
  set e : ↥(contactTimes ε i j (trajectory ε a z) ∩ Ioc 0 b)
      ≃ ↥(contactTimes ε i j z ∩ Ioc a (a + b)) :=
    (Equiv.addLeft a).subtypeEquiv fun r => htimes r with he
  rw [collisionCount, ← e.tsum_eq]
  refine tsum_congr fun r => ?_
  rw [hstate]
  rfl

/-- **The mean number of collisions is additive** in time, by the invariance of the volume. -/
private theorem lintegral_count_add (hε : 0 < ε) (hEm : MeasurableSet E) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    ∫⁻ z in phaseSpace ε N, collisionCount ε (a + b) i j E z
      = (∫⁻ z in phaseSpace ε N, collisionCount ε a i j E z)
        + ∫⁻ z in phaseSpace ε N, collisionCount ε b i j E z := by
  have hm := measurable_collisionCount ε b i j hEm
  have hmp := measurePreserving_flow (N := N) hε a
  have h : ∀ᵐ z ∂volume.restrict (phaseSpace ε N), collisionCount ε (a + b) i j E z
      = collisionCount ε a i j E z + collisionCount ε b i j E (flow ε a z) := by
    rw [ae_restrict_iff' (measurableSet_phaseSpace ε N)]
    filter_upwards [ae_mem_regularSet (N := N) hε,
      ae_comp_flow hε a (ae_mem_regularSet (N := N) hε), ae_flow_eq_motion (N := N) hε a]
      with z h1 h2 h3 hD
    have hz := h1 hD
    obtain ⟨-, x, v, hf⟩ := exists_follows_of_mem hz
    have htr : flow ε a z = trajectory ε a z := by
      rw [trajectory_eq hz hf]
      exact funext (h3 hD x v hf.motion fun k => congrFun hf.init k).1
    have hz' : trajectory ε a z ∈ regularSet ε N := htr ▸ h2 hD
    rw [htr, ← tsum_shift hε hz hz']
    exact tsum_inter_Ioc_add _ (fun s => E.indicator (1 : State N → ℝ≥0∞) (incomingState ε s z))
      ha (le_add_of_nonneg_right hb)
  rw [lintegral_congr_ae h, lintegral_add_left (measurable_collisionCount ε a i j hEm),
    hmp.lintegral_comp hm]

private theorem lintegral_count_mul (hε : 0 < ε) (hEm : MeasurableSet E) {a : ℝ} (ha : 0 ≤ a)
    (n : ℕ) :
    ∫⁻ z in phaseSpace ε N, collisionCount ε (n * a) i j E z
      = n * ∫⁻ z in phaseSpace ε N, collisionCount ε a i j E z := by
  induction n with
  | zero =>
    have h0 : ∀ z : State N, collisionCount ε (((0 : ℕ) : ℝ) * a) i j E z = 0 := by
      intro z
      have : contactTimes ε i j z ∩ Ioc 0 (((0 : ℕ) : ℝ) * a) = ∅ := by
        rw [Nat.cast_zero, zero_mul, Ioc_self, inter_empty]
      rw [collisionCount, tsum_congr_set_coe
        (fun s => E.indicator (1 : State N → ℝ≥0∞) (incomingState ε s z)) this, tsum_empty]
    rw [lintegral_congr h0, lintegral_zero, Nat.cast_zero, zero_mul]
  | succ n ih =>
    have e : ((n + 1 : ℕ) : ℝ) * a = n * a + a := by push_cast; ring
    rw [e, lintegral_count_add hε hEm (mul_nonneg n.cast_nonneg ha) ha, ih]
    push_cast
    ring

/-! ## The rate -/

/-- Bounded configurations have a finite flux. -/
private theorem contactMeasureAll_ne_top (hε : 0 < ε) (hij : i ≠ j) (hL : 0 ≤ L)
    (hEm : MeasurableSet E) (hE : E ⊆ boundedStates L) : contactMeasureAll ε i j E ≠ ⊤ := by
  have h := lintegral_freeHit (δ := 1) hε hij.symm (g := E.indicator (1 : State N → ℝ≥0∞))
    (measurable_one.indicator hEm)
  rw [ENNReal.ofReal_one, one_mul, lintegral_indicator_one hEm] at h
  rw [← h]
  set box : Set Particle := {y | radius y ≤ 2 * L} ×ˢ {y | radius y ≤ 2 * L} with hbox
  have hball : MeasurableSet {y : Space3 | radius y ≤ 2 * L} :=
    measurableSet_le continuous_radius.measurable measurable_const
  have hfin : volume {y : Space3 | radius y ≤ 2 * L} ≠ ⊤ := by
    refine (measure_mono (t := Metric.closedBall 0 (2 * L)) fun y hy => ?_).trans_lt
      (isCompact_closedBall _ _).measure_lt_top |>.ne
    rw [mem_closedBall_zero_iff]
    exact (norm_le_radius y).trans hy
  have hpi : MeasurableSet (univ.pi fun _ : Fin N => box) :=
    .univ_pi fun _ => hball.prod hball
  refine ne_top_of_le_ne_top (b := volume (univ.pi fun _ : Fin N => box)) ?_ ?_
  · rw [volume_pi_pi]
    refine ENNReal.prod_ne_top fun _ _ => ?_
    rw [hbox, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top hfin hfin
  rw [← lintegral_indicator_one hpi]
  refine lintegral_mono fun z => ?_
  classical
  unfold freeHit
  split
  swap
  · exact zero_le
  rename_i hmeet
  set τ := hitTime ε ((z i).1 - (z j).1) ((z i).2 - (z j).2) with hτ
  by_cases hmem : freeFlight τ z ∈ E
  swap
  · rw [indicator_of_notMem hmem]
    exact zero_le
  obtain ⟨hpos, hen⟩ := hE hmem
  have hτ0 : 0 < τ := by
    have hhit : Hits ε ((z i).1 - (z j).1) ((z i).2 - (z j).2) :=
      ⟨hmeet.1.2.1, hmeet.1.2.2.le⟩
    exact hhit.hitTime_pos (admissible_of_lt hmeet.1.1)
  have hτ1 : τ ≤ 1 := hmeet.2
  have hspeed : ∀ k, radius (z k).2 ≤ L := radius_le_of_energy hL hen
  have hz : z ∈ univ.pi fun _ : Fin N => box := by
    intro k _
    refine ⟨?_, (hspeed k).trans (by linarith : L ≤ 2 * L)⟩
    have h1 := radius_add_le (freeFlight τ z k).1 (-(τ • (z k).2))
    have e : (freeFlight τ z k).1 + -(τ • (z k).2) = (z k).1 := by
      simp only [freeFlight, drift, add_neg_cancel_right]
    rw [e, radius_neg, radius_smul, abs_of_pos hτ0] at h1
    have h2 := hpos k
    have h3 : τ * radius (z k).2 ≤ 1 * L :=
      mul_le_mul hτ1 (hspeed k) (radius_nonneg _) zero_le_one
    change radius (z k).1 ≤ 2 * L
    linarith
  rw [indicator_of_mem hz]
  exact indicator_le_self' (fun _ _ => zero_le) _

/-- The rate of collisions for bounded sets of configurations. -/
private theorem lintegral_count_of_bounded (hε : 0 < ε) (hij : i ≠ j) (hL : 0 ≤ L) (ht : 0 < t)
    (hEm : MeasurableSet E) (hE : E ⊆ boundedStates L ∩ phaseSpace ε N) :
    ∫⁻ z in phaseSpace ε N, collisionCount ε t i j E z
      = ENNReal.ofReal t * contactMeasureAll ε i j E := by
  refine le_antisymm (lintegral_count_le hε hij hL ht hEm (hE.trans inter_subset_left)) ?_
  set μ := contactMeasureAll ε i j E with hμ
  obtain ⟨C, hC, hCle⟩ := exists_volume_twoShells_le (N := N) hε (2 * L)
  set δ : ℕ → ℝ := fun n => t / n with hδ
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ δ n ≤ 1 ∧ 2 * L * δ n ≤ min (ε / 2) (1 / 2) := by
    have h1 := hδlim.const_mul (2 * L)
    rw [mul_zero] at h1
    exact (eventually_ge_atTop 1).and ((hδlim.eventually_le_const one_pos).and
      (h1.eventually_le_const (lt_min (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 2))))
  -- the bound from one step, added up
  have hbound : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal t * μ
      ≤ (∫⁻ z in phaseSpace ε N, collisionCount ε t i j E z)
        + C * ENNReal.ofReal ((2 * L * t) ^ 2 / n) := by
    filter_upwards [hsmall] with n hn
    obtain ⟨hn1, hn2, hn3⟩ := hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn1
    have hδ0 : 0 < δ n := div_pos ht hn0
    have hnδ : (n : ℝ) * δ n = t := by
      simp only [hδ]
      rw [mul_div_cancel₀ _ hn0.ne']
    have hstep : ENNReal.ofReal (δ n) * μ
        ≤ (∫⁻ z in phaseSpace ε N, collisionCount ε (δ n) i j E z)
          + C * ENNReal.ofReal (2 * L * δ n) ^ 2 := by
      have hg : Measurable (E.indicator (1 : State N → ℝ≥0∞)) := measurable_one.indicator hEm
      have h1 : ∫⁻ z, freeHit ε (δ n) i j (E.indicator 1) z = ENNReal.ofReal (δ n) * μ := by
        rw [lintegral_freeHit hε hij.symm hg, lintegral_indicator_one hEm]
      have h2 : ∀ᵐ z : State N, freeHit ε (δ n) i j (E.indicator 1) z
          ≤ (phaseSpace ε N).indicator (collisionCount ε (δ n) i j E) z
            + (twoShells ε (2 * L) (2 * L * δ n)).indicator 1 z := by
        filter_upwards [ae_mem_regularSet (N := N) hε] with z hz
        exact freeHit_le_count hε hij hL hE hδ0 hn2
          (hn3.trans ((min_le_left _ _).trans (half_le_self hε.le))) hz
      rw [← h1]
      refine (lintegral_mono_ae h2).trans ?_
      rw [lintegral_add_left ((measurable_collisionCount ε (δ n) i j hEm).indicator
          (measurableSet_phaseSpace ε N)),
        lintegral_indicator (measurableSet_phaseSpace ε N),
        lintegral_indicator_one (measurableSet_twoShells _ _ _)]
      exact add_le_add_right (hCle _ (by positivity) (hn3.trans (min_le_left _ _))
        (hn3.trans (min_le_right _ _))) _
    have h3 := mul_le_mul_right hstep (n : ℝ≥0∞)
    rw [mul_add, ← mul_assoc, ← lintegral_count_mul hε hEm hδ0.le, hnδ,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hnδ] at h3
    refine h3.trans_eq ?_
    congr 1
    rw [← ENNReal.ofReal_pow (by positivity), mul_left_comm,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 2
    simp only [hδ]
    field_simp
  have hlim : Tendsto (fun n : ℕ => (∫⁻ z in phaseSpace ε N, collisionCount ε t i j E z)
      + C * ENNReal.ofReal ((2 * L * t) ^ 2 / n)) atTop
      (𝓝 (∫⁻ z in phaseSpace ε N, collisionCount ε t i j E z)) := by
    have h1 : Tendsto (fun n : ℕ => (2 * L * t) ^ 2 / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h1) (Or.inr hC)
    rw [ENNReal.ofReal_zero, mul_zero] at h2
    have h3 := h2.const_add (∫⁻ z in phaseSpace ε N, collisionCount ε t i j E z)
    rwa [add_zero] at h3
  exact ge_of_tendsto hlim hbound

/-! ## Santaló's formula -/

/-- The times after `0` and the incoming states of the collisions of `i` and `j`, over all initial
states. -/
noncomputable def collisionEvents (ε : ℝ) (i j : Fin N) : Measure (ℝ × State N) :=
  (volume.restrict (phaseSpace ε N)).bind fun z =>
    Measure.sum fun s : ↥(contactTimes ε i j z ∩ Ioi 0) =>
      Measure.dirac ((s : ℝ), incomingState ε s z)

private theorem measurable_events (ε : ℝ) (i j : Fin N) :
    Measurable fun z : State N => Measure.sum fun s : ↥(contactTimes ε i j z ∩ Ioi 0) =>
      Measure.dirac ((s : ℝ), incomingState ε s z) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have hg : Measurable (A.indicator (1 : ℝ × State N → ℝ≥0∞)) := measurable_one.indicator hA
  have e : ∀ z : State N, (Measure.sum fun s : ↥(contactTimes ε i j z ∩ Ioi 0) =>
      Measure.dirac ((s : ℝ), incomingState ε s z)) A
      = ∑' m : ℕ, ∑' s : ↥(contactTimes ε i j z ∩ Ioc (m : ℝ) (m + 1)),
        A.indicator 1 ((s : ℝ), incomingState ε s z) := by
    intro z
    rw [Measure.sum_apply _ hA, ← tsum_inter_Ioi (contactTimes ε i j z)
      (fun s => A.indicator 1 (s, incomingState ε s z))]
    exact tsum_congr fun s => Measure.dirac_apply' _ hA
  simp only [e]
  refine Measurable.tsum fun m => measurable_tsum_contactTimes ε i j
    (F := fun p : State N × ℝ => A.indicator 1 (p.2, incomingState ε p.2 p.1)) ?_ _ _
  exact hg.comp (measurable_snd.prodMk
    (Measurable.comp (g := fun p : ℝ × State N => incomingState ε p.1 p.2)
      (f := fun p : State N × ℝ => (p.2, p.1)) (measurable_incomingState ε)
      (measurable_snd.prodMk measurable_fst)))

/-- An integral over the collisions is the mean of the sum over the collisions. -/
theorem lintegral_collisionEvents (ε : ℝ) (i j : Fin N) {g : ℝ × State N → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ p, g p ∂collisionEvents ε i j
      = ∫⁻ z in phaseSpace ε N, ∑' s : ↥(contactTimes ε i j z ∩ Ioi 0),
          g (s, incomingState ε s z) := by
  rw [collisionEvents, Measure.lintegral_bind (measurable_events ε i j).aemeasurable
    hg.aemeasurable]
  refine lintegral_congr fun z => ?_
  rw [lintegral_sum_measure]
  exact tsum_congr fun s => lintegral_dirac' _ hg

private theorem collisionEvents_prod (ε t : ℝ) (i j : Fin N) (hEm : MeasurableSet E) :
    collisionEvents ε i j (Ioc 0 t ×ˢ E)
      = ∫⁻ z in phaseSpace ε N, collisionCount ε t i j E z := by
  have hm : MeasurableSet (Ioc (0 : ℝ) t ×ˢ E) := measurableSet_Ioc.prod hEm
  rw [← lintegral_indicator_one hm, lintegral_collisionEvents ε i j
    (measurable_one.indicator hm)]
  refine lintegral_congr fun z => ?_
  have e : contactTimes ε i j z ∩ Ioc 0 t = (contactTimes ε i j z ∩ Ioi 0) ∩ Iic t := by
    rw [inter_assoc, Ioi_inter_Iic]
  rw [collisionCount, tsum_congr_set_coe
    (fun s => E.indicator (1 : State N → ℝ≥0∞) (incomingState ε s z)) e,
    tsum_subtype (contactTimes ε i j z ∩ Ioi 0 ∩ Iic t)
      (fun s => E.indicator (1 : State N → ℝ≥0∞) (incomingState ε s z)),
    tsum_subtype (contactTimes ε i j z ∩ Ioi 0)
      (fun s => (Ioc (0 : ℝ) t ×ˢ E).indicator (1 : ℝ × State N → ℝ≥0∞)
        (s, incomingState ε s z))]
  refine tsum_congr fun s => ?_
  classical
  simp only [indicator_apply, mem_inter_iff, mem_prod, mem_Ioc, mem_Ioi, mem_Iic, Pi.one_apply]
  by_cases h1 : s ∈ contactTimes ε i j z <;> by_cases h2 : 0 < s <;> by_cases h3 : s ≤ t <;>
    simp [h1, h2, h3]

/-- The incoming states are in the phase space. -/
private theorem incomingState_mem_phaseSpace (hz : z ∈ regularSet ε N) (s : ℝ) :
    incomingState ε s z ∈ phaseSpace ε N := by
  obtain ⟨-, x, v, hf⟩ := exists_follows_of_mem hz
  obtain ⟨u, hu⟩ := hf.motion.exists_incoming s
  rw [incomingState_eq hz hf hu]
  exact fun a b hab => hf.motion.outside s hab

private theorem collisionEvents_inter_phaseSpace (A : Set ℝ)
    (hA : MeasurableSet A) (hEm : MeasurableSet E) :
    collisionEvents ε i j (A ×ˢ E) = collisionEvents ε i j (A ×ˢ (E ∩ phaseSpace ε N)) := by
  have h1 : MeasurableSet (A ×ˢ E) := hA.prod hEm
  have h2 : MeasurableSet (A ×ˢ (E ∩ phaseSpace ε N)) :=
    hA.prod (hEm.inter (measurableSet_phaseSpace ε N))
  rw [← lintegral_indicator_one h1, ← lintegral_indicator_one h2,
    lintegral_collisionEvents ε i j (measurable_one.indicator h1),
    lintegral_collisionEvents ε i j (measurable_one.indicator h2)]
  refine lintegral_congr fun z => tsum_congr fun s => ?_
  have hz : z ∈ regularSet ε N := s.2.1.1
  have hmem := incomingState_mem_phaseSpace hz (s : ℝ)
  classical
  simp only [indicator_apply, mem_prod, mem_inter_iff, hmem, and_true]

/-- **Santaló's formula**: the collisions of the spheres `i` and `j`, with their times and the
configurations in which they arrive, summed over the initial states, have the distribution
`dt × ε² ((v_i - v_j)·ω)₋ dω dv_i dv_j dx_j ∏_{k ≠ i, j} dx_k dv_k`. -/
theorem collisionEvents_eq_prod (hε : 0 < ε) (hij : i ≠ j) :
    collisionEvents (N := N) ε i j = (volume.restrict (Ioi 0)).prod (contactMeasure ε i j) := by
  classical
  set μ := contactMeasure (N := N) ε i j with hμ
  -- the bounded configurations
  set B : ℕ → Set (State N) := fun n => boundedStates n ∩ phaseSpace ε N with hB
  have hBm : ∀ n, MeasurableSet (B n) := fun n =>
    (measurableSet_boundedStates _).inter (measurableSet_phaseSpace ε N)
  have hBmono : Monotone B := by
    intro m n hmn y hy
    have h : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    exact ⟨⟨fun k => (hy.1.1 k).trans h,
      hy.1.2.trans (pow_le_pow_left₀ m.cast_nonneg h 2)⟩, hy.2⟩
  have hBU : ⋃ n, B n = phaseSpace ε N := by
    refine Subset.antisymm (iUnion_subset fun n => inter_subset_right) fun y hy => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge ((∑ k, radius (y k).1) + (∑ k, radiusSq (y k).2) + 1)
    have h1 : 0 ≤ ∑ k, radius (y k).1 := Finset.sum_nonneg fun _ _ => radius_nonneg _
    have h2 : 0 ≤ ∑ k, radiusSq (y k).2 := Finset.sum_nonneg fun _ _ => radiusSq_nonneg _
    refine mem_iUnion.2 ⟨n, ⟨fun k => ?_, ?_⟩, hy⟩
    · have := Finset.single_le_sum (f := fun k => radius (y k).1) (fun _ _ => radius_nonneg _)
        (Finset.mem_univ k)
      linarith
    · have h3 : (1 : ℝ) ≤ n := by linarith
      have h4 : (n : ℝ) ≤ n ^ 2 := le_self_pow₀ h3 two_ne_zero
      linarith
  have hμE : ∀ E : Set (State N), MeasurableSet E → E ⊆ phaseSpace ε N →
      μ E = contactMeasureAll ε i j E := by
    intro E hE hsub
    rw [hμ, contactMeasure, Measure.restrict_apply hE, inter_eq_left.2 hsub]
  have hμB : ∀ n, μ (B n) ≠ ⊤ := fun n => by
    rw [hμE _ (hBm n) inter_subset_right]
    exact contactMeasureAll_ne_top hε hij n.cast_nonneg (hBm n) inter_subset_left
  have : SigmaFinite μ := by
    refine Measure.sigmaFinite_of_countable
      (S := range (fun n => B n ∪ (phaseSpace ε N)ᶜ)) (countable_range _) ?_ ?_
    · rintro s ⟨n, rfl⟩
      refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨(hμB n).lt_top, ?_⟩)
      rw [hμ, contactMeasure, Measure.restrict_apply (measurableSet_phaseSpace ε N).compl,
        compl_inter_self, measure_empty]
      exact ENNReal.zero_lt_top
    · rw [sUnion_range, ← iUnion_union, hBU, union_compl_self]
  refine (Measure.prod_eq fun A E hA hE => ?_).symm
  -- first for bounded configurations
  have key : ∀ (n : ℕ) (E : Set (State N)), MeasurableSet E → E ⊆ B n →
      collisionEvents ε i j (A ×ˢ E) = volume.restrict (Ioi 0) A * μ E := by
    intro n E hE hsub
    have hsub' : E ⊆ phaseSpace ε N := hsub.trans inter_subset_right
    have hfin : μ E ≠ ⊤ := ne_top_of_le_ne_top (hμB n) (measure_mono hsub)
    have hcount : ∀ t : ℝ, 0 ≤ t → collisionEvents ε i j (Ioc 0 t ×ˢ E)
        = ENNReal.ofReal t * μ E := by
      intro t ht
      rcases ht.eq_or_lt with rfl | ht
      · rw [Ioc_self, empty_prod, measure_empty, ENNReal.ofReal_zero, zero_mul]
      rw [collisionEvents_prod ε t i j hE, hμE E hE hsub']
      exact lintegral_count_of_bounded hε hij n.cast_nonneg ht hE hsub
    -- as measures of the sets of times
    set ν : Measure ℝ := ((collisionEvents ε i j).restrict (univ ×ˢ E)).map Prod.fst with hν
    have hνA : ∀ A : Set ℝ, MeasurableSet A → ν A = collisionEvents ε i j (A ×ˢ E) := by
      intro A hA
      rw [hν, Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA)]
      congr 1
      ext p
      simp [mem_prod]
    have hpos : ∀ A : Set ℝ, MeasurableSet A → ν A = ν (A ∩ Ioi 0) := by
      intro A hA
      rw [hνA A hA, hνA _ (hA.inter measurableSet_Ioi)]
      have h1 : MeasurableSet (A ×ˢ E) := hA.prod hE
      have h2 : MeasurableSet ((A ∩ Ioi 0) ×ˢ E) := (hA.inter measurableSet_Ioi).prod hE
      rw [← lintegral_indicator_one h1, ← lintegral_indicator_one h2,
        lintegral_collisionEvents ε i j (measurable_one.indicator h1),
        lintegral_collisionEvents ε i j (measurable_one.indicator h2)]
      refine lintegral_congr fun z => tsum_congr fun s => ?_
      have hs : (s : ℝ) ∈ Ioi (0 : ℝ) := s.2.2
      simp only [indicator_apply, mem_prod, mem_inter_iff, hs, and_true]
    have h := eq_smul_volume_restrict_Ioi hfin hpos fun t ht => by
      rw [hνA _ measurableSet_Ioc, hcount t ht]
    rw [← hνA A hA, h, smul_apply, smul_eq_mul, mul_comm]
  rw [collisionEvents_inter_phaseSpace A hA hE]
  have hμE' : μ E = μ (E ∩ phaseSpace ε N) := by
    rw [hμ, contactMeasure, Measure.restrict_apply hE,
      Measure.restrict_apply (hE.inter (measurableSet_phaseSpace ε N)), inter_assoc, inter_self]
  rw [hμE', ← hBU, inter_iUnion, prod_iUnion]
  have hm1 : Monotone fun n => A ×ˢ (E ∩ B n) := fun m n h =>
    prod_mono Subset.rfl (inter_subset_inter_right _ (hBmono h))
  have hm2 : Monotone fun n => E ∩ B n := fun m n h => inter_subset_inter_right _ (hBmono h)
  rw [hm1.measure_iUnion, hm2.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_congr fun n => key n _ (hE.inter (hBm n)) inter_subset_right

/-- **The sum over the collisions**, averaged over the phase space, is the integral over the times
and the configurations in contact. -/
theorem lintegral_sum_collisions (hε : 0 < ε) (hij : i ≠ j) {g : ℝ × State N → ℝ≥0∞}
    (hg : Measurable g) (t : ℝ) :
    ∫⁻ z in phaseSpace ε N, ∑' s : ↥(contactTimes ε i j z ∩ Ioc 0 t),
        g (s, incomingState ε s z)
      = ∫⁻ s in Ioc 0 t, ∫⁻ y, g (s, y) ∂contactMeasure ε i j := by
  set g' := (Ioc (0 : ℝ) t ×ˢ univ).indicator g with hg'
  have hg'm : Measurable g' := hg.indicator (measurableSet_Ioc.prod .univ)
  have h1 : ∫⁻ z in phaseSpace ε N, ∑' s : ↥(contactTimes ε i j z ∩ Ioc 0 t),
        g (s, incomingState ε s z)
      = ∫⁻ p, g' p ∂collisionEvents ε i j := by
    rw [lintegral_collisionEvents ε i j hg'm]
    refine lintegral_congr fun z => ?_
    have e : contactTimes ε i j z ∩ Ioc 0 t = (contactTimes ε i j z ∩ Ioi 0) ∩ Iic t := by
      rw [inter_assoc, Ioi_inter_Iic]
    rw [tsum_congr_set_coe (fun s => g (s, incomingState ε s z)) e,
      tsum_subtype (contactTimes ε i j z ∩ Ioi 0 ∩ Iic t)
        (fun s => g (s, incomingState ε s z)),
      tsum_subtype (contactTimes ε i j z ∩ Ioi 0) (fun s => g' (s, incomingState ε s z))]
    refine tsum_congr fun s => ?_
    classical
    simp only [hg', indicator_apply, mem_inter_iff, mem_prod, mem_Ioc, mem_Ioi, mem_Iic,
      mem_univ, and_true]
    by_cases h1 : s ∈ contactTimes ε i j z <;> by_cases h2 : 0 < s <;>
      by_cases h3 : s ≤ t <;> simp [h1, h2, h3]
  rw [h1, collisionEvents_eq_prod hε hij, lintegral_prod _ hg'm.aemeasurable,
    ← lintegral_indicator measurableSet_Ioc,
    ← lintegral_indicator (measurableSet_Ioi (a := (0 : ℝ)))]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ Ioc 0 t
  · rw [indicator_of_mem hs, indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs.1)]
    refine lintegral_congr fun y => ?_
    exact indicator_of_mem (show (s, y) ∈ Ioc (0 : ℝ) t ×ˢ univ from ⟨hs, mem_univ _⟩) g
  rw [indicator_of_notMem hs]
  have h0 : ∀ y : State N, g' (s, y) = 0 := fun y =>
    indicator_of_notMem (show (s, y) ∉ Ioc (0 : ℝ) t ×ˢ (univ : Set (State N))
      from fun h => hs h.1) g
  by_cases h : s ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem h]
    simp only [h0, lintegral_zero]
  · rw [indicator_of_notMem h]

/-- **The sum over the collisions with a density** `f₀` of the initial state: the integrand on the
boundary is multiplied with `f₀` at the initial state of the motion through the configuration. -/
theorem lintegral_mul_sum_collisions (hε : 0 < ε) (hij : i ≠ j) {g : ℝ × State N → ℝ≥0∞}
    (hg : Measurable g) {f₀ : State N → ℝ≥0∞} (hf : Measurable f₀) (t : ℝ) :
    ∫⁻ z in phaseSpace ε N, f₀ z * ∑' s : ↥(contactTimes ε i j z ∩ Ioc 0 t),
        g (s, incomingState ε s z)
      = ∫⁻ s in Ioc 0 t, ∫⁻ y, g (s, y) * f₀ (backState ε s y) ∂contactMeasure ε i j := by
  have hm : Measurable fun p : ℝ × State N => g p * f₀ (backState ε p.1 p.2) :=
    hg.mul (hf.comp (measurable_backState ε))
  rw [← lintegral_sum_collisions hε hij hm t]
  refine lintegral_congr_ae ?_
  rw [EventuallyEq, ae_restrict_iff' (measurableSet_phaseSpace ε N)]
  refine (ae_mem_regularSet (N := N) hε).mono fun z h hD => ?_
  simp only [backState_incomingState (h hD), ENNReal.tsum_mul_right]
  rw [mul_comm]

end PhysicsMath.StatisticalMechanics.HardSpheres
