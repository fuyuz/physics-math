module

public import PhysicsMath.StatisticalMechanics.HardSpheres.CollisionCount
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Upper and lower bounds for the number of collisions

The mean number of collisions in a time `t`, over the states of bounded energy. An upper bound
follows by counting the collisions step by step, a lower bound from the collisions that the flux of
free flight counts in the first step.

## Physical assumptions
Those of `Postulates.lean` (`IsHardSphereMotion`).

## Main definitions
- `boundedStates L`: the states with positions and energy bounded by `L`

## Main results
- `lintegral_count_le`: the upper bound
- `freeHit_le_count`: the lower bound for one step
-/

@[expose] public section

open MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology ENNReal

namespace PhysicsMath.StatisticalMechanics.HardSpheres

variable {N : ℕ} {ε t δ L h : ℝ} {i j a b : Fin N} {z w : State N}
  {x v : ℝ → Fin N → Space3} {E : Set (State N)}

/-! ## The upper bound -/

/-- The configurations with positions and kinetic energy bounded by `L`. -/
def boundedStates (L : ℝ) : Set (State N) :=
  {y | (∀ k, radius (y k).1 ≤ L) ∧ ∑ k, radiusSq (y k).2 ≤ L ^ 2}

theorem measurableSet_boundedStates (L : ℝ) : MeasurableSet (boundedStates (N := N) L) := by
  have h1 : MeasurableSet {y : State N | ∀ k, radius (y k).1 ≤ L} := by
    rw [ofPred_forall]
    refine .iInter fun k => measurableSet_le ?_ measurable_const
    exact continuous_radius.measurable.comp (measurable_fst.comp (measurable_pi_apply k))
  have h2 : Measurable fun y : State N => ∑ k, radiusSq (y k).2 :=
    Finset.measurable_sum _ fun k _ =>
      continuous_radiusSq.measurable.comp (measurable_snd.comp (measurable_pi_apply k))
  exact h1.inter (measurableSet_le h2 measurable_const)

/-- A speed is bounded by the total kinetic energy. -/
theorem radius_le_of_energy {u : Fin N → Space3} (hL : 0 ≤ L)
    (h : ∑ k, radiusSq (u k) ≤ L ^ 2) (k : Fin N) : radius (u k) ≤ L :=
  radius_le_of_sum hL h k

/-- Along a motion with the energy at most `L²/2` a sphere moves at most `L` per unit time. -/
private theorem radius_position_le (hf : IsEternalMotion ε x v) (hL : 0 ≤ L)
    (hE : ∑ k, radiusSq (v 0 k) ≤ L ^ 2) {s r : ℝ} (hsr : s ≤ r) (k : Fin N) :
    radius (x r k - x s k) ≤ L * (r - s) := by
  have hwin := hf.shift s
  have h := (hwin.isGlobalMotion (r - s)).radius_sub_le (i := k) (s := 0) (t := r - s) hL
    (fun q _ => by
      have h1 := hf.sum_radiusSq_velocity (s + q)
      exact (Finset.single_le_sum (f := fun k => radiusSq (v (s + q) k))
        (fun _ _ => radiusSq_nonneg _) (Finset.mem_univ k)).trans (h1.trans_le hE))
    le_rfl (sub_nonneg.2 hsr) le_rfl
  simpa only [add_sub_cancel, add_zero, sub_zero] using h

/-- A collision that is counted comes from a bounded initial state. -/
private theorem region_of_count_ne_zero (hL : 0 ≤ L) (hz : z ∈ regularSet ε N)
    (hE : E ⊆ boundedStates L) (h : collisionCount ε t i j E z ≠ 0) :
    z ∈ region ε (L * (1 + t)) := by
  obtain ⟨hsep, x, v, hf⟩ := exists_follows_of_mem hz
  have hex : ∃ s : ↥(contactTimes ε i j z ∩ Ioc 0 t), incomingState ε s z ∈ E := by
    by_contra hno
    refine h (tsum_eq_zero_iff.2 fun s => indicator_of_notMem (fun hs => hno ⟨s, hs⟩) _)
  obtain ⟨⟨s, hs, hs0, hst⟩, hmem⟩ := hex
  obtain ⟨u, hu⟩ := hf.motion.exists_incoming s
  rw [incomingState_eq hz hf hu] at hmem
  obtain ⟨hpos, hen⟩ := hE hmem
  -- the energy is that of the initial state
  have hen0 : ∑ k, radiusSq (v 0 k) ≤ L ^ 2 := by
    obtain ⟨q, hq⟩ := hu.exists
    rw [← hf.motion.sum_radiusSq_velocity q, hq.1]
    exact hen
  have hz0 : ∀ k, (x 0 k, v 0 k) = z k := fun k => congrFun hf.init k
  have ht0 : 0 ≤ t := hs0.le.trans hst
  have hL' : L ≤ L * (1 + t) := le_mul_of_one_le_right hL (le_add_of_nonneg_right ht0)
  refine ⟨hsep, fun k => ?_, ?_⟩
  · have h1 := radius_position_le hf.motion hL hen0 hs0.le k
    rw [sub_zero] at h1
    have h2 : radius (x 0 k) ≤ radius (x s k - x 0 k) + radius (x s k) := by
      have h3 := radius_add_le (-(x s k - x 0 k)) (x s k)
      rwa [radius_neg, neg_sub, sub_add_cancel] at h3
    have h4 : L * s ≤ L * t := mul_le_mul_of_nonneg_left hst hL
    have h5 : radius (x s k) ≤ L := hpos k
    rw [← congrArg Prod.fst (hz0 k)]
    linarith
  · have e : ∀ k, (z k).2 = v 0 k := fun k => (congrArg Prod.snd (hz0 k)).symm
    simp only [e]
    exact hen0.trans (pow_le_pow_left₀ hL hL' 2)

/-- Almost every bounded state can be followed by short enough steps. -/
private theorem ae_eventually_followable (hε : 0 < ε) (hL : 0 ≤ L) (ht : 0 < t) :
    ∀ᵐ z : State N, z ∈ region ε L → ∀ᶠ m in atTop, z ∈ followable ε t m := by
  obtain ⟨C, hC, hCle⟩ := exists_volume_nearTriples_le (N := N) hε (L * (1 + t))
  have h1 : Tendsto (fun m : ℕ => (m : ℝ) ^ 1 / 2 ^ m) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two
  have hsmall : ∀ᶠ m : ℕ in atTop, 2 * m * (t / 2 ^ m) ≤ 1 ∧ L ≤ m := by
    have h3 := h1.const_mul (2 * t)
    rw [mul_zero] at h3
    refine ((h3.eventually_le_const one_pos).mono fun m hm => le_of_eq_of_le ?_ hm).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop L)
    rw [pow_one]
    ring
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hsmall
  set s : ℕ → Set (State N) := fun m => if m₀ ≤ m then region ε L \ followable ε t m else ∅
    with hs
  have hsum : Summable fun m : ℕ => 4 * t ^ 2 * ((m : ℝ) ^ 2 / 2 ^ m) := by
    refine Summable.mul_left _ ?_
    have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 (r := 1 / 2)
      (by rw [Real.norm_eq_abs]; norm_num)
    refine h.congr fun m => ?_
    rw [one_div_pow, mul_one_div]
  have htsum : ∑' m, volume (s m) ≠ ∞ := by
    have hle : ∀ m, volume (s m)
        ≤ C * ENNReal.ofReal (4 * t ^ 2 * ((m : ℝ) ^ 2 / 2 ^ m)) := by
      intro m
      simp only [hs]
      split
      · rename_i hm
        exact volume_region_diff_le hε hL ht hCle m (hm₀ m hm).2 (hm₀ m hm).1
      · rw [measure_empty]
        exact zero_le
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsum]
    exact ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem htsum] with z hz hr
  filter_upwards [hz, eventually_ge_atTop m₀] with m hm hm0
  simp only [hs, ite_eq_left hm0] at hm
  by_contra hno
  exact hm ⟨hr, hno⟩

/-- The bounds of the steps, added up over `2 ^ m` steps of length `t / 2 ^ m`. -/
private noncomputable def stepSum (ε t L : ℝ) (i j : Fin N) (E : Set (State N)) (m : ℕ)
    (z : State N) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (2 ^ m), (goodSteps ε m (t / 2 ^ m) k).indicator
    (fun z => stepBound ε (t / 2 ^ m) L (2 * m * (t / 2 ^ m)) i j E
      ((stepFlow ε m (t / 2 ^ m))^[k] z)) z

private theorem measurable_stepBound (ε δ L h : ℝ) (i j : Fin N) (hEm : MeasurableSet E) :
    Measurable (stepBound ε δ L h i j E) :=
  ((measurable_freeHit ε δ i j (measurable_one.indicator hEm)).add
    (measurable_one.indicator (measurableSet_twoShells _ _ _))).add
    (measurable_one.indicator
      (((measurable_pi_apply i).sub (measurable_pi_apply j)) (measurableSet_grazing ε)))

private theorem measurable_stepSum (ε t L : ℝ) (i j : Fin N) (hEm : MeasurableSet E) (m : ℕ) :
    Measurable (stepSum ε t L i j E m) :=
  Finset.measurable_sum _ fun k _ =>
    ((measurable_stepBound ε _ _ _ i j hEm).comp
      ((measurable_stepFlow ε m _).iterate k)).indicator (measurableSet_goodSteps _ _ _ _)

/-- For small steps, the number of collisions is at most the sum of the bounds of the steps. -/
private theorem count_le_liminf_stepSum (hε : 0 < ε) (hij : i ≠ j) (hL : 0 ≤ L) (ht : 0 < t)
    (hE : E ⊆ boundedStates L) :
    ∀ᵐ z ∂volume.restrict (phaseSpace ε N), collisionCount ε t i j E z
      ≤ liminf (fun m => stepSum ε t (L * (1 + t) * (1 + t)) i j E m z) atTop := by
  classical
  set L' : ℝ := L * (1 + t) with hL'
  have hL'0 : 0 ≤ L' := mul_nonneg hL (add_nonneg zero_le_one ht.le)
  set L'' : ℝ := L' * (1 + t) with hL''
  set δ : ℕ → ℝ := fun m => t / 2 ^ m with hδ
  have hδ0 : ∀ m, 0 < δ m := fun m => div_pos ht (pow_pos two_pos m)
  set h : ℕ → ℝ := fun m => 2 * m * δ m with hh
  rw [ae_restrict_iff' (measurableSet_phaseSpace ε N)]
  filter_upwards [ae_mem_regularSet (N := N) hε,
    ae_eventually_followable (N := N) hε hL'0 ht] with z hreg hfol hD
  have hz := hreg hD
  by_cases h0 : collisionCount ε t i j E z = 0
  · rw [h0]
    exact zero_le
  have hr := region_of_count_ne_zero hL hz hE h0
  refine le_liminf_of_le (h := ?_)
  have h1 : Tendsto (fun m : ℕ => (m : ℝ) ^ 1 / 2 ^ m) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two
  have hsmall : ∀ᶠ m : ℕ in atTop, h m ≤ ε ∧ L' ≤ m := by
    have h3 := h1.const_mul (2 * t)
    rw [mul_zero] at h3
    refine ((h3.eventually_le_const hε).mono fun m hm => le_of_eq_of_le ?_ hm).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop L')
    simp only [hh, hδ]
    rw [pow_one]
    ring
  filter_upwards [hfol hr, hsmall] with m hm hsm
  have hsteps : ((2 ^ m : ℕ) : ℝ) * δ m = t := steps_time t m
  have e : collisionCount ε t i j E z = ∑ k ∈ Finset.range (2 ^ m),
      ∑' s : ↥(contactTimes ε i j z ∩ Ioc (k * δ m) ((k + 1 : ℕ) * δ m)),
        E.indicator (1 : State N → ℝ≥0∞) (incomingState ε s z) := by
    have := tsum_inter_Ioc_steps (contactTimes ε i j z)
      (fun s => E.indicator (1 : State N → ℝ≥0∞) (incomingState ε s z)) (hδ0 m).le (2 ^ m)
    rwa [hsteps] at this
  rw [e]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hgood : z ∈ goodSteps ε m (δ m) (k + 1) := fun l hl => hm l (by omega)
  rw [indicator_of_mem (show z ∈ goodSteps ε m (δ m) k from
    fun l hl => hgood l (hl.trans k.lt_succ_self))]
  obtain ⟨-, x, v, hfz⟩ := exists_follows_of_mem hz
  obtain ⟨hw, -⟩ := state_at_contact hε (hδ0 m) hz hfz hgood
  refine tsum_step_le hε hij (hδ0 m) hz hgood le_rfl hsm.1 fun l => ?_
  -- the bounds for the state after `k` steps
  have hz0 : ∀ k, (x 0 k, v 0 k) = z k := fun k => congrFun hfz.init k
  have hen0 : ∑ k, radiusSq (v 0 k) ≤ L' ^ 2 := by
    have e : ∀ k, v 0 k = (z k).2 := fun k => congrArg Prod.snd (hz0 k)
    simp only [e]
    exact hr.2.2
  have hkδ : (0 : ℝ) ≤ k * δ m := mul_nonneg k.cast_nonneg (hδ0 m).le
  have hkt : (k : ℝ) * δ m ≤ t :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk.le) (hδ0 m).le).trans_eq hsteps
  have hL2 : L' ≤ L'' := le_mul_of_one_le_right hL'0 (le_add_of_nonneg_right ht.le)
  rw [hw]
  constructor
  · change radius (x (k * δ m) l) ≤ L''
    have h1 := radius_position_le hfz.motion hL'0 hen0 hkδ l
    rw [sub_zero] at h1
    have h2 : radius (x (k * δ m) l) ≤ radius (x (k * δ m) l - x 0 l) + radius (x 0 l) := by
      have h3 := radius_add_le (x (k * δ m) l - x 0 l) (x 0 l)
      rwa [sub_add_cancel] at h3
    have h4 : radius (x 0 l) ≤ L' := by
      have e : x 0 l = (z l).1 := congrArg Prod.fst (hz0 l)
      rw [e]
      exact hr.2.1 l
    have h5 := mul_le_mul_of_nonneg_left hkt hL'0
    linarith
  · change radius (v (k * δ m) l) ≤ L''
    refine le_trans (radius_le_of_energy hL'0 ?_ l) hL2
    rw [hfz.motion.sum_radiusSq_velocity]
    exact hen0

/-- The integral of the sum of the bounds of the steps is the flux up to a term that vanishes
with the step length. -/
private theorem lintegral_stepSum_le (hε : 0 < ε) (hij : i ≠ j) (ht : 0 < t)
    (hEm : MeasurableSet E) (L : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ m : ℕ in atTop, ∫⁻ z in phaseSpace ε N, stepSum ε t L i j E m z
      ≤ ENNReal.ofReal t * contactMeasureAll ε i j E
        + C * ENNReal.ofReal (4 * t ^ 2 * ((m : ℝ) ^ 2 / 2 ^ m)) := by
  set δ : ℕ → ℝ := fun m => t / 2 ^ m with hδ
  have hδ0 : ∀ m, 0 < δ m := fun m => div_pos ht (pow_pos two_pos m)
  set h : ℕ → ℝ := fun m => 2 * m * δ m with hh
  set B : ℕ → State N → ℝ≥0∞ := fun m => stepBound ε (δ m) L (h m) i j E with hB
  have hg : Measurable (E.indicator (1 : State N → ℝ≥0∞)) := measurable_one.indicator hEm
  have hGm : MeasurableSet (grazingPair (N := N) ε i j) :=
    ((measurable_pi_apply i).sub (measurable_pi_apply j)) (measurableSet_grazing ε)
  have hBm : ∀ m, Measurable (B m) := fun m => measurable_stepBound ε _ _ _ i j hEm
  obtain ⟨C, hC, hCle⟩ := exists_volume_twoShells_le (N := N) hε L
  set μ := contactMeasureAll ε i j E with hμ
  refine ⟨C, hC, ?_⟩
  have h1 : Tendsto (fun m : ℕ => (m : ℝ) ^ 1 / 2 ^ m) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two
  have h3 := h1.const_mul (2 * t)
  rw [mul_zero] at h3
  have hsmall : ∀ᶠ m : ℕ in atTop, h m ≤ min (ε / 2) (1 / 2) := by
    refine (h3.eventually_le_const (lt_min (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun m hm => le_of_eq_of_le ?_ hm
    simp only [hh, hδ]
    rw [pow_one]
    ring
  filter_upwards [hsmall] with m hm
  have hh0 : 0 ≤ h m := by
    have := (hδ0 m).le
    simp only [hh]
    positivity
  have hB1 : ∫⁻ w, B m w ≤ ENNReal.ofReal (δ m) * μ + C * ENNReal.ofReal (h m) ^ 2 := by
    have h1 : ∫⁻ w, freeHit ε (δ m) i j (E.indicator 1) w = ENNReal.ofReal (δ m) * μ := by
      rw [lintegral_freeHit hε hij.symm hg, lintegral_indicator_one hEm]
    simp only [hB, stepBound]
    rw [lintegral_add_right _ (measurable_one.indicator hGm), lintegral_add_left
      (measurable_freeHit ε (δ m) i j hg), lintegral_indicator_one hGm,
      lintegral_indicator_one (measurableSet_twoShells _ _ _), h1,
      volume_grazingPair hε hij.symm, add_zero]
    exact add_le_add_right
      (hCle _ hh0 (hm.trans (min_le_left _ _)) (hm.trans (min_le_right _ _))) _
  have hstep : ∀ k, ∫⁻ z in phaseSpace ε N, (goodSteps ε m (δ m) k).indicator
      (fun z => B m ((stepFlow ε m (δ m))^[k] z)) z ≤ ∫⁻ w, B m w := by
    intro k
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [lintegral_indicator (measurableSet_goodSteps _ _ _ _),
      ← lintegral_map (hBm m) ((measurable_stepFlow ε m (δ m)).iterate k)]
    refine lintegral_mono' (Measure.le_iff.2 fun S hS => ?_) le_rfl
    rw [Measure.map_apply ((measurable_stepFlow ε m (δ m)).iterate k) hS,
      Measure.restrict_apply ((measurable_stepFlow ε m (δ m)).iterate k hS), inter_comm]
    exact volume_goodSteps_inter_preimage_le hε m.cast_nonneg (hδ0 m) k hS
  unfold stepSum
  rw [lintegral_finsetSum _ fun k _ => ?_]
  swap
  · exact ((hBm m).comp ((measurable_stepFlow ε m (δ m)).iterate k)).indicator
      (measurableSet_goodSteps _ _ _ _)
  refine (Finset.sum_le_sum fun k _ => (hstep k).trans hB1).trans_eq ?_
  have hsteps : ((2 ^ m : ℕ) : ℝ) * δ m = t := steps_time t m
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add]
  congr 1
  · rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hsteps]
  · rw [← ENNReal.ofReal_pow hh0, mul_left_comm, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 2
    simp only [hh, hδ]
    push_cast
    field_simp
    ring

/-- **The upper bound** for the number of collisions. -/
theorem lintegral_count_le (hε : 0 < ε) (hij : i ≠ j) (hL : 0 ≤ L) (ht : 0 < t)
    (hEm : MeasurableSet E) (hE : E ⊆ boundedStates L) :
    ∫⁻ z in phaseSpace ε N, collisionCount ε t i j E z
      ≤ ENNReal.ofReal t * contactMeasureAll ε i j E := by
  obtain ⟨C, hC, hint⟩ := lintegral_stepSum_le hε hij ht hEm (L * (1 + t) * (1 + t))
  have hFm := measurable_stepSum ε t (L * (1 + t) * (1 + t)) i j hEm
  set μ := contactMeasureAll ε i j E with hμ
  have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal t * μ
      + C * ENNReal.ofReal (4 * t ^ 2 * ((m : ℝ) ^ 2 / 2 ^ m))) atTop
      (𝓝 (ENNReal.ofReal t * μ)) := by
    have h2 : Tendsto (fun m : ℕ => (m : ℝ) ^ 2 / 2 ^ m) atTop (𝓝 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two
    have h3 := ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_ofReal (h2.const_mul (4 * t ^ 2))) (Or.inr hC)
    rw [mul_zero, ENNReal.ofReal_zero, mul_zero] at h3
    have h4 := h3.const_add (ENNReal.ofReal t * μ)
    rwa [add_zero] at h4
  refine (lintegral_mono_ae (count_le_liminf_stepSum hε hij hL ht hE)).trans
    ((lintegral_liminf_le hFm).trans ?_)
  exact (liminf_le_liminf hint).trans_eq hlim.liminf_eq

/-! ## The lower bound -/

/-- If no other pair is close, the step of the motion in separate pairs is followed, and the
collision of `i` and `j` that free flight predicts happens. -/
private theorem contact_of_isolated (hε : 0 < ε) (hij : i ≠ j) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hz : z ∈ phaseSpace ε N → z ∈ regularSet ε N)
    (hsepij : ε ^ 2 < radiusSq ((z i).1 - (z j).1))
    (hnear : radius ((z i).1 - (z j).1) ≤ ε + 2 * L * δ)
    (hfar : ∀ a b, a ≠ b → ¬(a = i ∧ b = j ∨ a = j ∧ b = i) →
      ε + 2 * L * δ < radius ((z a).1 - (z b).1))
    (hen' : ∑ k, radiusSq (z k).2 ≤ L ^ 2)
    (hhit : Hits ε ((z i).1 - (z j).1) ((z i).2 - (z j).2)) {τ : ℝ}
    (hτ : τ = hitTime ε ((z i).1 - (z j).1) ((z i).2 - (z j).2)) (hτ0 : 0 < τ) (hτδ' : τ ≤ δ) :
    z ∈ phaseSpace ε N ∧ τ ∈ contactTimes ε i j z ∩ Ioc 0 δ
      ∧ incomingState ε τ z = freeFlight τ z := by
  have hsym : ∀ p q : Fin N, radiusSq ((z q).1 - (z p).1) = radiusSq ((z p).1 - (z q).1) :=
    fun p q => by
      rw [← neg_sub, radiusSq_eq_dotProduct_self, neg_dotProduct_neg,
        ← radiusSq_eq_dotProduct_self]
  have hsymr : ∀ p q : Fin N, radius ((z q).1 - (z p).1) = radius ((z p).1 - (z q).1) :=
    fun p q => by rw [radius, radius, hsym]
  have h2Lδ : 0 ≤ 2 * L * δ := by positivity
  have hsep : z ∈ separated ε N := by
    intro a b hab
    by_cases hp : a = i ∧ b = j ∨ a = j ∧ b = i
    · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsepij
      · rwa [hsym]
    · rw [← radius_sq]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_add_of_nonneg_right h2Lδ) (hfar a b hab hp))
        hε.le two_ne_zero
  have hclose : ∀ a b, closePairs ε L δ z a b = true ↔ a = i ∧ b = j ∨ a = j ∧ b = i := by
    intro a b
    have hij' : closePairs ε L δ z i j = true := by
      refine closePairs_eq_true.2 ⟨hij, ?_⟩
      rw [← radius_sq]
      exact pow_le_pow_left₀ (radius_nonneg _) hnear 2
    have hji' : closePairs ε L δ z j i = true := by
      refine closePairs_eq_true.2 ⟨hij.symm, ?_⟩
      rw [hsym, ← radius_sq]
      exact pow_le_pow_left₀ (radius_nonneg _) hnear 2
    constructor
    · intro h
      obtain ⟨hab, hle⟩ := closePairs_eq_true.1 h
      by_contra hp
      refine (hfar a b hab hp).not_ge (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_)
      rwa [radius_sq]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [hij', hji']
  have hG : IsMatching (closePairs ε L δ z) := by
    refine ⟨fun a b h => ?_, fun a => ?_, fun a b c h h' => ?_⟩
    · rw [hclose] at h ⊢
      exact h.symm.imp (fun h => ⟨h.2, h.1⟩) fun h => ⟨h.2, h.1⟩
    · refine Bool.eq_false_iff.2 fun h => ?_
      exact (closePairs_eq_true.1 h).1 rfl
    · rw [hclose] at h h'
      rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases h' with ⟨e3, e4⟩ | ⟨e3, e4⟩
      · rw [e2, e4]
      · exact absurd (e1.symm.trans e3) hij
      · exact absurd (e3.symm.trans e1) hij
      · rw [e2, e4]
  have hpre : z ∈ preStep ε L δ := ⟨hsep, hen', hG⟩
  have hD : z ∈ phaseSpace ε N := separated_subset_phaseSpace hsep
  have hreg := hz hD
  obtain ⟨-, x, v, hf⟩ := exists_follows_of_mem hreg
  obtain ⟨hm', hbin', -⟩ := isHardSphereMotion_step hε hL hpre
  set G := closePairs ε L δ z with hGdef
  have hz0 : ∀ k, (x 0 k, v 0 k) = z k := fun k => congrFun hf.init k
  have hw0 : matchedFlow ε G 0 z = z := matchedFlow_zero (admissible_of_separated hsep)
  have huniq : ∀ r ∈ Icc (0 : ℝ) δ, x r = (fun l => (matchedFlow ε G r z l).1)
      ∧ v r = fun l => (matchedFlow ε G r z l).2 := by
    intro r hr
    exact hm'.unique (hf.motion.isGlobalMotion δ) hε hbin'
      (funext fun l => by
        rw [hw0]
        exact congrArg Prod.fst (hz0 l))
      (funext fun l => by
        rw [hw0]
        exact congrArg Prod.snd (hz0 l)) hr
  have hfree := matched_free (ε := ε) (i := i) (j := j) (w := z) hG
    (fun a b h => (hclose a b).1 h) (r := τ) fun _ => hτ.le
  have hxτ : x τ = fun l => (matchedFlow ε G τ z l).1 := (huniq τ ⟨hτ0.le, hτδ'⟩).1
  have hin : IsIncomingVelocity x v τ (matchedIn ε G τ z) := by
    have hbefore : ∀ᶠ q in 𝓝[<] τ, ∀ l, (matchedFlow ε G q z l).2 = matchedIn ε G τ z l
        ∧ (matchedFlow ε G q z l).1
          = (matchedFlow ε G τ z l).1 + (q - τ) • matchedIn ε G τ z l :=
      eventually_all.2 fun l => matchedFlow_before ε G τ z l
    refine (hbefore.and (Ioo_mem_nhdsLT hτ0)).mono fun q hq => ?_
    have hqm := huniq q ⟨hq.2.1.le, hq.2.2.le.trans hτδ'⟩
    rw [hqm.1, hqm.2, hxτ]
    exact ⟨funext fun l => (hq.1 l).1, funext fun l => (hq.1 l).2⟩
  have hstate : incomingState ε τ z = freeFlight τ z := by
    rw [incomingState_eq hreg hf hin, hxτ, hfree]
  have htime : τ ∈ contactTimes ε i j z ∩ Ioc 0 δ := by
    refine ⟨(mem_contactTimes_iff hreg hf).2 ⟨hij, ?_⟩, hτ0, hτδ'⟩
    have e : x τ i - x τ j = (z i).1 - (z j).1 + τ • ((z i).2 - (z j).2) := by
      have h1 := congrArg (fun S : State N => (S i).1 - (S j).1) hfree
      simp only [stateOf, freeFlight, drift] at h1
      rw [hxτ]
      refine h1.trans ?_
      module
    rw [e, radiusSq_eq_dotProduct_self, hτ, hhit.dotProduct_self_hitTime]
  exact ⟨hD, htime, hstate⟩

/-- A collision that the flux of free flight counts happens. -/
theorem freeHit_le_count (hε : 0 < ε) (hij : i ≠ j) (hL : 0 ≤ L)
    (hE : E ⊆ boundedStates L ∩ phaseSpace ε N) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hh : 2 * L * δ ≤ ε) (hz : z ∈ phaseSpace ε N → z ∈ regularSet ε N) :
    freeHit ε δ i j (E.indicator 1) z
      ≤ (phaseSpace ε N).indicator (collisionCount ε δ i j E) z
        + (twoShells ε (2 * L) (2 * L * δ)).indicator 1 z := by
  classical
  unfold freeHit
  split
  swap
  · exact zero_le
  rename_i hmeet
  set τ := hitTime ε ((z i).1 - (z j).1) ((z i).2 - (z j).2) with hτ
  set y := freeFlight τ z with hy
  by_cases hmem : y ∈ E
  swap
  · rw [indicator_of_notMem hmem]
    exact zero_le
  rw [indicator_of_mem hmem, Pi.one_apply]
  obtain ⟨⟨hpos, hen⟩, hyps⟩ := hE hmem
  obtain ⟨hshadow, hτδ⟩ := hmeet
  have hτδ' : τ ≤ δ := hτδ
  have hhit : Hits ε ((z i).1 - (z j).1) ((z i).2 - (z j).2) :=
    ⟨hshadow.2.1, hshadow.2.2.le⟩
  have hτ0 : 0 < τ := by
    refine hhit.hitTime_pos (admissible_of_lt ?_)
    exact hshadow.1
  have hen' : ∑ k, radiusSq (z k).2 ≤ L ^ 2 := hen
  have hspeed : ∀ k, radius (z k).2 ≤ L := radius_le_of_energy hL hen'
  -- positions
  have hmove : ∀ k, radius ((y k).1 - (z k).1) ≤ L * δ := by
    intro k
    have e : (y k).1 - (z k).1 = τ • (z k).2 := by
      simp only [hy, freeFlight, drift, add_sub_cancel_left]
    rw [e, radius_smul, abs_of_pos hτ0, mul_comm]
    exact mul_le_mul (hspeed k) hτδ' hτ0.le hL
  have hposz : ∀ k, radius (z k).1 ≤ 2 * L := by
    intro k
    have h1 := radius_add_le (-((y k).1 - (z k).1)) (y k).1
    rw [radius_neg, neg_sub, sub_add_cancel] at h1
    have h2 := hmove k
    have h3 := hpos k
    have h4 : L * δ ≤ L := mul_le_of_le_one_right hL hδ1
    linarith
  -- distances change by at most `2 L δ`
  have hdist : ∀ p q, p ≠ q → ε - 2 * L * δ ≤ radius ((z p).1 - (z q).1) := by
    intro p q hpq
    have h1 : ε ≤ radius ((y p).1 - (y q).1) := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (radius_nonneg _) ?_
      rw [radius_sq]
      exact hyps p q hpq
    have e : (y p).1 - (y q).1
        = ((z p).1 - (z q).1) + ((y p).1 - (z p).1) + -((y q).1 - (z q).1) := by abel
    have h2 : radius ((y p).1 - (y q).1) ≤ radius ((z p).1 - (z q).1)
        + radius ((y p).1 - (z p).1) + radius ((y q).1 - (z q).1) := by
      rw [e]
      refine (radius_add_le _ _).trans ?_
      rw [radius_neg]
      exact add_le_add_left (radius_add_le _ _) _
    have h3 := hmove p
    have h4 := hmove q
    linarith
  have hshell : ∀ p q, p ≠ q → radius ((z p).1 - (z q).1) ≤ ε + 2 * L * δ →
      (z p).1 - (z q).1 ∈ shell (ε - 2 * L * δ) (2 * (2 * L * δ)) := by
    intro p q hpq hle
    refine ⟨?_, ?_⟩
    · rw [← radius_sq]
      exact pow_le_pow_left₀ (sub_nonneg.2 hh) (hdist p q hpq) 2
    · have e : ε - 2 * L * δ + 2 * (2 * L * δ) = ε + 2 * L * δ := by ring
      rw [e, ← radius_sq]
      exact pow_le_pow_left₀ (radius_nonneg _) hle 2
  -- the spheres `i` and `j` are close
  have hnear : radius ((z i).1 - (z j).1) ≤ ε + 2 * L * δ := by
    have e : (z i).1 - (z j).1
        = ((y i).1 - (y j).1) + -((y i).1 - (z i).1) + ((y j).1 - (z j).1) := by abel
    have hc : radius ((y i).1 - (y j).1) = ε := by
      have e1 : (y i).1 - (y j).1
          = (z i).1 - (z j).1 + τ • ((z i).2 - (z j).2) := by
        simp only [hy, freeFlight, drift]
        module
      rw [radius, radiusSq_eq_dotProduct_self, e1, hhit.dotProduct_self_hitTime,
        Real.sqrt_sq hε.le]
    have h1 : radius ((z i).1 - (z j).1) ≤ radius ((y i).1 - (y j).1)
        + radius ((y i).1 - (z i).1) + radius ((y j).1 - (z j).1) := by
      rw [e]
      refine (radius_add_le _ _).trans (add_le_add_left ?_ _)
      exact (radius_add_le _ _).trans_eq (by rw [radius_neg])
    have h2 := hmove i
    have h3 := hmove j
    linarith
  have hsepij : ε ^ 2 < radiusSq ((z i).1 - (z j).1) := by
    rw [radiusSq_eq_dotProduct_self]
    exact hshadow.1
  have hsym : ∀ p q : Fin N, radiusSq ((z q).1 - (z p).1) = radiusSq ((z p).1 - (z q).1) :=
    fun p q => by
      rw [← neg_sub, radiusSq_eq_dotProduct_self, neg_dotProduct_neg,
        ← radiusSq_eq_dotProduct_self]
  by_cases hbad : ∃ a b, a ≠ b ∧ ¬(a = i ∧ b = j ∨ a = j ∧ b = i)
      ∧ radius ((z a).1 - (z b).1) ≤ ε + 2 * L * δ
  · obtain ⟨a, b, hab, hne, hle⟩ := hbad
    have hmem' : z ∈ twoShells ε (2 * L) (2 * L * δ) := by
      refine ⟨fun k => ⟨hposz k, (hspeed k).trans (by linarith)⟩, ?_⟩
      refine exists_of_other_pair (P := fun p q =>
        (z p).1 - (z q).1 ∈ shell (ε - 2 * L * δ) (2 * (2 * L * δ))) (fun p q h => ?_) hij hab
        (hshell i j hij hnear) (hshell a b hab hle) hne
      exact ⟨(hsym p q).symm ▸ h.1, (hsym p q).symm ▸ h.2⟩
    rw [indicator_of_mem hmem']
    exact le_add_left le_rfl
  -- otherwise the motion follows the step, and the collision happens
  have hfar : ∀ a b, a ≠ b → ¬(a = i ∧ b = j ∨ a = j ∧ b = i) →
      ε + 2 * L * δ < radius ((z a).1 - (z b).1) := fun a b hab hne =>
    not_le.1 fun hle => hbad ⟨a, b, hab, hne, hle⟩
  obtain ⟨hD, htime, hstate⟩ := contact_of_isolated hε hij hL hδ hz hsepij hnear hfar hen' hhit
    hτ hτ0 hτδ'
  refine le_add_right ?_
  rw [indicator_of_mem hD]
  have hle := le_tsum (fun s : ↥(contactTimes ε i j z ∩ Ioc 0 δ) =>
    E.indicator (1 : State N → ℝ≥0∞) (incomingState ε s z)) ⟨τ, htime⟩
  rw [collisionCount]
  refine le_trans (le_of_eq ?_) hle
  change 1 = E.indicator 1 (incomingState ε τ z)
  rw [hstate, indicator_of_mem hmem, Pi.one_apply]

end PhysicsMath.StatisticalMechanics.HardSpheres
