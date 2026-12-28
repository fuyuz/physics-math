module

public import Mathlib.Analysis.SpecificLimits.Normed
public import PhysicsMath.StatisticalMechanics.HardSpheres.ShortTime

/-!
# Alexander's theorem

For Lebesgue-almost every initial state the motion of `N` hard spheres is defined for all times,
it is unique, all its collisions are between two spheres, and there are finitely many of them in
every bounded time interval. The motion is not defined for all states: three spheres can meet at
once, and the postulates then do not determine what happens.

## Physical assumptions
Those of `Postulates.lean` (`IsHardSphereMotion`).

## Main definitions
- `IsGlobalMotion ε x v`: a motion for all times `t ≥ 0`
- `IsEternalMotion ε x v`: a motion for all times `t ∈ ℝ`
- `reversed z`: the state with the velocities reversed

## Main results
- `ae_exists_followable`: almost every state can be followed by short steps
- `ae_exists_isGlobalMotion`: **Alexander's theorem** for `t ≥ 0`
- `ae_exists_isEternalMotion`: the same for all `t ∈ ℝ`

## References
- R. K. Alexander, *Time evolution for infinitely many hard spheres*, Commun. Math. Phys. **49**
  (1976) 217
- C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*, Springer,
  1994
- I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, arXiv:1208.5753
-/

@[expose] public section

open MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology ENNReal

namespace PhysicsMath.StatisticalMechanics.HardSpheres

variable {N n m : ℕ} {ε T t : ℝ} {z : State N} {x v x' v' : ℝ → Fin N → Space3}

/-- A motion for all times `t ≥ 0`. -/
def IsGlobalMotion (ε : ℝ) (x v : ℝ → Fin N → Space3) : Prop :=
  ∀ T, IsHardSphereMotion ε T x v

/-- A motion for all times: after every shift of the clock it is a motion. -/
def IsEternalMotion (ε : ℝ) (x v : ℝ → Fin N → Space3) : Prop :=
  ∀ a T, IsHardSphereMotion ε T (fun t => x (a + t)) (fun t => v (a + t))

/-- Only the values during `[0, T]` matter. -/
theorem IsHardSphereMotion.congr (h : IsHardSphereMotion ε T x v) (hx : EqOn x' x (Icc 0 T))
    (hv : EqOn v' v (Icc 0 T)) : IsHardSphereMotion ε T x' v' := by
  have hbefore : ∀ t ∈ Ioc 0 T, ∀ᶠ s in 𝓝[<] t, x' s = x s ∧ v' s = v s := by
    intro t ht
    refine mem_of_superset (Ioo_mem_nhdsLT ht.1) fun s hs => ?_
    have h' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    exact ⟨hx h', hv h'⟩
  have hin : ∀ t ∈ Ioc 0 T, ∀ w, IsIncomingVelocity x' v' t w → IsIncomingVelocity x v t w := by
    intro t ht w hw
    refine (hw.and (hbefore t ht)).mono fun s hs => ?_
    rw [← hs.2.1, ← hs.2.2, ← hx (Ioc_subset_Icc_self ht)]
    exact hs.1
  have hx1 : ∀ t ∈ Ioc 0 T, x' t = x t := fun t ht => hx (Ioc_subset_Icc_self ht)
  have hv1 : ∀ t ∈ Ioc 0 T, v' t = v t := fun t ht => hv (Ioc_subset_Icc_self ht)
  refine ⟨h.continuousOn.congr hx, fun t ht i j hij => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht w hw i hi => ?_, fun t ht w hw i j hc => ?_, fun t ht w hw i j hc => ?_,
    fun t ht w hw => ?_, fun t ht w hw => ?_, fun t ht i j hc => ?_⟩
  · rw [hx ht]
    exact h.outside t ht i j hij
  · have ht' := Ico_subset_Icc_self ht
    have hlt : ∀ᶠ s in 𝓝[≥] t, s ∈ Ico t T := Ico_mem_nhdsGE ht.2
    refine ((h.free_after t ht).and hlt).mono fun s hs => ?_
    have h' : s ∈ Icc 0 T := ⟨ht.1.trans hs.2.1, hs.2.2.le⟩
    rw [hx h', hv h', hx ht', hv ht']
    exact hs.1
  · obtain ⟨w, hw⟩ := h.free_before t ht
    refine ⟨w, (hw.and (hbefore t ht)).mono fun s hs => ?_⟩
    rw [hs.2.1, hs.2.2, hx1 t ht]
    exact hs.1
  · rw [hx1 t ht] at hi
    rw [hv1 t ht]
    exact h.velocity_of_no_contact t ht w (hin t ht w hw) i hi
  · rw [hx1 t ht] at hc ⊢
    rw [hv1 t ht]
    exact h.momentum_transfer t ht w (hin t ht w hw) i j hc
  · rw [hx1 t ht] at hc
    rw [hv1 t ht]
    exact h.pair_energy t ht w (hin t ht w hw) i j hc
  · rw [hv1 t ht]
    exact h.momentum t ht w (hin t ht w hw)
  · rw [hv1 t ht]
    exact h.energy t ht w (hin t ht w hw)
  · rw [hx1 t ht] at hc ⊢
    rw [hv1 t ht]
    exact h.leaves t ht i j hc

theorem IsEternalMotion.isGlobalMotion (h : IsEternalMotion ε x v) : IsGlobalMotion ε x v := by
  intro T
  simpa only [zero_add] using h 0 T

/-! ## Almost every state can be followed by short steps -/

/-- The states from which `2^m` steps with the speed bound `m` cover the time `T`. -/
noncomputable def followable (ε T : ℝ) (m : ℕ) : Set (State N) :=
  goodSteps ε m (T / 2 ^ m) (2 ^ m)

theorem measurableSet_followable (ε T : ℝ) (m : ℕ) : MeasurableSet (followable (N := N) ε T m) :=
  measurableSet_goodSteps _ _ _ _

theorem steps_time (T : ℝ) (m : ℕ) : ((2 ^ m : ℕ) : ℝ) * (T / 2 ^ m) = T := by
  push_cast
  rw [mul_div_cancel₀]
  positivity

/-- The motion from a followable state, during the time `T`. -/
theorem exists_motion_of_followable (hε : 0 < ε) (hT : 0 < T) (hz : z ∈ separated ε N)
    (hm : z ∈ followable ε T m) :
    ∃ x v : ℝ → Fin N → Space3, IsHardSphereMotion ε T x v
      ∧ (∀ i, (x 0 i, v 0 i) = z i)
      ∧ (∀ i, (x T i, v T i) = (stepFlow ε m (T / 2 ^ m))^[2 ^ m] z i)
      ∧ (stepFlow ε m (T / 2 ^ m))^[2 ^ m] z ∈ separated ε N
      ∧ (∀ t ∈ Icc (0 : ℝ) T, HasBinaryContacts ε (x t))
      ∧ {t ∈ Icc (0 : ℝ) T | ∃ i j, InContact ε (x t) i j}.Finite := by
  have h := exists_motion_of_goodSteps hε m.cast_nonneg (div_pos hT (pow_pos two_pos m)) hz hm
  rwa [steps_time] at h

/-- The states with separated spheres, positions and kinetic energy bounded by `L`. -/
private def region (ε L : ℝ) : Set (State N) :=
  {z | z ∈ separated ε N ∧ (∀ i, radius (z i).1 ≤ L) ∧ ∑ i, radiusSq (z i).2 ≤ L ^ 2}

private theorem radius_le_of_sum {u : Fin N → Space3} {L : ℝ} (hL : 0 ≤ L)
    (h : ∑ i, radiusSq (u i) ≤ L ^ 2) (i : Fin N) : radius (u i) ≤ L := by
  refine le_of_pow_le_pow_left₀ two_ne_zero hL ?_
  rw [radius_sq]
  exact (Finset.single_le_sum (f := fun i => radiusSq (u i)) (fun _ _ => radiusSq_nonneg _)
    (Finset.mem_univ i)).trans h

/-- The states of the region that cannot be followed have a small volume. -/
private theorem volume_region_diff_le (hε : 0 < ε) {L : ℝ} (hL : 0 ≤ L) (hT : 0 < T) {C : ℝ≥0∞}
    (hC : ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
      volume (nearTriples (N := N) ε (L * (1 + T)) h) ≤ C * ENNReal.ofReal h ^ 2)
    (m : ℕ) (hm : L ≤ m) (hsmall : 2 * m * (T / 2 ^ m) ≤ 1) :
    volume (region (N := N) ε L \ followable ε T m)
      ≤ C * ENNReal.ofReal (4 * T ^ 2 * (m ^ 2 / 2 ^ m)) := by
  set δ : ℝ := T / 2 ^ m with hδ
  have hδ0 : 0 < δ := div_pos hT (pow_pos two_pos m)
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  set h : ℝ := 2 * m * δ with hh
  have hh0 : 0 ≤ h := mul_nonneg (mul_nonneg two_pos.le hm0) hδ0.le
  set bad : Set (State N) := nearTriples ε (L * (1 + T)) h
    ∪ (preStep ε m δ \ goodStep ε m δ) with hbad
  have hbadm : MeasurableSet (preStep (N := N) ε m δ \ goodStep ε m δ) :=
    (measurableSet_preStep _ _ _).diff (measurableSet_goodStep _ _ _)
  have hnear : MeasurableSet (nearTriples (N := N) ε (L * (1 + T)) h) := by
    have hr : ∀ a b : Fin N, Measurable fun z : State N => radiusSq ((z a).1 - (z b).1) :=
      measurable_radiusSq_sub
    have h1 : MeasurableSet {z : State N | ∀ i, radius (z i).1 ≤ L * (1 + T)
        ∧ radius (z i).2 ≤ L * (1 + T)} := by
      rw [ofPred_forall]
      refine .iInter fun i => ?_
      have hr1 : Measurable fun z : State N => radius (z i).1 :=
        continuous_radius.measurable.comp (measurable_fst.comp (measurable_pi_apply i))
      have hr2 : Measurable fun z : State N => radius (z i).2 :=
        continuous_radius.measurable.comp (measurable_snd.comp (measurable_pi_apply i))
      exact (measurableSet_le hr1 measurable_const).inter (measurableSet_le hr2 measurable_const)
    have h2 : MeasurableSet {z : State N | ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k
        ∧ radiusSq ((z i).1 - (z j).1) ≤ (ε + h) ^ 2
        ∧ radiusSq ((z i).1 - (z k).1) ≤ (ε + h) ^ 2} := by
      simp only [ofPred_exists]
      refine .iUnion fun i => .iUnion fun j => .iUnion fun k => ?_
      exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        ((MeasurableSet.const _).inter ((measurableSet_le (hr i j) measurable_const).inter
          (measurableSet_le (hr i k) measurable_const))))
    exact h1.inter ((measurableSet_phaseSpace ε N).inter h2)
  have hbm : MeasurableSet bad := hnear.union hbadm
  have hsub : region ε L \ followable ε T m
      ⊆ ⋃ k ∈ Finset.range (2 ^ m), goodSteps ε m δ k ∩ (stepFlow ε m δ)^[k] ⁻¹' bad := by
    rintro z ⟨⟨hz, hpos, hE⟩, hnf⟩
    have hex : ∃ k, k < 2 ^ m ∧ (stepFlow ε m δ)^[k] z ∉ goodStep ε m δ := by
      by_contra hcon
      refine hnf fun k hk => ?_
      by_contra h'
      exact hcon ⟨k, hk, h'⟩
    classical
    set k := Nat.find hex with hk
    obtain ⟨hklt, hkbad⟩ := Nat.find_spec hex
    rw [← hk] at hklt hkbad
    have hprev : z ∈ goodSteps ε m δ k := by
      intro l hl
      by_contra h'
      exact Nat.find_min hex (hk ▸ hl) ⟨hl.trans hklt, h'⟩
    refine mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hklt, hprev, ?_⟩
    obtain ⟨x, v, hmot, h0, hend, hsep, -, -⟩ :=
      exists_motion_of_goodSteps hε hm0 hδ0 hz hprev
    set w := (stepFlow ε m δ)^[k] z with hw
    have hkδ : 0 ≤ (k : ℝ) * δ := mul_nonneg k.cast_nonneg hδ0.le
    have hkT : (k : ℝ) * δ ≤ T := by
      rw [← steps_time T m, ← hδ]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hklt.le) hδ0.le
    have hx0 : ∀ i, x 0 i = (z i).1 := fun i => congrArg Prod.fst (h0 i)
    have hv0 : ∀ i, v 0 i = (z i).2 := fun i => congrArg Prod.snd (h0 i)
    have hwx : ∀ i, x (k * δ) i = (w i).1 := fun i => congrArg Prod.fst (hend i)
    have hwv : ∀ i, v (k * δ) i = (w i).2 := fun i => congrArg Prod.snd (hend i)
    have hEw : ∑ i, radiusSq (w i).2 ≤ L ^ 2 := by
      have := hmot.sum_radiusSq_velocity (t := k * δ) ⟨hkδ, le_rfl⟩
      simp only [hwv, hv0] at this
      exact this.trans_le hE
    have hv : ∀ i, ∀ r ∈ Ico 0 ((k : ℝ) * δ), radiusSq (v r i) ≤ L ^ 2 := by
      intro i r hr
      have h1 := hmot.sum_radiusSq_velocity (t := r) (Ico_subset_Icc_self hr)
      simp only [hv0] at h1
      exact (Finset.single_le_sum (f := fun i => radiusSq (v r i))
        (fun _ _ => radiusSq_nonneg _) (Finset.mem_univ i)).trans (h1.trans_le hE)
    have hposw : ∀ i, radius (w i).1 ≤ L * (1 + T) := by
      intro i
      have h1 := hmot.radius_sub_le (i := i) (s := 0) (t := k * δ) hL (hv i) le_rfl hkδ le_rfl
      rw [sub_zero, hwx, hx0] at h1
      have h2 : radius (w i).1 ≤ radius ((w i).1 - (z i).1) + radius (z i).1 := by
        have := radius_add_le ((w i).1 - (z i).1) (z i).1
        rwa [sub_add_cancel] at this
      have h3 := mul_le_mul_of_nonneg_left hkT hL
      have h4 := hpos i
      linarith
    by_cases hpre : w ∈ preStep ε m δ
    · exact Or.inr ⟨hpre, hkbad⟩
    left
    have hEm : ∑ i, radiusSq (w i).2 ≤ (m : ℝ) ^ 2 := hEw.trans (pow_le_pow_left₀ hL hm 2)
    have hnm : ¬IsMatching (closePairs ε m δ w) := fun h' => hpre ⟨hsep, hEm, h'⟩
    have hLle : L ≤ L * (1 + T) :=
      le_mul_of_one_le_right hL (le_add_of_nonneg_right hT.le)
    refine ⟨fun i => ⟨hposw i, (radius_le_of_sum hL hEw i).trans hLle⟩,
      separated_subset_phaseSpace hsep, ?_⟩
    by_contra hno
    refine hnm ⟨fun i j hij => ?_, fun i => ?_, fun i j l hij hil => ?_⟩
    · obtain ⟨h1, h2⟩ := closePairs_eq_true.1 hij
      refine closePairs_eq_true.2 ⟨h1.symm, ?_⟩
      rwa [← neg_sub, radiusSq_eq_dotProduct_self, neg_dotProduct_neg,
        ← radiusSq_eq_dotProduct_self]
    · exact Bool.eq_false_iff.2 fun h' => (closePairs_eq_true.1 h').1 rfl
    · by_contra hjl
      obtain ⟨h1, h2⟩ := closePairs_eq_true.1 hij
      obtain ⟨h3, h4⟩ := closePairs_eq_true.1 hil
      exact hno ⟨i, j, l, h1, h3, hjl, h2, h4⟩
  have hbadle : volume bad ≤ C * ENNReal.ofReal h ^ 2 := by
    refine (measure_union_le _ _).trans ?_
    rw [volume_preStep_diff_goodStep hε hm0 hδ0.le, add_zero]
    exact hC h hh0 hsmall
  have hstep : ∀ k, volume (goodSteps ε m δ k ∩ (stepFlow ε m δ)^[k] ⁻¹' bad)
      ≤ C * ENNReal.ofReal h ^ 2 := fun k =>
    (volume_goodSteps_inter_preimage_le hε hm0 hδ0 k hbm).trans hbadle
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun k _ => hstep k).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_pow hh0,
    mul_left_comm, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 2
  rw [hh, hδ]
  push_cast
  field_simp
  ring

/-- **Almost every state can be followed**: for a given time some number of steps covers it. -/
theorem ae_exists_followable (hε : 0 < ε) (hT : 0 < T) :
    ∀ᵐ z : State N, z ∈ separated ε N → ∃ m, z ∈ followable ε T m := by
  have h : ∀ L : ℕ, volume (region (N := N) ε L \ ⋃ m, followable ε T m) = 0 := by
    intro L
    have hL : (0 : ℝ) ≤ L := L.cast_nonneg
    obtain ⟨C, hC, hCle⟩ := exists_volume_nearTriples_le (N := N) hε (L * (1 + T))
    have h1 : Tendsto (fun m : ℕ => (m : ℝ) ^ 1 / 2 ^ m) atTop (𝓝 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two
    have h2 : Tendsto (fun m : ℕ => (m : ℝ) ^ 2 / 2 ^ m) atTop (𝓝 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two
    have hsmall : ∀ᶠ m : ℕ in atTop, 2 * m * (T / 2 ^ m) ≤ 1 := by
      have h3 := h1.const_mul (2 * T)
      rw [mul_zero] at h3
      refine (h3.eventually_le_const one_pos).mono fun m hm => le_of_eq_of_le ?_ hm
      rw [pow_one]
      ring
    have hlim : Tendsto (fun m : ℕ => C * ENNReal.ofReal (4 * T ^ 2 * (m ^ 2 / 2 ^ m)))
        atTop (𝓝 0) := by
      have h3 := ENNReal.Tendsto.const_mul
        (ENNReal.tendsto_ofReal (h2.const_mul (4 * T ^ 2))) (Or.inr hC)
      rwa [mul_zero, ENNReal.ofReal_zero, mul_zero] at h3
    refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
    filter_upwards [hsmall, eventually_ge_atTop L] with m hm hLm
    refine (measure_mono (sdiff_subset_sdiff_right (subset_iUnion _ m))).trans ?_
    exact volume_region_diff_le hε hL hT hCle m (by exact_mod_cast hLm) hm
  have h' : ∀ᵐ z : State N, ∀ L : ℕ, z ∉ region (N := N) ε L \ ⋃ m, followable ε T m :=
    ae_all_iff.2 fun L => measure_eq_zero_iff_ae_notMem.1 (h L)
  filter_upwards [h'] with z hz hsep
  obtain ⟨L, hL⟩ := exists_nat_ge
    ((∑ i, radius (z i).1) + (∑ i, radiusSq (z i).2) + 1)
  have hsum1 : 0 ≤ ∑ i, radius (z i).1 := Finset.sum_nonneg fun _ _ => radius_nonneg _
  have hsum2 : 0 ≤ ∑ i, radiusSq (z i).2 := Finset.sum_nonneg fun _ _ => radiusSq_nonneg _
  have hmem : z ∈ region (N := N) ε L := by
    refine ⟨hsep, fun i => ?_, ?_⟩
    · have := Finset.single_le_sum (f := fun i => radius (z i).1) (fun _ _ => radius_nonneg _)
        (Finset.mem_univ i)
      linarith
    · have h1 : (1 : ℝ) ≤ L := by linarith
      have h2 : (L : ℝ) ≤ L ^ 2 := le_self_pow₀ h1 two_ne_zero
      linarith
  by_contra hno
  exact hz L ⟨hmem, fun h => hno (mem_iUnion.1 h)⟩

/-- For almost every state every time `n + 1` can be covered. -/
theorem ae_forall_followable (hε : 0 < ε) :
    ∀ᵐ z : State N, z ∈ separated ε N → ∀ n : ℕ, ∃ m, z ∈ followable ε (n + 1) m := by
  have h : ∀ᵐ z : State N, ∀ n : ℕ, z ∈ separated ε N → ∃ m, z ∈ followable ε (n + 1) m :=
    ae_all_iff.2 fun n => ae_exists_followable hε n.cast_add_one_pos
  exact h.mono fun z hz hsep n => hz n hsep

/-! ## Motions for all times -/

/-- A state that can be followed for every time has a motion for all `t ≥ 0`, with contacts
between two spheres only and finitely many times of contact in bounded intervals. -/
theorem exists_isGlobalMotion (hε : 0 < ε) (hz : z ∈ separated ε N)
    (h : ∀ n : ℕ, ∃ m, z ∈ followable ε (n + 1) m) :
    ∃ x v : ℝ → Fin N → Space3, IsGlobalMotion ε x v ∧ (∀ i, (x 0 i, v 0 i) = z i)
      ∧ (∀ t, 0 ≤ t → HasBinaryContacts ε (x t))
      ∧ ∀ T, {t ∈ Icc (0 : ℝ) T | ∃ i j, InContact ε (x t) i j}.Finite := by
  have hex : ∀ n : ℕ, ∃ x v : ℝ → Fin N → Space3, IsHardSphereMotion ε (n + 1) x v
      ∧ (∀ i, (x 0 i, v 0 i) = z i)
      ∧ (∀ t ∈ Icc (0 : ℝ) (n + 1), HasBinaryContacts ε (x t))
      ∧ {t ∈ Icc (0 : ℝ) (n + 1) | ∃ i j, InContact ε (x t) i j}.Finite := by
    intro n
    obtain ⟨m, hm⟩ := h n
    obtain ⟨x, v, h1, h2, -, -, h3, h4⟩ :=
      exists_motion_of_followable hε n.cast_add_one_pos hz hm
    exact ⟨x, v, h1, h2, h3, h4⟩
  choose X V hmot h0 hbin hfin using hex
  -- the motions for longer times extend those for shorter times
  have hagree : ∀ a b : ℕ, a ≤ b → ∀ t ∈ Icc (0 : ℝ) (a + 1),
      X b t = X a t ∧ V b t = V a t := by
    intro a b hab t ht
    have hab' : (a : ℝ) + 1 ≤ b + 1 := by exact_mod_cast Nat.succ_le_succ hab
    have hb : IsHardSphereMotion ε (a + 1) (X b) (V b) := by
      have := (hmot b).shift (s := 0) (S := a + 1) le_rfl (by rwa [zero_add])
      simpa only [zero_add] using this
    refine (hmot a).unique hb hε (hbin a) (funext fun i => ?_) (funext fun i => ?_) ht
    · exact congrArg Prod.fst ((h0 b i).trans (h0 a i).symm)
    · exact congrArg Prod.snd ((h0 b i).trans (h0 a i).symm)
  set x : ℝ → Fin N → Space3 := fun t => X ⌈t⌉₊ t with hx
  set v : ℝ → Fin N → Space3 := fun t => V ⌈t⌉₊ t with hv
  have heq : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (n + 1), x t = X n t ∧ v t = V n t := by
    intro n t ht
    have hc : t ∈ Icc (0 : ℝ) (⌈t⌉₊ + 1) :=
      ⟨ht.1, (Nat.le_ceil t).trans (le_add_of_nonneg_right zero_le_one)⟩
    rcases le_total n ⌈t⌉₊ with h | h
    · exact hagree n _ h t ht
    · have := hagree _ n h t hc
      exact ⟨this.1.symm, this.2.symm⟩
  have hsub : ∀ T : ℝ, Icc (0 : ℝ) T ⊆ Icc (0 : ℝ) (⌈T⌉₊ + 1) := fun T =>
    Icc_subset_Icc_right ((Nat.le_ceil T).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨x, v, fun T => ?_, fun i => ?_, fun t ht => ?_, fun T => ?_⟩
  · have hT : T ≤ (⌈T⌉₊ : ℝ) + 1 :=
      (Nat.le_ceil T).trans (le_add_of_nonneg_right zero_le_one)
    have h1 : IsHardSphereMotion ε T (X ⌈T⌉₊) (V ⌈T⌉₊) := by
      have := (hmot ⌈T⌉₊).shift (s := 0) (S := T) le_rfl (by rwa [zero_add])
      simpa only [zero_add] using this
    exact h1.congr (fun t ht => (heq _ t (hsub T ht)).1) (fun t ht => (heq _ t (hsub T ht)).2)
  · have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) ((0 : ℕ) + 1) := by simp
    rw [(heq 0 0 h00).1, (heq 0 0 h00).2]
    exact h0 0 i
  · have h' : t ∈ Icc (0 : ℝ) (⌈t⌉₊ + 1) := hsub t ⟨ht, le_rfl⟩
    exact hbin _ t h'
  · refine (hfin ⌈T⌉₊).subset fun t ht => ?_
    have h' := hsub T ht.1
    refine ⟨h', ?_⟩
    rw [← (heq _ t h').1]
    exact ht.2

/-- A motion with contacts between two spheres only is the only motion for all `t ≥ 0` with its
initial state. -/
theorem IsGlobalMotion.unique (h : IsGlobalMotion ε x v) (h' : IsGlobalMotion ε x' v')
    (hε : 0 < ε) (hb : ∀ t, 0 ≤ t → HasBinaryContacts ε (x t)) (hx : x' 0 = x 0)
    (hv : v' 0 = v 0) (ht : 0 ≤ t) : x' t = x t ∧ v' t = v t :=
  (h t).unique (h' t) hε (fun s hs => hb s hs.1) hx hv ⟨ht, le_rfl⟩

/-- **Alexander's theorem**, for times `t ≥ 0`: for almost every state without overlap there is
exactly one motion of the hard spheres starting in it, all its contacts are between two spheres,
and there are finitely many times of contact in every bounded interval. -/
theorem ae_exists_isGlobalMotion (hε : 0 < ε) :
    ∀ᵐ z : State N, z ∈ phaseSpace ε N →
      ∃ x v : ℝ → Fin N → Space3, IsGlobalMotion ε x v ∧ (∀ i, (x 0 i, v 0 i) = z i)
        ∧ (∀ t, 0 ≤ t → HasBinaryContacts ε (x t))
        ∧ (∀ T, {t ∈ Icc (0 : ℝ) T | ∃ i j, InContact ε (x t) i j}.Finite)
        ∧ ∀ x' v' : ℝ → Fin N → Space3, IsGlobalMotion ε x' v' → (∀ i, (x' 0 i, v' 0 i) = z i) →
          ∀ t, 0 ≤ t → x' t = x t ∧ v' t = v t := by
  have h1 : ∀ᵐ z : State N, z ∉ phaseSpace ε N \ separated ε N :=
    measure_eq_zero_iff_ae_notMem.1 (volume_phaseSpace_diff_separated hε)
  filter_upwards [h1, ae_forall_followable (N := N) hε] with z hz hf hD
  have hsep : z ∈ separated ε N := by
    by_contra h
    exact hz ⟨hD, h⟩
  obtain ⟨x, v, hm, h0, hb, hfin⟩ := exists_isGlobalMotion hε hsep (hf hsep)
  refine ⟨x, v, hm, h0, hb, hfin, fun x' v' hm' h0' t ht => ?_⟩
  refine hm.unique hm' hε hb (funext fun i => ?_) (funext fun i => ?_) ht
  · exact congrArg Prod.fst ((h0' i).trans (h0 i).symm)
  · exact congrArg Prod.snd ((h0' i).trans (h0 i).symm)

/-! ## All times -/

/-- The state with the velocities reversed. -/
def reversed (z : State N) : State N := fun i => ((z i).1, -(z i).2)

@[simp]
theorem reversed_reversed (z : State N) : reversed (reversed z) = z := by
  funext i
  simp [reversed]

theorem reversed_mem_separated : reversed z ∈ separated ε N ↔ z ∈ separated ε N :=
  Iff.rfl

theorem reversed_mem_phaseSpace : reversed z ∈ phaseSpace ε N ↔ z ∈ phaseSpace ε N :=
  Iff.rfl

theorem measurePreserving_reversed :
    MeasurePreserving (reversed (N := N)) volume volume := by
  have h : MeasurePreserving (fun a : Particle => (a.1, -a.2)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  rw [volume_pi]
  exact measurePreserving_pi (fun _ => (volume : Measure Particle))
    (fun _ => (volume : Measure Particle)) fun _ => h

/-- Two motions for `t ≥ 0` from a state and from the reversed state give a motion for all
times. -/
theorem isEternalMotion_join {x₁ v₁ x₂ v₂ : ℝ → Fin N → Space3} (hz : z ∈ separated ε N)
    (h₁ : IsGlobalMotion ε x₁ v₁) (h01 : ∀ i, (x₁ 0 i, v₁ 0 i) = z i)
    (h₂ : IsGlobalMotion ε x₂ v₂) (h02 : ∀ i, (x₂ 0 i, v₂ 0 i) = reversed z i) :
    IsEternalMotion ε (fun t => if 0 ≤ t then x₁ t else x₂ (-t))
      (fun t => if 0 ≤ t then v₁ t else -incomingVelocity x₂ v₂ (-t)) := by
  set x : ℝ → Fin N → Space3 := fun t => if 0 ≤ t then x₁ t else x₂ (-t) with hx
  set v : ℝ → Fin N → Space3 := fun t => if 0 ≤ t then v₁ t else -incomingVelocity x₂ v₂ (-t)
    with hv
  have hx1 : ∀ i, x₁ 0 i = (z i).1 := fun i => congrArg Prod.fst (h01 i)
  have hv1 : ∀ i, v₁ 0 i = (z i).2 := fun i => congrArg Prod.snd (h01 i)
  have hx2 : ∀ i, x₂ 0 i = (z i).1 := fun i => congrArg Prod.fst (h02 i)
  have hv2 : ∀ i, v₂ 0 i = -(z i).2 := fun i => congrArg Prod.snd (h02 i)
  intro a T
  obtain ⟨p, hp⟩ := exists_nat_ge (-a)
  obtain ⟨q, hq⟩ := exists_nat_ge (a + T)
  have hp0 : (0 : ℝ) ≤ p := p.cast_nonneg
  have hq0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have hno : ∀ i j, ¬InContact ε (x₂ 0) i j := fun i j h => by
    refine (hz i j h.1).ne' ?_
    rw [← hx2, ← hx2]
    exact h.2
  have hr := (h₂ p).reverse (S := p) le_rfl (Or.inr hno)
  have hg := hr.glue (h₁ q) (funext fun i => by
      simp only [sub_self, hx2, hx1]) (funext fun i => by
      simp only [sub_self, incomingVelocity_zero, Pi.neg_apply, hv2, neg_neg, hv1]) hp0 hq0
  have hwin : IsHardSphereMotion ε (p + q) (fun t => x (-p + t)) (fun t => v (-p + t)) := by
    refine hg.congr (fun t _ => ?_) (fun t _ => ?_)
    all_goals
      rcases lt_trichotomy t p with h | rfl | h
    · have h' : ¬0 ≤ -(p : ℝ) + t := by linarith
      simp only [hx, ite_eq_right h', ite_eq_left h.le, neg_add_rev, neg_neg]
      congr 1
      ring
    · simp only [hx, neg_add_cancel, le_refl, ite_true, sub_self]
      funext i
      rw [hx1, hx2]
    · simp only [hx, ite_eq_right (not_le.2 h), neg_add_eq_sub]
      exact ite_eq_left (sub_nonneg.2 h.le)
    · have h' : ¬0 ≤ -(p : ℝ) + t := by linarith
      simp only [hv, ite_eq_right h', ite_eq_left h.le, neg_add_rev, neg_neg]
      congr 2
      ring
    · simp only [hv, neg_add_cancel, le_refl, ite_true, sub_self, incomingVelocity_zero]
      funext i
      rw [Pi.neg_apply, hv1, hv2, neg_neg]
    · simp only [hv, ite_eq_right (not_le.2 h), neg_add_eq_sub]
      exact ite_eq_left (sub_nonneg.2 h.le)
  have hs := hwin.shift (s := a + p) (S := T) (by linarith) (by linarith)
  have e : ∀ t : ℝ, -(p : ℝ) + (a + p + t) = a + t := fun t => by ring
  simpa only [e] using hs

/-- A motion for all times with contacts between two spheres only is the only one with its state
at the time `0`. -/
theorem IsEternalMotion.unique (h : IsEternalMotion ε x v) (h' : IsEternalMotion ε x' v')
    (hε : 0 < ε) (hb : ∀ t, HasBinaryContacts ε (x t)) (hsep : ∀ i j, ¬InContact ε (x 0) i j)
    (hx : x' 0 = x 0) (hv : v' 0 = v 0) : x' = x ∧ v' = v := by
  -- forwards
  have hfwd : ∀ t, 0 ≤ t → x' t = x t ∧ v' t = v t := fun t ht =>
    h.isGlobalMotion.unique h'.isGlobalMotion hε (fun s _ => hb s) hx hv ht
  -- backwards
  have hback : ∀ t, 0 < t → x' (-t) = x (-t) ∧ v' (-t) = v (-t) := by
    intro t ht
    obtain ⟨p, hp⟩ := exists_nat_ge t
    have hp0 : (0 : ℝ) ≤ p := p.cast_nonneg
    have hT : (p : ℝ) < p + 1 := lt_add_one _
    have e0 : ∀ s : ℝ, -((p : ℝ) + 1) + (p + 1 - s) = -s := fun s => by ring
    set y₁ := fun s => x (-((p : ℝ) + 1) + s) with hy₁
    set u₁ := fun s => v (-((p : ℝ) + 1) + s) with hu₁
    set y₂ := fun s => x' (-((p : ℝ) + 1) + s) with hy₂
    set u₂ := fun s => v' (-((p : ℝ) + 1) + s) with hu₂
    have h1 : IsHardSphereMotion ε (p + 1) y₁ u₁ := h _ _
    have h2 : IsHardSphereMotion ε (p + 1) y₂ u₂ := h' _ _
    have hr1 := h1.reverse (S := p) hT.le (Or.inl hT)
    have hr2 := h2.reverse (S := p) hT.le (Or.inl hT)
    have hp1 : (0 : ℝ) < p + 1 := hp0.trans_lt hT
    have hend : ∀ (y u : ℝ → Fin N → Space3), IsHardSphereMotion ε (p + 1) y u →
        y (p + 1) = x 0 → u (p + 1) = v 0 → incomingVelocity y u (p + 1) = v 0 := by
      intro y u hm hy hu
      have hmem : (p : ℝ) + 1 ∈ Ioc 0 ((p : ℝ) + 1) := ⟨hp1, le_rfl⟩
      obtain ⟨w, hw⟩ := hm.free_before _ hmem
      rw [incomingVelocity_eq hp1 hw, ← hu]
      refine funext fun i => (hm.velocity_of_no_contact _ hmem w hw i fun j => ?_).symm
      rw [hy]
      exact hsep i j
    have ey1 : y₁ (p + 1) = x 0 := by simp only [hy₁, neg_add_cancel]
    have eu1 : u₁ (p + 1) = v 0 := by simp only [hu₁, neg_add_cancel]
    have ey2 : y₂ (p + 1) = x 0 := by simp only [hy₂, neg_add_cancel, hx]
    have eu2 : u₂ (p + 1) = v 0 := by simp only [hu₂, neg_add_cancel, hv]
    have hrev : ∀ s ∈ Icc (0 : ℝ) p, y₂ (p + 1 - s) = y₁ (p + 1 - s)
        ∧ -incomingVelocity y₂ u₂ (p + 1 - s) = -incomingVelocity y₁ u₁ (p + 1 - s) := by
      intro s hs
      refine hr1.unique hr2 hε (fun r _ => ?_) ?_ ?_ hs
      · simp only [hy₁, e0]
        exact hb _
      · simp only [sub_zero, ey1, ey2]
      · simp only [sub_zero, hend y₁ u₁ h1 ey1 eu1, hend y₂ u₂ h2 ey2 (by rw [eu2])]
    have hin : ∀ s ∈ Icc (0 : ℝ) p,
        incomingVelocity y₂ u₂ (p + 1 - s) = incomingVelocity y₁ u₁ (p + 1 - s) :=
      fun s hs => neg_injective (hrev s hs).2
    refine ⟨?_, ?_⟩
    · have := (hrev t ⟨ht.le, hp⟩).1
      simpa only [hy₁, hy₂, e0] using this
    -- the velocities after `-t` are those with which the motion arrives just before
    have hmem : (p : ℝ) + 1 - t ∈ Ico 0 ((p : ℝ) + 1) :=
      ⟨by linarith, by linarith⟩
    have hlt : ∀ᶠ r in 𝓝[>] ((p : ℝ) + 1 - t), r ∈ Ioo ((p : ℝ) + 1 - t) (p + 1) :=
      Ioo_mem_nhdsGT (by linarith)
    obtain ⟨r, ⟨ha1, ha2⟩, hr⟩ := (((h1.eventually_incomingVelocity_after hmem).and
      (h2.eventually_incomingVelocity_after hmem)).and hlt).exists
    have hs : (p : ℝ) + 1 - r ∈ Icc (0 : ℝ) p := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have h3 := hin _ hs
    rw [sub_sub_cancel] at h3
    have h4 : u₂ (p + 1 - t) = u₁ (p + 1 - t) := by rw [← ha1.1, ← ha2.1, h3]
    simpa only [hu₁, hu₂, e0] using h4
  have hall : ∀ t : ℝ, x' t = x t ∧ v' t = v t := by
    intro t
    rcases le_or_gt 0 t with ht | ht
    · exact hfwd t ht
    · simpa only [neg_neg] using hback (-t) (neg_pos.2 ht)
  exact ⟨funext fun t => (hall t).1, funext fun t => (hall t).2⟩

/-- A state from which and from whose reversal the spheres can be followed for every time has a
motion for all times. -/
theorem exists_isEternalMotion (hε : 0 < ε) (hz : z ∈ separated ε N)
    (h : ∀ n : ℕ, ∃ m, z ∈ followable ε (n + 1) m)
    (h' : ∀ n : ℕ, ∃ m, reversed z ∈ followable ε (n + 1) m) :
    ∃ x v : ℝ → Fin N → Space3, IsEternalMotion ε x v ∧ (∀ i, (x 0 i, v 0 i) = z i)
      ∧ (∀ t, HasBinaryContacts ε (x t))
      ∧ ∀ T, {t ∈ Icc (-T) T | ∃ i j, InContact ε (x t) i j}.Finite := by
  obtain ⟨x₁, v₁, h₁, h01, hb1, hf1⟩ := exists_isGlobalMotion hε hz h
  obtain ⟨x₂, v₂, h₂, h02, hb2, hf2⟩ :=
    exists_isGlobalMotion hε (reversed_mem_separated.2 hz) h'
  refine ⟨_, _, isEternalMotion_join hz h₁ h01 h₂ h02, fun i => ?_, fun t => ?_, fun T => ?_⟩
  · simp only [le_refl, ite_true]
    exact h01 i
  · by_cases ht : 0 ≤ t
    · simp only [ite_eq_left ht]
      exact hb1 t ht
    · simp only [ite_eq_right ht]
      exact hb2 _ (neg_nonneg.2 (not_le.1 ht).le)
  · refine ((hf1 T).union ((hf2 T).image fun t => -t)).subset fun t ht => ?_
    obtain ⟨ht, hc⟩ := ht
    by_cases h0 : 0 ≤ t
    · simp only [ite_eq_left h0] at hc
      exact Or.inl ⟨⟨h0, ht.2⟩, hc⟩
    · simp only [ite_eq_right h0] at hc
      have h1 := (not_le.1 h0).le
      exact Or.inr ⟨-t, ⟨⟨neg_nonneg.2 h1, neg_le.1 ht.1⟩, hc⟩, neg_neg t⟩

/-- **Alexander's theorem** for all times: for almost every state without overlap there is exactly
one motion of the hard spheres for `t ∈ ℝ` with that state at `t = 0`. -/
theorem ae_exists_isEternalMotion (hε : 0 < ε) :
    ∀ᵐ z : State N, z ∈ phaseSpace ε N →
      ∃ x v : ℝ → Fin N → Space3, IsEternalMotion ε x v ∧ (∀ i, (x 0 i, v 0 i) = z i)
        ∧ (∀ t, HasBinaryContacts ε (x t))
        ∧ (∀ T, {t ∈ Icc (-T) T | ∃ i j, InContact ε (x t) i j}.Finite)
        ∧ ∀ x' v' : ℝ → Fin N → Space3, IsEternalMotion ε x' v' → (∀ i, (x' 0 i, v' 0 i) = z i) →
          x' = x ∧ v' = v := by
  have h1 : ∀ᵐ z : State N, z ∉ phaseSpace ε N \ separated ε N :=
    measure_eq_zero_iff_ae_notMem.1 (volume_phaseSpace_diff_separated hε)
  have h2 := measurePreserving_reversed.quasiMeasurePreserving.ae
    (ae_forall_followable (N := N) hε)
  filter_upwards [h1, ae_forall_followable (N := N) hε, h2] with z hz hf hr hD
  have hsep : z ∈ separated ε N := by
    by_contra h
    exact hz ⟨hD, h⟩
  obtain ⟨x, v, hm, h0, hb, hfin⟩ := exists_isEternalMotion hε hsep (hf hsep)
    (hr (reversed_mem_separated.2 hsep))
  refine ⟨x, v, hm, h0, hb, hfin, fun x' v' hm' h0' => ?_⟩
  refine hm.unique hm' hε hb (fun i j h => ?_) (funext fun i => ?_) (funext fun i => ?_)
  · refine (hsep i j h.1).ne' ?_
    rw [← congrArg Prod.fst (h0 i), ← congrArg Prod.fst (h0 j)]
    exact h.2
  · exact congrArg Prod.fst ((h0' i).trans (h0 i).symm)
  · exact congrArg Prod.snd ((h0' i).trans (h0 i).symm)

end PhysicsMath.StatisticalMechanics.HardSpheres
