module

public import Mathlib.Analysis.SpecificLimits.Normed
public import PhysicsMath.StatisticalMechanics.HardSpheres.ShortTime

/-!
# Almost every state of hard spheres can be followed by short steps

The states that can be followed up to any time by steps in each of which at most one pair of
spheres comes close are all states but a set of Lebesgue measure zero. This is the main estimate
of Alexander's theorem (`Alexander.lean`).

## Physical assumptions
Those of `Postulates.lean` (`IsHardSphereMotion`).

## Main definitions
- `IsGlobalMotion ε x v`: a motion for all times `t ≥ 0`
- `IsEternalMotion ε x v`: a motion for all times `t ∈ ℝ`
- `followable ε T m`: the states that can be followed up to the time `T` in `2^m` steps

## Main results
- `exists_motion_of_followable`, `ae_exists_followable`, `ae_forall_followable`

## References
- R. K. Alexander, *Time evolution for infinitely many hard spheres*, Commun. Math. Phys. **49**
  (1976) 217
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
  refine ⟨fun t ht i j hij => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht w hw i hi => ?_, fun t ht w hw i j hc => ?_, fun t ht w hw i j hc => ?_,
    fun t ht w hw => ?_, fun t ht w hw => ?_, fun hT i j hc => ?_⟩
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
  · have ht : T ∈ Ioc 0 T := ⟨hT, le_rfl⟩
    rw [hx1 T ht] at hc ⊢
    rw [hv1 T ht]
    exact h.leaves_end hT i j hc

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
def region (ε L : ℝ) : Set (State N) :=
  {z | z ∈ separated ε N ∧ (∀ i, radius (z i).1 ≤ L) ∧ ∑ i, radiusSq (z i).2 ≤ L ^ 2}

theorem radius_le_of_sum {u : Fin N → Space3} {L : ℝ} (hL : 0 ≤ L)
    (h : ∑ i, radiusSq (u i) ≤ L ^ 2) (i : Fin N) : radius (u i) ≤ L := by
  refine le_of_pow_le_pow_left₀ two_ne_zero hL ?_
  rw [radius_sq]
  exact (Finset.single_le_sum (f := fun i => radiusSq (u i)) (fun _ _ => radiusSq_nonneg _)
    (Finset.mem_univ i)).trans h

/-- The states of the region that cannot be followed have a small volume. -/
theorem volume_region_diff_le (hε : 0 < ε) {L : ℝ} (hL : 0 ≤ L) (hT : 0 < T) {C : ℝ≥0∞}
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

end PhysicsMath.StatisticalMechanics.HardSpheres
