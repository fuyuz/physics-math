module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PhysicsMath.StatisticalMechanics.HardSpheres.Alexander

/-!
# Liouville's theorem for hard spheres, and densities in phase space

The motion of `N` hard spheres defines a flow `flow ε t` for almost all states without overlap
(`Alexander.lean`). It is measurable, it satisfies the group law almost everywhere, and it
preserves the phase space volume. A probability density `f₀` of the initial state therefore
evolves as `f_t = f₀ ∘ T_{-t}`, and every quantity `∫ G(f_t)` is constant.

In particular the entropy `-∫ f_t log f_t` of the density on the phase space of all spheres **is
constant**. The increase of the entropy in the Boltzmann equation (the H-theorem,
`KineticTheory/HTheorem.lean`) is not a property of this exact motion: it refers to the density of
a single particle, under the assumption of molecular chaos.

## Physical assumptions
Those of `Postulates.lean` (`IsHardSphereMotion`). Nothing is assumed about the initial density
beyond what the statements list.

## Main definitions
- `flow ε t`: the motion of the gas, as a map of the phase space
- `density ε f₀ t = f₀ ∘ flow ε (-t)`
- `canonicalMeasure ε N β`: the density `exp(-β ∑ |v_i|²/2)` on the phase space

## Main results
- `ae_flow_eq_motion`: `flow` follows the motion of the spheres
- `measurable_flow`, `ae_flow_add`, `measurePreserving_flow`: **Liouville's theorem**
- `lintegral_comp_density`, `integral_comp_density`, `integral_density`, `entropy_density`
- `density_comp_perm`: symmetry under exchange of the spheres is kept
- `measurePreserving_flow_canonicalMeasure`: **the canonical distribution is invariant**. It has
  infinite total mass, since the positions are not bounded; a gas at equilibrium needs walls.

## References
- R. K. Alexander, *Time evolution for infinitely many hard spheres*, Commun. Math. Phys. **49**
  (1976) 217
- C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*, Springer,
  1994
-/

@[expose] public section

open MeasureTheory Set Filter Real PhysicsMath.Mathematics
open scoped Topology ENNReal

namespace PhysicsMath.StatisticalMechanics.HardSpheres

variable {N : ℕ} {ε s t : ℝ} {z : State N}

/-! ## The flow -/

open Classical in
/-- The motion for a time `t ≥ 0`, computed with the first number of steps that can be used. For
states that cannot be followed it is the identity; they have volume zero. -/
noncomputable def forwardFlow (ε t : ℝ) (z : State N) : State N :=
  if h : ∃ m, z ∈ followable ε t m then
    (stepFlow ε (Nat.find h) (t / 2 ^ Nat.find h))^[2 ^ Nat.find h] z
  else z

/-- **The flow of the hard sphere gas**: for negative times the reversed motion. -/
noncomputable def flow (ε t : ℝ) (z : State N) : State N :=
  if 0 ≤ t then forwardFlow ε t z else reversed (forwardFlow ε (-t) (reversed z))

/-- The states for which the first number of steps that can be used is `m`. -/
private noncomputable def firstFollowable (ε t : ℝ) (m : ℕ) : Set (State N) :=
  disjointed (fun m => followable ε t m) m

private theorem measurableSet_firstFollowable (ε t : ℝ) (m : ℕ) :
    MeasurableSet (firstFollowable (N := N) ε t m) :=
  .disjointed (fun _ => measurableSet_followable _ _ _) _

private theorem iUnion_firstFollowable (ε t : ℝ) :
    ⋃ m, firstFollowable (N := N) ε t m = ⋃ m, followable ε t m :=
  iUnion_disjointed

private theorem forwardFlow_of_mem_first {m : ℕ} (hz : z ∈ firstFollowable ε t m) :
    forwardFlow ε t z = (stepFlow ε m (t / 2 ^ m))^[2 ^ m] z := by
  classical
  rw [firstFollowable, disjointed_eq_inter_compl] at hz
  have h : ∃ m, z ∈ followable ε t m := ⟨m, hz.1⟩
  have hm : Nat.find h = m := by
    refine (Nat.find_eq_iff h).2 ⟨hz.1, fun k hk h' => ?_⟩
    exact (mem_iInter₂.1 hz.2 k hk) h'
  rw [forwardFlow, dite_eq_left_of_eq_true (eq_true h), hm]

private theorem forwardFlow_of_not (h : ¬∃ m, z ∈ followable ε t m) : forwardFlow ε t z = z := by
  rw [forwardFlow, dite_eq_right_of_eq_false (eq_false h)]

private theorem measurable_forwardFlow (ε t : ℝ) : Measurable (forwardFlow (N := N) ε t) := by
  intro E hE
  have h : forwardFlow (N := N) ε t ⁻¹' E
      = (⋃ m, firstFollowable ε t m ∩ (stepFlow ε m (t / 2 ^ m))^[2 ^ m] ⁻¹' E)
        ∪ ((⋃ m, followable ε t m)ᶜ ∩ E) := by
    ext z
    by_cases hz : z ∈ ⋃ m, followable (N := N) ε t m
    · have hz' := hz
      rw [← iUnion_firstFollowable, mem_iUnion] at hz'
      obtain ⟨m, hm⟩ := hz'
      refine ⟨fun h => Or.inl (mem_iUnion.2 ⟨m, hm, ?_⟩), ?_⟩
      · rwa [mem_preimage, forwardFlow_of_mem_first hm] at h
      rintro (h | h)
      · obtain ⟨k, hk, h⟩ := mem_iUnion.1 h
        rwa [mem_preimage, forwardFlow_of_mem_first hk]
      · exact absurd hz h.1
    · have h' := forwardFlow_of_not (mt mem_iUnion.2 hz)
      refine ⟨fun h => Or.inr ⟨hz, by rwa [mem_preimage, h'] at h⟩, ?_⟩
      rintro (h | h)
      · obtain ⟨k, hk, -⟩ := mem_iUnion.1 h
        exact absurd (iUnion_firstFollowable ε t ▸ mem_iUnion.2 ⟨k, hk⟩) hz
      · rw [mem_preimage, h']
        exact h.2
  rw [h]
  refine .union (.iUnion fun m => (measurableSet_firstFollowable _ _ _).inter ?_)
    ((MeasurableSet.iUnion fun m => measurableSet_followable _ _ _).compl.inter hE)
  exact (measurable_stepFlow ε m (t / 2 ^ m)).iterate (2 ^ m) hE

theorem measurable_reversed : Measurable (reversed (N := N)) :=
  measurePreserving_reversed.measurable

/-- The flow is **measurable**. -/
theorem measurable_flow (ε t : ℝ) : Measurable (flow (N := N) ε t) := by
  unfold flow
  split
  · exact measurable_forwardFlow ε t
  · exact measurable_reversed.comp ((measurable_forwardFlow ε (-t)).comp measurable_reversed)

theorem followable_subset_separated (ε t : ℝ) (m : ℕ) :
    followable (N := N) ε t m ⊆ separated ε N :=
  fun _ h => (h 0 (pow_pos two_pos m)).1.1

/-- A state that can be followed has a motion that ends in `forwardFlow`. -/
private theorem exists_motion_forwardFlow (hε : 0 < ε) (ht : 0 < t)
    (h : ∃ m, z ∈ followable ε t m) :
    ∃ x v : ℝ → Fin N → Space3, IsHardSphereMotion ε t x v
      ∧ (∀ i, (x 0 i, v 0 i) = z i)
      ∧ (∀ i, (x t i, v t i) = forwardFlow ε t z i)
      ∧ forwardFlow ε t z ∈ separated ε N
      ∧ ∀ r ∈ Icc (0 : ℝ) t, HasBinaryContacts ε (x r) := by
  rw [← mem_iUnion, ← iUnion_firstFollowable, mem_iUnion] at h
  obtain ⟨m, hm⟩ := h
  have hm' : z ∈ followable ε t m := disjointed_subset _ _ hm
  obtain ⟨x, v, h1, h2, h3, h4, h5, -⟩ :=
    exists_motion_of_followable hε ht (followable_subset_separated ε t m hm') hm'
  rw [forwardFlow_of_mem_first hm]
  exact ⟨x, v, h1, h2, h3, h4, h5⟩

theorem forwardFlow_zero (ε : ℝ) (z : State N) : forwardFlow ε 0 z = z := by
  by_cases h : ∃ m, z ∈ followable ε 0 m
  swap
  · exact forwardFlow_of_not h
  rw [← mem_iUnion, ← iUnion_firstFollowable, mem_iUnion] at h
  obtain ⟨m, hm⟩ := h
  have hz : z ∈ separated ε N :=
    followable_subset_separated ε 0 m (disjointed_subset _ _ hm)
  have hstep : stepFlow ε m 0 z = z := by
    have hclose : ∀ i j, closePairs ε m 0 z i j = false := by
      intro i j
      refine Bool.eq_false_iff.2 fun h => ?_
      obtain ⟨hij, h'⟩ := closePairs_eq_true.1 h
      rw [mul_zero, add_zero] at h'
      exact (hz i j hij).not_ge h'
    funext i
    rw [stepFlow, matchedFlow_of_unpaired (hclose i)]
    exact Prod.ext (by simp [drift]) rfl
  rw [forwardFlow_of_mem_first hm, zero_div]
  exact Function.iterate_fixed hstep _

theorem flow_zero (ε : ℝ) (z : State N) : flow ε 0 z = z := by
  rw [flow, ite_eq_left le_rfl, forwardFlow_zero]

/-- A statement that holds for almost every state holds for almost every state without overlap
in the form: it can be followed for the time `t`, and so can its reversal. -/
private theorem ae_good (hε : 0 < ε) (ht : 0 < t) :
    ∀ᵐ z : State N, z ∈ phaseSpace ε N → z ∈ separated ε N
      ∧ (∃ m, z ∈ followable ε t m) ∧ ∃ m, reversed z ∈ followable ε t m := by
  have h1 : ∀ᵐ z : State N, z ∉ phaseSpace ε N \ separated ε N :=
    measure_eq_zero_iff_ae_notMem.1 (volume_phaseSpace_diff_separated hε)
  have h2 := measurePreserving_reversed.quasiMeasurePreserving.ae
    (ae_exists_followable (N := N) hε ht)
  filter_upwards [h1, ae_exists_followable (N := N) hε ht, h2] with z hz hf hr hD
  have hsep : z ∈ separated ε N := by
    by_contra h
    exact hz ⟨hD, h⟩
  exact ⟨hsep, hf hsep, hr (reversed_mem_separated.2 hsep)⟩

/-- **The flow follows the motion of the spheres**: for a fixed time and almost every state, every
motion for all times with that initial state is at the time `t` in the state `flow ε t z`, and no
spheres touch then. -/
theorem ae_flow_eq_motion (hε : 0 < ε) (t : ℝ) :
    ∀ᵐ z : State N, z ∈ phaseSpace ε N → ∀ x v : ℝ → Fin N → Space3,
      IsEternalMotion ε x v → (∀ i, (x 0 i, v 0 i) = z i) →
        (∀ i, flow ε t z i = (x t i, v t i)) ∧ flow ε t z ∈ separated ε N := by
  rcases eq_or_ne t 0 with rfl | ht
  · have h1 : ∀ᵐ z : State N, z ∉ phaseSpace ε N \ separated ε N :=
      measure_eq_zero_iff_ae_notMem.1 (volume_phaseSpace_diff_separated hε)
    refine h1.mono fun z hz hD x v _ h0 => ?_
    rw [flow_zero]
    refine ⟨fun i => (h0 i).symm, ?_⟩
    by_contra h
    exact hz ⟨hD, h⟩
  refine (ae_good (N := N) hε (abs_pos.2 ht)).mono fun z hz hD x v hm h0 => ?_
  obtain ⟨hsep, hf, hr⟩ := hz hD
  have hx0 : ∀ i, x 0 i = (z i).1 := fun i => congrArg Prod.fst (h0 i)
  have hv0 : ∀ i, v 0 i = (z i).2 := fun i => congrArg Prod.snd (h0 i)
  rcases lt_or_gt_of_ne ht with hneg | hpos
  swap
  · rw [abs_of_pos hpos] at hf
    obtain ⟨x', v', h1, h2, h3, h4, h5⟩ := exists_motion_forwardFlow hε hpos hf
    have h := h1.unique (hm.isGlobalMotion t) hε h5
      (funext fun i => by rw [hx0]; exact (congrArg Prod.fst (h2 i)).symm)
      (funext fun i => by rw [hv0]; exact (congrArg Prod.snd (h2 i)).symm) ⟨hpos.le, le_rfl⟩
    rw [flow, ite_eq_left hpos.le]
    refine ⟨fun i => ?_, h4⟩
    rw [h.1, h.2]
    exact (h3 i).symm
  -- negative times
  set r := -t with hr'
  have hr0 : 0 < r := neg_pos.2 hneg
  rw [abs_of_neg hneg] at hr
  obtain ⟨x', v', h1, h2, h3, h4, h5⟩ := exists_motion_forwardFlow hε hr0 hr
  set y := fun q => x (-(r + 1) + q) with hy
  set u := fun q => v (-(r + 1) + q) with hu
  have hw : IsHardSphereMotion ε (r + 1) y u := hm _ _
  have hrw := hw.reverse (S := r) (le_add_of_nonneg_right zero_le_one) (Or.inl (lt_add_one r))
  have hnc : ∀ (p : ℝ), p ∈ Ioc 0 (r + 1) → (∀ i j, ¬InContact ε (y p) i j) →
      incomingVelocity y u p = u p := by
    intro p hp hno
    obtain ⟨w, hw'⟩ := hw.free_before p hp
    rw [incomingVelocity_eq hp.1 hw']
    exact funext fun i => (hw.velocity_of_no_contact p hp w hw' i (hno i)).symm
  have hy1 : y (r + 1) = x 0 := by simp only [hy, neg_add_cancel]
  have hu1 : u (r + 1) = v 0 := by simp only [hu, neg_add_cancel]
  have hin0 : incomingVelocity y u (r + 1) = v 0 := by
    rw [hnc _ ⟨by linarith, le_rfl⟩ fun i j h => ?_, hu1]
    rw [hy1] at h
    refine (hsep i j h.1).ne' ?_
    rw [← hx0, ← hx0]
    exact h.2
  have h := h1.unique hrw hε h5
    (funext fun i => by
      simp only [sub_zero, hy1, hx0]
      exact (congrArg Prod.fst (h2 i)).symm)
    (funext fun i => by
      simp only [sub_zero, hin0, Pi.neg_apply, hv0]
      exact (congrArg Prod.snd (h2 i)).symm) ⟨hr0.le, le_rfl⟩
  have e1 : r + 1 - r = 1 := by ring
  have e2 : -(r + 1) + 1 = t := by rw [hr']; ring
  have hxt : x t = x' r := by
    have := h.1
    simpa only [e1, hy, e2] using this
  have hsept : ∀ i j, ¬InContact ε (y 1) i j := by
    intro i j hc
    have hy1' : y 1 = x' r := by simp only [hy, e2, hxt]
    rw [hy1'] at hc
    refine (h4 i j hc.1).ne' ?_
    rw [← congrArg Prod.fst (h3 i), ← congrArg Prod.fst (h3 j)]
    exact hc.2
  have hvt : -v t = v' r := by
    have := h.2
    simp only [e1] at this
    rw [hnc 1 ⟨one_pos, by linarith⟩ hsept] at this
    simpa only [hu, e2] using this
  have hflow : flow ε t z = reversed (forwardFlow ε r (reversed z)) := by
    rw [flow, ite_eq_right (not_le.2 hneg)]
  refine ⟨fun i => ?_, hflow ▸ reversed_mem_separated.2 h4⟩
  rw [hflow, reversed, ← h3 i, ← hxt, ← hvt]
  simp

/-- For almost every state the flow does not let spheres overlap or touch. -/
theorem ae_flow_mem (hε : 0 < ε) (t : ℝ) :
    ∀ᵐ z : State N, z ∈ phaseSpace ε N → flow ε t z ∈ separated ε N := by
  filter_upwards [ae_flow_eq_motion (N := N) hε t, ae_exists_isEternalMotion (N := N) hε]
    with z h hA hD
  obtain ⟨x, v, hm, h0, -⟩ := hA hD
  exact (h hD x v hm h0).2

/-! ## The volume -/

private theorem injOn_forwardFlow (hε : 0 < ε) (ht : 0 < t) :
    InjOn (forwardFlow (N := N) ε t) (⋃ m, followable ε t m) := by
  intro z hz z' hz' heq
  set w := forwardFlow ε t z with hw
  have hrev : ∀ y : State N, (∃ m, y ∈ followable ε t m) → forwardFlow ε t y = w →
      ∃ x v : ℝ → Fin N → Space3, IsHardSphereMotion ε t x v
        ∧ (∀ r ∈ Icc 0 t, HasBinaryContacts ε (x r))
        ∧ x 0 = (fun i => (w i).1) ∧ v 0 = (fun i => -(w i).2)
        ∧ x t = (fun i => (y i).1) ∧ v t = (fun i => -(y i).2) := by
    intro y hy hyw
    obtain ⟨x, v, hm, h0, hend, hsep, hbin⟩ := exists_motion_forwardFlow hε ht hy
    have hsy : y ∈ separated ε N := by
      obtain ⟨m, hm'⟩ := hy
      exact followable_subset_separated ε t m hm'
    have hx0 : x 0 = fun i => (y i).1 := funext fun i => congrArg Prod.fst (h0 i)
    have hv0 : v 0 = fun i => (y i).2 := funext fun i => congrArg Prod.snd (h0 i)
    have hxt : x t = fun i => (w i).1 := funext fun i => by
      rw [← hyw]; exact congrArg Prod.fst (hend i)
    have hvt : v t = fun i => (w i).2 := funext fun i => by
      rw [← hyw]; exact congrArg Prod.snd (hend i)
    have hsw : w ∈ separated ε N := hyw ▸ hsep
    have hno : ∀ i j, ¬InContact ε (x 0) i j := fun i j h => by
      rw [hx0] at h
      exact (hsy i j h.1).ne' h.2
    have hr := hm.reverse le_rfl (Or.inr hno)
    have hin : incomingVelocity x v t = v t := by
      have hmem : t ∈ Ioc 0 t := ⟨ht, le_rfl⟩
      obtain ⟨u, hu⟩ := hm.free_before t hmem
      rw [incomingVelocity_eq ht hu]
      refine funext fun i => (hm.velocity_of_no_contact t hmem u hu i fun j h => ?_).symm
      rw [hxt] at h
      exact (hsw i j h.1).ne' h.2
    refine ⟨_, _, hr, fun r hr => hbin _ ⟨sub_nonneg.2 hr.2, sub_le_self _ hr.1⟩,
      ?_, ?_, ?_, ?_⟩
    · rw [sub_zero, hxt]
    · simp only [sub_zero, hin, hvt]
      rfl
    · rw [sub_self, hx0]
    · simp only [sub_self, incomingVelocity_zero, hv0]
      rfl
  obtain ⟨x, v, hm, hbin, h1, h2, h3, h4⟩ := hrev z (mem_iUnion.1 hz) rfl
  obtain ⟨x', v', hm', -, h1', h2', h3', h4'⟩ := hrev z' (mem_iUnion.1 hz') heq.symm
  have h := hm.unique hm' hε hbin (h1'.trans h1.symm) (h2'.trans h2.symm) ⟨ht.le, le_rfl⟩
  rw [h3, h3', h4, h4'] at h
  funext i
  exact (Prod.ext (congrFun h.1 i) (neg_injective (congrFun h.2 i))).symm

private theorem volume_followable_inter_preimage_le (hε : 0 < ε) (ht : 0 < t)
    {E : Set (State N)} (hE : MeasurableSet E) :
    volume ((⋃ m, followable ε t m) ∩ forwardFlow ε t ⁻¹' E) ≤ volume E := by
  set F : ℕ → Set (State N) := fun m => firstFollowable ε t m ∩ forwardFlow ε t ⁻¹' E with hF
  have hFm : ∀ m, MeasurableSet (F m) := fun m =>
    (measurableSet_firstFollowable ε t m).inter (measurable_forwardFlow ε t hE)
  have hsub : ∀ m, F m ⊆ ⋃ m, followable ε t m := fun m z hz =>
    mem_iUnion.2 ⟨m, disjointed_subset _ _ hz.1⟩
  have hinj := injOn_forwardFlow (N := N) hε ht
  have : StandardBorelSpace (State N) := inferInstance
  set B := fun m => forwardFlow ε t '' F m with hB
  have hBm : ∀ m, MeasurableSet (B m) := fun m =>
    MeasurableSet.image_of_measurable_injOn (hFm m) (measurable_forwardFlow ε t)
      (hinj.mono (hsub m))
  have hBE : ∀ m, B m ⊆ E := fun m => by
    rintro w ⟨z, hz, rfl⟩
    exact hz.2
  have hle : ∀ m, volume (F m) ≤ volume (B m) := by
    intro m
    have h : F m ⊆ goodSteps ε m (t / 2 ^ m) (2 ^ m)
        ∩ (stepFlow ε m (t / 2 ^ m))^[2 ^ m] ⁻¹' B m := by
      intro z hz
      refine ⟨disjointed_subset (fun m => followable ε t m) m hz.1, ?_⟩
      rw [mem_preimage, ← forwardFlow_of_mem_first hz.1]
      exact ⟨z, hz, rfl⟩
    exact (measure_mono h).trans (volume_goodSteps_inter_preimage_le hε m.cast_nonneg
      (div_pos ht (pow_pos two_pos m)) _ (hBm m))
  have hdisj : Pairwise (Function.onFun Disjoint B) := by
    intro m m' h
    refine disjoint_left.2 fun w hw hw' => ?_
    obtain ⟨z, hz, rfl⟩ := hw
    obtain ⟨z', hz', he⟩ := hw'
    have := hinj (hsub m' hz') (hsub m hz) he
    rw [this] at hz'
    exact disjoint_left.1 (disjoint_disjointed (fun m => followable (N := N) ε t m) h) hz.1 hz'.1
  have hcover : (⋃ m, followable ε t m) ∩ forwardFlow ε t ⁻¹' E = ⋃ m, F m := by
    rw [← iUnion_firstFollowable, iUnion_inter]
  calc volume ((⋃ m, followable ε t m) ∩ forwardFlow ε t ⁻¹' E) ≤ ∑' m, volume (F m) := by
        rw [hcover]
        exact measure_iUnion_le _
    _ ≤ ∑' m, volume (B m) := tsum_le_tsum hle
    _ = volume (⋃ m, B m) := (measure_iUnion hdisj hBm).symm
    _ ≤ volume E := measure_mono (iUnion_subset hBE)

/-- The flow does not increase the volume. -/
private theorem volume_phaseSpace_inter_preimage_flow_le (hε : 0 < ε) (t : ℝ)
    {E : Set (State N)} (hE : MeasurableSet E) :
    volume (phaseSpace ε N ∩ flow ε t ⁻¹' E) ≤ volume E := by
  have hforward : ∀ r : ℝ, 0 < r → ∀ E : Set (State N), MeasurableSet E →
      volume (phaseSpace ε N ∩ forwardFlow ε r ⁻¹' E) ≤ volume E := by
    intro r hr E hE
    refine (measure_mono_ae ?_).trans (volume_followable_inter_preimage_le hε hr hE)
    refine (ae_good (N := N) hε hr).mono fun z hz h => ?_
    exact ⟨mem_iUnion.2 (hz h.1).2.1, h.2⟩
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h : phaseSpace ε N ∩ flow ε t ⁻¹' E
        = reversed ⁻¹' (phaseSpace ε N ∩ forwardFlow ε (-t) ⁻¹' (reversed ⁻¹' E)) := by
      ext z
      simp only [mem_inter_iff, mem_preimage, reversed_mem_phaseSpace, flow,
        ite_eq_right (not_le.2 ht)]
    have hm : MeasurableSet
        (phaseSpace ε N ∩ forwardFlow ε (-t) ⁻¹' (reversed ⁻¹' E : Set (State N))) :=
      (measurableSet_phaseSpace ε N).inter
        (measurable_forwardFlow ε (-t) (measurable_reversed hE))
    rw [h, measurePreserving_reversed.measure_preimage hm.nullMeasurableSet]
    refine (hforward (-t) (neg_pos.2 ht) _ (measurable_reversed hE)).trans_eq ?_
    exact measurePreserving_reversed.measure_preimage hE.nullMeasurableSet
  · refine measure_mono fun z hz => ?_
    have := hz.2
    rwa [mem_preimage, flow_zero] at this
  · have h : flow (N := N) ε t = forwardFlow ε t := funext fun z => ite_eq_left ht.le
    rw [h]
    exact hforward t ht E hE

/-- What holds for almost every state without overlap also holds after the time `t`. -/
theorem ae_comp_flow (hε : 0 < ε) (t : ℝ) {P : State N → Prop}
    (hP : ∀ᵐ z : State N, z ∈ phaseSpace ε N → P z) :
    ∀ᵐ z : State N, z ∈ phaseSpace ε N → P (flow ε t z) := by
  set bad : Set (State N) := {z | ¬(z ∈ phaseSpace ε N → P z)} with hbad
  have h0 : volume (toMeasurable volume bad) = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 hP
  have h1 : volume (phaseSpace ε N ∩ flow ε t ⁻¹' toMeasurable volume bad) = 0 :=
    le_antisymm ((volume_phaseSpace_inter_preimage_flow_le hε t
      (measurableSet_toMeasurable _ _)).trans_eq h0) zero_le
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1, ae_flow_mem (N := N) hε t] with z hz hm hD
  by_contra h
  refine hz ⟨hD, subset_toMeasurable volume bad fun h' => h (h' ?_)⟩
  exact separated_subset_phaseSpace (hm hD)

/-- **The group law** `T_{t+s} = T_t ∘ T_s`, for fixed times and almost every state. -/
theorem ae_flow_add (hε : 0 < ε) (t s : ℝ) :
    ∀ᵐ z : State N, z ∈ phaseSpace ε N → flow ε (t + s) z = flow ε t (flow ε s z) := by
  filter_upwards [ae_exists_isEternalMotion (N := N) hε, ae_flow_eq_motion (N := N) hε s,
    ae_flow_eq_motion (N := N) hε (t + s), ae_comp_flow hε s (ae_flow_eq_motion (N := N) hε t),
    ae_flow_mem (N := N) hε s] with z hA hs hts ht hmem hD
  obtain ⟨x, v, hm, h0, -⟩ := hA hD
  have hshift : IsEternalMotion ε (fun r => x (s + r)) (fun r => v (s + r)) := by
    intro a T
    have := hm (s + a) T
    simpa only [add_assoc] using this
  have h1 := ht hD _ _ hshift fun i => by
    rw [(hs hD x v hm h0).1 i, add_zero]
  refine funext fun i => ?_
  rw [(hts hD x v hm h0).1 i, h1.1 i, add_comm s t]

/-- **Liouville's theorem**: the flow of the hard sphere gas preserves the phase space volume. -/
theorem measurePreserving_flow (hε : 0 < ε) (t : ℝ) :
    MeasurePreserving (flow (N := N) ε t) (volume.restrict (phaseSpace ε N))
      (volume.restrict (phaseSpace ε N)) := by
  have hD := measurableSet_phaseSpace ε N
  refine ⟨measurable_flow ε t, Measure.ext fun E hE => ?_⟩
  rw [Measure.map_apply (measurable_flow ε t) hE, Measure.restrict_apply hE,
    Measure.restrict_apply (measurable_flow ε t hE)]
  refine le_antisymm ?_ ?_
  · refine (measure_mono_ae ?_).trans
      (volume_phaseSpace_inter_preimage_flow_le hε t (hE.inter hD))
    refine (ae_flow_mem (N := N) hε t).mono fun z hz h => ?_
    exact ⟨h.2, h.1, separated_subset_phaseSpace (hz h.2)⟩
  · refine (measure_mono_ae ?_).trans (volume_phaseSpace_inter_preimage_flow_le hε (-t)
      ((measurable_flow ε t hE).inter hD))
    filter_upwards [ae_flow_mem (N := N) hε (-t), ae_flow_add (N := N) hε t (-t)]
      with z hm ha h
    have h1 := ha h.2
    rw [add_neg_cancel, flow_zero] at h1
    refine ⟨h.2, ?_, separated_subset_phaseSpace (hm h.2)⟩
    rw [mem_preimage, ← h1]
    exact h.1

/-! ## Densities -/

/-- The density at the time `t` of the states, `f_t = f₀ ∘ T_{-t}`. -/
noncomputable def density {α : Type*} (ε : ℝ) (f₀ : State N → α) (t : ℝ) (z : State N) : α :=
  f₀ (flow ε (-t) z)

/-- **Every integral `∫ G(f_t)` is constant**, for measurable `G ≥ 0`. -/
theorem lintegral_comp_density (hε : 0 < ε) {f₀ : State N → ℝ} (hf : Measurable f₀)
    {G : ℝ → ℝ≥0∞} (hG : Measurable G) (t : ℝ) :
    ∫⁻ z in phaseSpace ε N, G (density ε f₀ t z) = ∫⁻ z in phaseSpace ε N, G (f₀ z) :=
  (measurePreserving_flow hε (-t)).lintegral_comp (hG.comp hf)

/-- The same for functions `G` of any sign. -/
theorem integral_comp_density (hε : 0 < ε) {f₀ : State N → ℝ} (hf : Measurable f₀) {G : ℝ → ℝ}
    (hG : Measurable G) (t : ℝ) :
    ∫ z in phaseSpace ε N, G (density ε f₀ t z) = ∫ z in phaseSpace ε N, G (f₀ z) := by
  have h := measurePreserving_flow (N := N) hε (-t)
  conv_rhs => rw [← h.map_eq]
  exact (integral_map h.measurable.aemeasurable
    (hG.comp hf).aestronglyMeasurable).symm

/-- **The total probability is conserved.** -/
theorem integral_density (hε : 0 < ε) {f₀ : State N → ℝ} (hf : Measurable f₀) (t : ℝ) :
    ∫ z in phaseSpace ε N, density ε f₀ t z = ∫ z in phaseSpace ε N, f₀ z :=
  integral_comp_density hε hf measurable_id t

/-- **The entropy `-∫ f_t log f_t` of the density on the phase space of all spheres is
constant.** -/
theorem entropy_density (hε : 0 < ε) {f₀ : State N → ℝ} (hf : Measurable f₀) (t : ℝ) :
    ∫ z in phaseSpace ε N, negMulLog (density ε f₀ t z)
      = ∫ z in phaseSpace ε N, negMulLog (f₀ z) :=
  integral_comp_density hε hf continuous_negMulLog.measurable t

/-! ## Exchange of the spheres -/

theorem measurePreserving_comp_perm (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun z : State N => z ∘ σ) volume volume := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin N => Particle) σ.symm
  convert h using 1
  funext z i
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  simp

/-- The flow commutes with the exchange of spheres. -/
theorem ae_flow_comp_perm (hε : 0 < ε) (σ : Equiv.Perm (Fin N)) (t : ℝ) :
    ∀ᵐ z : State N, z ∈ phaseSpace ε N → flow ε t (z ∘ σ) = flow ε t z ∘ σ := by
  have h := (measurePreserving_comp_perm σ).quasiMeasurePreserving.ae
    (ae_flow_eq_motion (N := N) hε t)
  filter_upwards [ae_exists_isEternalMotion (N := N) hε, ae_flow_eq_motion (N := N) hε t, h]
    with z hA h1 h2 hD
  obtain ⟨x, v, hm, h0, -⟩ := hA hD
  have hm' : IsEternalMotion ε (fun r => x r ∘ σ) (fun r => v r ∘ σ) := fun a T =>
    (hm a T).comp_perm σ
  have hD' : z ∘ σ ∈ phaseSpace ε N := fun i j hij => hD _ _ (σ.injective.ne hij)
  have h3 := h2 hD' _ _ hm' fun i => h0 (σ i)
  funext i
  show _ = flow ε t z (σ i)
  rw [h3.1 i, (h1 hD x v hm h0).1 (σ i)]
  rfl

/-- **A density that is symmetric under the exchange of the spheres stays so.** -/
theorem density_comp_perm {α : Type*} (hε : 0 < ε) {f₀ : State N → α}
    (hf : ∀ (σ : Equiv.Perm (Fin N)) z, f₀ (z ∘ σ) = f₀ z) (σ : Equiv.Perm (Fin N)) (t : ℝ) :
    ∀ᵐ z : State N, z ∈ phaseSpace ε N → density ε f₀ t (z ∘ σ) = density ε f₀ t z := by
  refine (ae_flow_comp_perm (N := N) hε σ (-t)).mono fun z h hD => ?_
  rw [density, density, h hD, hf]

/-! ## Equilibrium -/

/-- **The canonical distribution** at the inverse temperature `β`: the density
`exp(-β ∑ |v_i|²/2)` on the states without overlap. Its total mass is infinite. -/
noncomputable def canonicalMeasure (ε : ℝ) (N : ℕ) (β : ℝ) : Measure (State N) :=
  (volume.restrict (phaseSpace ε N)).withDensity fun z =>
    ENNReal.ofReal (exp (-β * (∑ i, radiusSq (z i).2) / 2))

/-- The kinetic energy is conserved by the flow. -/
theorem ae_sum_radiusSq_flow (hε : 0 < ε) (t : ℝ) :
    ∀ᵐ z : State N, z ∈ phaseSpace ε N →
      ∑ i, radiusSq (flow ε t z i).2 = ∑ i, radiusSq (z i).2 := by
  filter_upwards [ae_exists_isEternalMotion (N := N) hε, ae_flow_eq_motion (N := N) hε t]
    with z hA h hD
  obtain ⟨x, v, hm, h0, -⟩ := hA hD
  have h1 := (h hD x v hm h0).1
  have hwin := hm (-|t|) (2 * |t|)
  have ha : |t| ∈ Icc (0 : ℝ) (2 * |t|) := ⟨abs_nonneg t, by linarith [abs_nonneg t]⟩
  have hb : |t| + t ∈ Icc (0 : ℝ) (2 * |t|) :=
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have e1 := hwin.sum_radiusSq_velocity ha
  have e2 := hwin.sum_radiusSq_velocity hb
  simp only [neg_add_cancel, neg_add_cancel_left] at e1 e2
  calc ∑ i, radiusSq (flow ε t z i).2 = ∑ i, radiusSq (v t i) := by
        simp only [h1]
    _ = ∑ i, radiusSq (v 0 i) := e2.trans e1.symm
    _ = ∑ i, radiusSq (z i).2 := Finset.sum_congr rfl fun i _ => by
        rw [← congrArg Prod.snd (h0 i)]

/-- **The canonical distribution is invariant** under the flow. -/
theorem measurePreserving_flow_canonicalMeasure (hε : 0 < ε) (β t : ℝ) :
    MeasurePreserving (flow (N := N) ε t) (canonicalMeasure ε N β) (canonicalMeasure ε N β) := by
  set ρ : State N → ℝ≥0∞ := fun z => ENNReal.ofReal (exp (-β * (∑ i, radiusSq (z i).2) / 2))
    with hρ
  have hρm : Measurable ρ := by
    have h : Measurable fun z : State N => ∑ i, radiusSq (z i).2 :=
      Finset.measurable_sum _ fun i _ =>
        continuous_radiusSq.measurable.comp (measurable_snd.comp (measurable_pi_apply i))
    exact ((h.const_mul (-β)).div_const 2).exp.ennreal_ofReal
  have hmp := measurePreserving_flow (N := N) hε t
  have hinv : ∀ᵐ z ∂volume.restrict (phaseSpace ε N), ρ (flow ε t z) = ρ z := by
    rw [ae_restrict_iff' (measurableSet_phaseSpace ε N)]
    refine (ae_sum_radiusSq_flow (N := N) hε t).mono fun z h hD => ?_
    simp only [hρ, h hD]
  refine ⟨measurable_flow ε t, Measure.ext fun E hE => ?_⟩
  change Measure.map (flow ε t) ((volume.restrict (phaseSpace ε N)).withDensity ρ) E
    = (volume.restrict (phaseSpace ε N)).withDensity ρ E
  rw [Measure.map_apply (measurable_flow ε t) hE, withDensity_apply _ (measurable_flow ε t hE),
    withDensity_apply _ hE, ← lintegral_indicator (measurable_flow ε t hE),
    ← lintegral_indicator hE, ← hmp.lintegral_comp (hρm.indicator hE)]
  refine lintegral_congr_ae (hinv.mono fun z h => ?_)
  show (flow ε t ⁻¹' E).indicator ρ z = E.indicator ρ (flow ε t z)
  by_cases hz : flow ε t z ∈ E
  · rw [indicator_of_mem (show z ∈ flow ε t ⁻¹' E from hz), indicator_of_mem hz, h]
  · rw [indicator_of_notMem (show z ∉ flow ε t ⁻¹' E from hz), indicator_of_notMem hz]

end PhysicsMath.StatisticalMechanics.HardSpheres
