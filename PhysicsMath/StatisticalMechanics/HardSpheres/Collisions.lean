module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.JumpFunction
public import PhysicsMath.Mathematics.RandomTimes
public import PhysicsMath.StatisticalMechanics.HardSpheres.Trajectory

/-!
# The collisions along a motion of hard spheres

The times at which two given spheres touch are finitely many in every bounded interval, and sums
over them are measurable functions of the initial state. A test function `φ` of the states, which
may change in collisions, changes along the motion by the integral of its rate of change in free
flight plus its jumps at the collisions:

`φ(T_t z) - φ(z) = ∫₀ᵗ (∑ v_i·∇_{x_i} φ)(T_s z) ds + ∑_{s ∈ (0, t]} [φ(T_s z) - φ(T_{s-} z)]`.

## Physical assumptions
Those of `Postulates.lean` (`IsHardSphereMotion`).

## Main definitions
- `contactTimes ε i j z`: the times at which the spheres `i` and `j` of the motion from `z` touch
- `allContactTimes ε z`: the times at which some spheres touch

## Main results
- `finite_contactTimes`, `measurable_tsum_contactTimes`
- `sub_eq_integral_add_sum_collisions`: the change of a test function along the motion

## References
- C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*, Springer,
  1994
- I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, arXiv:1208.5753
-/

@[expose] public section

open MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology ENNReal ContDiff

namespace PhysicsMath.StatisticalMechanics.HardSpheres

variable {N : ℕ} {ε t : ℝ} {z : State N} {x v : ℝ → Fin N → Space3} {i j : Fin N}

/-! ## The times of contact -/

/-- The times at which the spheres `i` and `j` of the motion from the regular state `z` touch. -/
def contactTimes (ε : ℝ) (i j : Fin N) (z : State N) : Set ℝ :=
  {s | z ∈ regularSet ε N ∧ InContact ε (fun k => (trajectory ε s z k).1) i j}

/-- The times at which some spheres touch. -/
def allContactTimes (ε : ℝ) (z : State N) : Set ℝ :=
  {s | ∃ i j, s ∈ contactTimes ε i j z}

theorem mem_contactTimes_iff (hz : z ∈ regularSet ε N) (h : Follows ε z x v) {s : ℝ} :
    s ∈ contactTimes ε i j z ↔ InContact ε (x s) i j := by
  have e : (fun k => (trajectory ε s z k).1) = x s := by
    rw [trajectory_eq hz h]
    rfl
  rw [contactTimes, mem_ofPred_eq, e, and_iff_right hz]

theorem finite_contactTimes (ε : ℝ) (i j : Fin N) (z : State N) (a b : ℝ) :
    (contactTimes ε i j z ∩ Ioc a b).Finite := by
  by_cases hz : z ∈ regularSet ε N
  swap
  · exact finite_empty.subset fun s hs => hz hs.1.1
  obtain ⟨-, x, v, h⟩ := exists_follows_of_mem hz
  refine (h.finite (max |a| |b|)).subset fun s hs => ?_
  refine ⟨⟨?_, ?_⟩, i, j, (mem_contactTimes_iff hz h).1 hs.1⟩
  · have h1 := neg_abs_le a
    have h2 := le_max_left |a| |b|
    linarith [hs.2.1]
  · exact hs.2.2.trans ((le_abs_self b).trans (le_max_right _ _))

theorem finite_allContactTimes (ε : ℝ) (z : State N) (a b : ℝ) :
    (allContactTimes ε z ∩ Ioc a b).Finite := by
  have e : allContactTimes ε z ∩ Ioc a b = ⋃ i, ⋃ j, contactTimes ε i j z ∩ Ioc a b := by
    ext s
    simp [allContactTimes]
  rw [e]
  exact finite_iUnion fun i => finite_iUnion fun j => finite_contactTimes ε i j z a b

/-- The states with a contact of `i` and `j` in a time interval form a measurable set. -/
theorem measurableSet_contact_in (ε : ℝ) (i j : Fin N) (a b : ℝ) :
    MeasurableSet {z : State N | (contactTimes ε i j z ∩ Ioc a b).Nonempty} := by
  by_cases hij : i = j
  · have : {z : State N | (contactTimes ε i j z ∩ Ioc a b).Nonempty} = ∅ :=
      eq_empty_of_forall_notMem fun z ⟨s, hs⟩ => hs.1.2.1 hij
    rw [this]
    exact .empty
  -- the dense set of times in the closed intervals
  set K : ℕ → Set ℝ := fun m => Icc (a + 1 / ((m : ℝ) + 1)) b with hK
  set Q : ℕ → Set ℝ := fun m => insert b (range ((↑) : ℚ → ℝ) ∩ K m) ∩ K m with hQ
  obtain ⟨d, hd⟩ : ∃ d : State N → ℝ → ℝ, d = fun z s =>
      radiusSq ((trajectory ε s z i).1 - (trajectory ε s z j).1) := ⟨_, rfl⟩
  have hdm : ∀ s, Measurable fun z => d z s := by
    intro s
    have h : Measurable fun z : State N => trajectory ε s z :=
      Measurable.comp (g := fun p : ℝ × State N => trajectory ε p.1 p.2)
        (f := fun z : State N => (s, z)) (measurable_trajectory ε) measurable_prodMk_left
    have h' := Measurable.comp (g := fun y : State N => radiusSq ((y i).1 - (y j).1))
      (measurable_radiusSq_sub i j) h
    rw [hd]
    exact h'
  have key : {z : State N | (contactTimes ε i j z ∩ Ioc a b).Nonempty}
      = ⋃ m, regularSet ε N ∩ ⋂ l : ℕ, ⋃ q ∈ Q m, {z | d z q < ε ^ 2 + 1 / ((l : ℝ) + 1)} := by
    ext z
    by_cases hz : z ∈ regularSet ε N
    swap
    · have h0 : ¬(contactTimes ε i j z ∩ Ioc a b).Nonempty := fun ⟨s, hs⟩ => hz hs.1.1
      simp [h0, hz]
    obtain ⟨-, x, v, h⟩ := exists_follows_of_mem hz
    have ex : ∀ s, d z s = radiusSq (x s i - x s j) := by
      intro s
      simp only [hd, trajectory_eq hz h]
      rfl
    have hcont : Continuous (d z) := by
      have hx := h.motion.continuous
      simp only [funext ex]
      exact continuous_radiusSq.comp
        (((continuous_apply i).comp hx).sub ((continuous_apply j).comp hx))
    have hge : ∀ s, ε ^ 2 ≤ d z s := fun s => (ex s).symm ▸ h.motion.outside s hij
    have hcontact : ∀ s, s ∈ contactTimes ε i j z ↔ d z s = ε ^ 2 := by
      intro s
      rw [mem_contactTimes_iff hz h, ex]
      exact and_iff_right hij
    have hm : ∀ m, (∃ s ∈ K m, d z s = ε ^ 2)
        ↔ ∀ l : ℕ, ∃ q ∈ Q m, d z q < ε ^ 2 + 1 / ((l : ℝ) + 1) := by
      intro m
      refine exists_eq_iff_forall_exists_lt hcont isCompact_Icc inter_subset_right ?_
        fun s _ => hge s
      intro s hs
      rcases (hs.1.trans hs.2).lt_or_eq with hlt | heq
      · have h1 : K m ⊆ closure (Ioo (a + 1 / ((m : ℝ) + 1)) b
            ∩ range ((↑) : ℚ → ℝ)) := by
          have h2 := Rat.denseRange_cast.open_subset_closure_inter
            (isOpen_Ioo (a := a + 1 / ((m : ℝ) + 1)) (b := b))
          refine (closure_Ioo hlt.ne).symm.subset.trans ?_
          exact closure_minimal h2 isClosed_closure
        refine closure_mono (fun q hq => ?_) (h1 hs)
        have hqK : q ∈ K m := Ioo_subset_Icc_self hq.1
        exact ⟨mem_insert_of_mem _ ⟨hq.2, hqK⟩, hqK⟩
      · refine subset_closure ?_
        have hsb : s = b := le_antisymm hs.2 (heq ▸ hs.1)
        rw [hsb] at hs ⊢
        exact ⟨mem_insert _ _, hs⟩
    simp only [mem_iUnion, mem_inter_iff, mem_iInter, mem_ofPred_eq, hz, true_and, exists_prop]
    constructor
    · rintro ⟨s, hs, has, hsb⟩
      obtain ⟨m, hm'⟩ := exists_nat_one_div_lt (sub_pos.2 has)
      exact ⟨m, (hm m).1 ⟨s, ⟨by linarith, hsb⟩, (hcontact s).1 hs⟩⟩
    · rintro ⟨m, h'⟩
      obtain ⟨s, hs, hds⟩ := (hm m).2 h'
      have h2 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := Nat.one_div_pos_of_nat
      exact ⟨s, (hcontact s).2 hds, by linarith [hs.1], hs.2⟩
  rw [key]
  refine .iUnion fun m => (measurableSet_regularSet ε N).inter (.iInter fun l => ?_)
  have hQc : (Q m).Countable :=
    (((countable_range _).mono inter_subset_left).insert b).mono inter_subset_left
  exact .biUnion hQc fun q _ => measurableSet_lt (hdm q) measurable_const

/-- **A sum over the collisions of two spheres** is measurable. -/
theorem measurable_tsum_contactTimes (ε : ℝ) (i j : Fin N) {F : State N × ℝ → ℝ≥0∞}
    (hF : Measurable F) (a b : ℝ) :
    Measurable fun z => ∑' s : ↥(contactTimes ε i j z ∩ Ioc a b), F (z, s) :=
  measurable_tsum_times (finite_contactTimes ε i j) (measurableSet_contact_in ε i j) hF a b

/-! ## The change of a test function -/

/-- The rate of change in free flight of a `C¹` function is continuous. -/
theorem continuous_freeDerivative {φ : State N → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (freeDerivative φ) := by
  have h : Continuous fun z : State N => (fun i => ((z i).2, (0 : Space3)) : State N) := by
    fun_prop
  exact (hφ.continuous_fderiv one_ne_zero).clm_apply h

/-- What is integrated along the trajectory is measurable in the time and the state. -/
theorem measurable_freeDerivative_trajectory (ε : ℝ) {φ : State N → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Measurable fun p : ℝ × State N => freeDerivative φ (trajectory ε p.1 p.2) :=
  (continuous_freeDerivative hφ).measurable.comp (measurable_trajectory ε)

/-- The trajectory stays in a compact set during a bounded time. -/
private theorem exists_isCompact_trajectory (h : IsEternalMotion ε x v) (a b : ℝ) :
    ∃ K : Set (State N), IsCompact K ∧ ∀ s ∈ Icc a b, stateOf (x s) (v s) ∈ K := by
  set R : ℝ := √(∑ i, radiusSq (v 0 i)) with hR
  set V : Set (Fin N → Space3) := univ.pi fun _ => Metric.closedBall 0 R with hV
  have hVc : IsCompact V := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hstate : Continuous fun p : (Fin N → Space3) × (Fin N → Space3) => stateOf p.1 p.2 := by
    unfold stateOf
    fun_prop
  refine ⟨(fun p : (Fin N → Space3) × (Fin N → Space3) => stateOf p.1 p.2) ''
    ((x '' Icc a b) ×ˢ V), ((isCompact_Icc.image h.continuous).prod hVc).image hstate,
    fun s hs => ?_⟩
  refine ⟨(x s, v s), ⟨mem_image_of_mem _ hs, fun i _ => ?_⟩, rfl⟩
  rw [mem_closedBall_zero_iff]
  refine (norm_le_radius _).trans ?_
  rw [radius, hR]
  refine Real.sqrt_le_sqrt ?_
  rw [← h.sum_radiusSq_velocity s]
  exact Finset.single_le_sum (f := fun i => radiusSq (v s i)) (fun _ _ => radiusSq_nonneg _)
    (Finset.mem_univ i)

theorem intervalIntegrable_freeDerivative_trajectory (hz : z ∈ regularSet ε N)
    {φ : State N → ℝ} (hφ : ContDiff ℝ 1 φ) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => freeDerivative φ (trajectory ε s z)) volume 0 t := by
  obtain ⟨-, x, v, h⟩ := exists_follows_of_mem hz
  obtain ⟨K, hK, hmem⟩ := exists_isCompact_trajectory h.motion 0 t
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuous_freeDerivative hφ).continuousOn
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
  refine IntegrableOn.of_bound measure_Icc_lt_top ?_ C ?_
  · exact ((measurable_freeDerivative_trajectory ε hφ).comp
      (measurable_prodMk_right (y := z))).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Icc fun s hs => hC _ ?_
    rw [trajectory_eq hz h]
    exact hmem s hs

/-- **The change of a test function along the motion**, for every `C¹` function and every regular
state: the integral of the rate of change in free flight, plus the jumps at the finitely many
times of contact. -/
theorem sub_eq_integral_add_sum_collisions (hε : 0 < ε) (hz : z ∈ regularSet ε N)
    {φ : State N → ℝ} (hφ : ContDiff ℝ 1 φ) (ht : 0 ≤ t) :
    φ (trajectory ε t z) - φ z
      = (∫ s in (0 : ℝ)..t, freeDerivative φ (trajectory ε s z))
        + ∑ s ∈ (finite_allContactTimes ε z 0 t).toFinset,
          (φ (trajectory ε s z) - φ (incomingState ε s z)) := by
  obtain ⟨-, x, v, h⟩ := exists_follows_of_mem hz
  have hw := fun s => h.motion.exists_incoming s
  choose w hw using hw
  have htr : ∀ s, trajectory ε s z = stateOf (x s) (v s) := trajectory_eq hz h
  have hin : ∀ s, incomingState ε s z = stateOf (x s) (w s) := fun s =>
    incomingState_eq hz h (hw s)
  set F : ℝ → ℝ := fun s => φ (stateOf (x s) (v s)) with hF
  have hD : ∀ s, HasDerivWithinAt F (freeDerivative φ (stateOf (x s) (v s))) (Ici s) s := by
    intro s
    refine (hasDerivAt_free hφ (x s) (v s) s).hasDerivWithinAt.congr_of_eventuallyEq
      ((h.motion.eventually_ge s).mono fun r hr => ?_) ?_
    · simp only [hF, hr.1, hr.2]
    · simp only [hF, sub_self, zero_smul, add_zero]
  have hstate : Continuous fun p : (Fin N → Space3) × (Fin N → Space3) => stateOf p.1 p.2 := by
    unfold stateOf
    fun_prop
  have hl : ∀ s, Tendsto F (𝓝[<] s) (𝓝 (φ (stateOf (x s) (w s)))) := by
    intro s
    have hc : Continuous fun r : ℝ => φ (stateOf (x s + (r - s) • w s) (w s)) :=
      hφ.continuous.comp (hstate.comp (Continuous.prodMk (by fun_prop) continuous_const))
    have h1 := hc.tendsto s
    rw [sub_self, zero_smul, add_zero] at h1
    refine (h1.mono_left nhdsWithin_le_nhds).congr' ((hw s).mono fun r hr => ?_)
    simp only [hF, hr.1, hr.2]
  have htr0 : φ z = F 0 := by
    simp only [hF, h.init]
  have key := sub_eq_integral_add_sum_jumps (F := F)
    (Fl := fun s => φ (stateOf (x s) (w s)))
    (D := fun s => freeDerivative φ (stateOf (x s) (v s))) (a := 0) (b := t)
    (S := (finite_allContactTimes ε z 0 t).toFinset) ht
    (fun s hs => ((finite_allContactTimes ε z 0 t).mem_toFinset.1 hs).2)
    (fun s _ => hD s) (fun s _ => hl s) (fun s hs hns => ?_) ?_ (hD t).continuousWithinAt
  · simp only [htr, hin, htr0]
    exact key
  · have hno : ∀ i j, ¬InContact ε (x s) i j := by
      intro i j hc
      exact hns ((finite_allContactTimes ε z 0 t).mem_toFinset.2
        ⟨⟨i, j, (mem_contactTimes_iff hz h).2 hc⟩, hs⟩)
    have hv : v s = w s := by
      rw [h.motion.velocity_eq_afterCollisions hε (hw s) (h.binary s)]
      funext i
      unfold afterCollisions
      exact ite_eq_right (not_exists.2 (hno i))
    simp only [hF, hv]
  · simpa only [htr] using intervalIntegrable_freeDerivative_trajectory hz hφ ht

end PhysicsMath.StatisticalMechanics.HardSpheres
