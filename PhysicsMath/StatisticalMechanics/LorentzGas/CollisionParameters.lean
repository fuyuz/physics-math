module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PhysicsMath.Mathematics.PoissonConfigurations
public import PhysicsMath.StatisticalMechanics.LorentzGas.Genericity

/-!
# The collisions of a particle with randomly placed spheres

The first step of Gallavotti's theorem (`Convergence.lean`): the law of the centres of the spheres
near the particle, the states that Newton's equations determine for given centres, and the map from
the times and directions of `n` collisions to the centres of the spheres that are hit.

## Physical assumptions
Those of `Postulates.lean`: a particle among fixed hard spheres (`IsBilliardMotion`). The Poisson
distribution of the centres is an input.

## Main definitions
- `obstacleLaw λ ε y R`: the centres within the distance `R` of `y`
- `AgreesWithNewton`: a function of the configuration that gives the state at the time `t`
  whenever the equations of motion determine it
- `IsRegular`: the configurations with one collision per sphere
- `goodCentres`: the centres that produce a given number of collisions

## Main results
- `isBilliardMotion_inter_iff`: only the centres within `|w| t + ε` of `y` matter

## References
- G. Gallavotti, *Divergences and the approach to equilibrium in the Lorentz and the wind-tree
  models*, Phys. Rev. **185** (1969) 308
-/

@[expose] public section

open MeasureTheory Set Filter Real PhysicsMath.Mathematics
open scoped ENNReal Topology

namespace PhysicsMath.StatisticalMechanics.LorentzGas

variable {lam ε t R : ℝ} {y w : Space3} {n N : ℕ}

/-! ## The random spheres -/

/-- The points within the distance `R` of `y`. -/
def obstacleRegion (y : Space3) (R : ℝ) : Set Space3 := {c | radius (c - y) ≤ R}

theorem measurableSet_obstacleRegion (y : Space3) (R : ℝ) :
    MeasurableSet (obstacleRegion y R) :=
  (isClosed_le (continuous_radius_space3.comp (by fun_prop : Continuous fun c : Space3 => c - y))
    continuous_const).measurableSet

theorem volume_obstacleRegion_lt_top (y : Space3) (R : ℝ) : volume (obstacleRegion y R) < ∞ := by
  refine lt_of_le_of_lt (measure_mono (t := Metric.closedBall y R) fun c hc => ?_)
    measure_closedBall_lt_top
  have hR : 0 ≤ R := (radius_nonneg _).trans hc
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hR]
  intro i
  refine le_trans ?_ hc
  rw [radius, Real.norm_eq_abs, ← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (Finset.single_le_sum (f := fun j => (c - y) j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-- The intensity measure of the centres: `λ ε⁻²` per volume. -/
noncomputable def obstacleIntensity (lam ε : ℝ) (y : Space3) (R : ℝ) : Measure Space3 :=
  ENNReal.ofReal (lam * (ε ^ 2)⁻¹) • volume.restrict (obstacleRegion y R)

instance : IsFiniteMeasure (obstacleIntensity lam ε y R) := by
  have : Fact (volume (obstacleRegion y R) < ∞) := ⟨volume_obstacleRegion_lt_top y R⟩
  unfold obstacleIntensity
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

/-- **The random spheres**: the centres within the distance `R` of `y` form a Poisson process of
intensity `λ ε⁻²`. -/
noncomputable def obstacleLaw (lam ε : ℝ) (y : Space3) (R : ℝ) :
    Measure (Configuration Space3) :=
  poissonProcess (obstacleIntensity lam ε y R)

instance : IsProbabilityMeasure (obstacleLaw lam ε y R) := by
  unfold obstacleLaw; infer_instance

/-- The centres in a smaller region have the law of the smaller region. -/
theorem map_restrictConfiguration_obstacleLaw {R' : ℝ} (h : R' ≤ R) :
    (obstacleLaw lam ε y R).map (restrictConfiguration (obstacleRegion y R'))
      = obstacleLaw lam ε y R' := by
  rw [obstacleLaw, map_restrictConfiguration _ (measurableSet_obstacleRegion _ _), obstacleLaw]
  unfold obstacleIntensity
  rw [Measure.restrict_smul, Measure.restrict_restrict (measurableSet_obstacleRegion _ _),
    inter_eq_left.2 (show obstacleRegion y R' ⊆ obstacleRegion y R from
      fun c (hc : radius (c - y) ≤ R') => show radius (c - y) ≤ R from hc.trans h)]

/-! ## The motion in a random configuration -/

/-- The particle moves with a speed at most `|w|`. -/
theorem IsBilliardMotion.radius_sub_le {C : Set Space3} {x v : ℝ → Space3}
    (h : IsBilliardMotion ε C t x v) (hv : v 0 = w) {τ : ℝ} (hτ : τ ∈ Icc 0 t) :
    radius (x τ - x 0) ≤ radius w * τ := by
  set X : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => WithLp.toLp 2 (x s) with hX
  have hc : Continuous (WithLp.toLp 2 : Space3 → EuclideanSpace ℝ (Fin 3)) :=
    PiLp.continuous_toLp 2 _
  have hXc : ContinuousOn X (Icc 0 t) := hc.comp_continuousOn h.continuousOn
  have hderiv : ∀ s ∈ Ico 0 t, HasDerivWithinAt X (WithLp.toLp 2 (v s)) (Ici s) s := by
    intro s hs
    have hline : HasDerivWithinAt
        (fun r => X s + (r - s) • (WithLp.toLp 2 (v s) : EuclideanSpace ℝ (Fin 3)))
        (WithLp.toLp 2 (v s)) (Ici s) s := by
      have := (((hasDerivAt_id s).sub_const s).smul_const
        (WithLp.toLp 2 (v s) : EuclideanSpace ℝ (Fin 3))).const_add (X s)
      rw [one_smul] at this
      exact this.hasDerivWithinAt
    refine hline.congr_of_eventuallyEq_of_mem ?_ self_mem_Ici
    refine (h.free_after s hs).mono fun r hr => ?_
    simp only [hX, hr.2, WithLp.toLp_add, WithLp.toLp_smul]
  have hbound : ∀ s ∈ Ico 0 t, ‖(WithLp.toLp 2 (v s) : EuclideanSpace ℝ (Fin 3))‖ ≤ radius w := by
    intro s hs
    rw [← radius_eq_norm, radius, h.radiusSq_velocity (Ico_subset_Icc_self hs), hv, ← radius]
  have := norm_image_sub_le_of_norm_deriv_right_le_segment hXc hderiv hbound τ hτ
  rwa [hX, sub_zero, ← WithLp.toLp_sub, ← radius_eq_norm] at this

/-- **Only the centres near the initial point matter**: a sphere whose centre is farther than
`|w| t + ε` from it is never reached. -/
theorem isBilliardMotion_inter_iff {C : Set Space3} {x v : ℝ → Space3} (hε : 0 ≤ ε)
    (hx : x 0 = y) (hv : v 0 = w) {B : Set Space3}
    (hB : obstacleRegion y (radius w * t + ε) ⊆ B) :
    IsBilliardMotion ε (C ∩ B) t x v ↔ IsBilliardMotion ε C t x v := by
  -- a motion of either kind keeps strictly away from the far spheres
  have hfar : ∀ {C' : Set Space3}, IsBilliardMotion ε C' t x v → ∀ τ ∈ Icc 0 t, ∀ c ∉ B,
      ε ^ 2 < radiusSq (x τ - c) := by
    intro C' h τ hτ c hc
    have h1 : radius w * t + ε < radius (c - y) := not_le.1 fun h => hc (hB h)
    have h2 := h.radius_sub_le hv hτ
    rw [hx] at h2
    have h3 : radius w * τ ≤ radius w * t := mul_le_mul_of_nonneg_left hτ.2 (radius_nonneg w)
    have h4 := radius_add_le (c - x τ) (x τ - y)
    rw [sub_add_sub_cancel, radius_sub_comm c (x τ)] at h4
    have h5 : ε < radius (x τ - c) := by linarith
    rw [← radius_sq]
    exact pow_lt_pow_left₀ h5 hε two_ne_zero
  have hmem : ∀ {C' : Set Space3}, IsBilliardMotion ε C' t x v → ∀ τ ∈ Icc 0 t, ∀ c ∈ C,
      radiusSq (x τ - c) = ε ^ 2 → c ∈ C ∩ B := by
    intro C' h τ hτ c hc hct
    exact ⟨hc, by_contra fun hcB => (hfar h τ hτ c hcB).ne' hct⟩
  have hIoc : ∀ τ ∈ Ioc 0 t, τ ∈ Icc 0 t := fun τ hτ => Ioc_subset_Icc_self hτ
  constructor
  · intro h
    refine ⟨fun τ hτ c hc => ?_, h.free_after, h.free_before,
      fun τ hτ u hu hfree => ?_, fun τ hτ u hu c hc hct hone => ?_, h.energy,
      fun ht c hc hct => ?_⟩
    · by_cases hcB : c ∈ B
      · exact h.outside τ hτ c ⟨hc, hcB⟩
      · exact (hfar h τ hτ c hcB).le
    · exact h.velocity_of_no_contact τ hτ u hu fun c hc => hfree c hc.1
    · exact h.momentum_transfer τ hτ u hu c (hmem h τ (hIoc τ hτ) c hc hct) hct
        fun c' hc' => hone c' hc'.1
    · exact h.leaves_end ht c (hmem h t ⟨ht.le, le_rfl⟩ c hc hct) hct
  · intro h
    refine ⟨fun τ hτ c hc => h.outside τ hτ c hc.1, h.free_after, h.free_before,
      fun τ hτ u hu hfree => ?_, fun τ hτ u hu c hc hct hone => ?_, h.energy,
      fun ht c hc hct => h.leaves_end ht c hc.1 hct⟩
    · refine h.velocity_of_no_contact τ hτ u hu fun c hc hct => ?_
      exact hfree c (hmem h τ (hIoc τ hτ) c hc hct) hct
    · exact h.momentum_transfer τ hτ u hu c hc.1 hct fun c' hc' hct' =>
        hone c' (hmem h τ (hIoc τ hτ) c' hc' hct') hct'

/-- `F` gives the position and velocity at the time `t` of the particle that starts at `y` with
the velocity `w` among the spheres of the configuration, **whenever Newton's equations determine
them**: there is a motion and all motions agree at the time `t`. Elsewhere `F` is arbitrary. -/
def AgreesWithNewton (ε : ℝ) (y w : Space3) (t : ℝ)
    (F : Configuration Space3 → Space3 × Space3) : Prop :=
  ∀ (c : Configuration Space3) (x v : ℝ → Space3), IsBilliardMotion ε (range c.2) t x v →
    x 0 = y → v 0 = w →
    (∀ x' v' : ℝ → Space3, IsBilliardMotion ε (range c.2) t x' v' → x' 0 = y → v' 0 = w →
      x' t = x t ∧ v' t = v t) →
    F c = (x t, v t)

theorem exists_agreesWithNewton (ε : ℝ) (y w : Space3) (t : ℝ) :
    ∃ F, AgreesWithNewton ε y w t F := by
  classical
  refine ⟨fun c => if h : ∃ z : Space3 × Space3, ∀ x v : ℝ → Space3,
    IsBilliardMotion ε (range c.2) t x v → x 0 = y → v 0 = w → (x t, v t) = z then h.choose
    else 0, fun c x v h hx hv huniq => ?_⟩
  have hex : ∃ z : Space3 × Space3, ∀ x v : ℝ → Space3,
      IsBilliardMotion ε (range c.2) t x v → x 0 = y → v 0 = w → (x t, v t) = z :=
    ⟨(x t, v t), fun x' v' h' hx' hv' => Prod.ext (huniq x' v' h' hx' hv').1
      (huniq x' v' h' hx' hv').2⟩
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact (hex.choose_spec x v h hx hv).symm

/-- In the configuration the particle hits `n` spheres, once each, and no other sphere gets in the
way: the collision sequence is `p`, and `e` lists the spheres in the order in which they are hit. -/
structure IsCollisionSequence (ε : ℝ) (y w : Space3) (t : ℝ) (c : Configuration Space3) (n : ℕ)
    (p : Collisions n) (e : Fin n ↪ Fin c.1) : Prop where
  /-- The durations and normals are possible. -/
  admissible : IsAdmissible n p w t
  /-- The spheres of the sequence do not interfere. -/
  good : IsGoodPath ε n p y w t
  /-- These spheres are part of the configuration. -/
  centres_eq : c.2 ∘ e = centres ε n p y w
  /-- The other spheres keep away from the path. -/
  others : ∀ i, i ∉ range e → AvoidsPath ε n p y w t (c.2 i)

/-- A configuration in which the particle hits each sphere at most once, without interference. -/
def IsRegular (ε : ℝ) (y w : Space3) (t : ℝ) (c : Configuration Space3) : Prop :=
  ∃ (n : ℕ) (p : Collisions n) (e : Fin n ↪ Fin c.1), IsCollisionSequence ε y w t c n p e

variable {c : Configuration Space3} {p : Collisions n} {e : Fin n ↪ Fin c.1}

theorem IsCollisionSequence.isClearPath (hε : 0 < ε)
    (h : IsCollisionSequence ε y w t c n p e) :
    IsClearPath ε (range c.2) n p y w t := by
  refine h.good.isClearPath hε h.admissible ?_ fun d hd => ?_
  · rw [← h.centres_eq]
    exact range_comp_subset_range _ _
  · obtain ⟨i, rfl⟩ := hd
    by_cases hi : i ∈ range e
    · obtain ⟨j, rfl⟩ := hi
      exact Or.inl ⟨j, (congrFun h.centres_eq j).symm⟩
    · exact Or.inr (h.others i hi)

theorem IsCollisionSequence.outside (hε : 0 < ε) (h : IsCollisionSequence ε y w t c n p e) :
    ∀ d ∈ range c.2, ε ^ 2 ≤ radiusSq (y - d) := by
  rintro d ⟨i, rfl⟩
  refine le_of_lt ?_
  by_cases hi : i ∈ range e
  · obtain ⟨j, rfl⟩ := hi
    rw [show c.2 (e j) = centres ε n p y w j from congrFun h.centres_eq j]
    exact h.good.lt_radiusSq_sub_centres hε h.admissible j
  · have ha := h.others i hi
    cases n with
    | zero => simpa [AvoidsPath, SegmentClear] using ha 0 ⟨le_rfl, zero_le_one⟩
    | succ n => simpa using ha.1 0 ⟨le_rfl, zero_le_one⟩

/-- In a regular configuration Newton's equations have exactly one solution. -/
theorem IsCollisionSequence.motion (hε : 0 < ε) (ht : 0 ≤ t)
    (h : IsCollisionSequence ε y w t c n p e) :
    IsBilliardMotion ε (range c.2) t (fun s => (pathState n p y w s).1)
        (fun s => (pathState n p y w s).2)
      ∧ pathState n p y w 0 = (y, w)
      ∧ ∀ x v : ℝ → Space3, IsBilliardMotion ε (range c.2) t x v → x 0 = y → v 0 = w →
        ∀ s ∈ Icc 0 t, (x s, v s) = pathState n p y w s :=
  ⟨(h.isClearPath hε).isBilliardMotion hε ht (h.outside hε),
    pathState_zero_time (h.isClearPath hε),
    fun _ _ hm hx hv => (h.isClearPath hε).eq_pathState hε hm hx hv⟩

theorem IsRegular.exists_unique_motion (hε : 0 < ε) (ht : 0 ≤ t) (h : IsRegular ε y w t c) :
    ∃ x v : ℝ → Space3, IsBilliardMotion ε (range c.2) t x v ∧ x 0 = y ∧ v 0 = w ∧
      ∀ x' v' : ℝ → Space3, IsBilliardMotion ε (range c.2) t x' v' → x' 0 = y → v' 0 = w →
        ∀ s ∈ Icc 0 t, x' s = x s ∧ v' s = v s := by
  obtain ⟨n, p, e, h⟩ := h
  obtain ⟨h1, h2, h3⟩ := h.motion hε ht
  refine ⟨_, _, h1, congrArg Prod.fst h2, congrArg Prod.snd h2, fun x v hm hx hv s hs => ?_⟩
  have := h3 x v hm hx hv s hs
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem AgreesWithNewton.eq_pathState {F : Configuration Space3 → Space3 × Space3}
    (hF : AgreesWithNewton ε y w t F) (hε : 0 < ε) (ht : 0 ≤ t)
    (h : IsCollisionSequence ε y w t c n p e) : F c = pathState n p y w t := by
  obtain ⟨h1, h2, h3⟩ := h.motion hε ht
  refine hF c _ _ h1 (congrArg Prod.fst h2) (congrArg Prod.snd h2) fun x v hm hx hv => ?_
  have := h3 x v hm hx hv t ⟨ht, le_rfl⟩
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- There is only one collision sequence in a configuration. -/
theorem IsCollisionSequence.unique (hε : 0 < ε) {n' : ℕ} {p' : Collisions n'}
    {e' : Fin n' ↪ Fin c.1} (h : IsCollisionSequence ε y w t c n p e)
    (h' : IsCollisionSequence ε y w t c n' p' e') :
    (⟨n, p, e⟩ : Σ n, Collisions n × (Fin n ↪ Fin c.1)) = ⟨n', p', e'⟩ := by
  obtain ⟨hn, hp⟩ := Sigma.mk.inj_iff.1
    (isClearPath_unique hε (h.isClearPath hε) (h'.isClearPath hε))
  subst hn
  obtain rfl := eq_of_heq hp
  suffices e = e' by rw [this]
  refine DFunLike.ext _ _ fun j => ?_
  by_contra hne
  have hj : e j ∉ range e' := by
    rintro ⟨k, hk⟩
    have h1 : centres ε n p y w k = centres ε n p y w j := by
      rw [← congrFun h'.centres_eq k, ← congrFun h.centres_eq j]
      exact congrArg c.2 hk
    exact hne (hk.symm.trans (congrArg e' (injective_centres h.admissible h.good h1)))
  have h1 := h'.others _ hj
  rw [show c.2 (e j) = centres ε n p y w j from congrFun h.centres_eq j] at h1
  exact not_avoidsPath_centres h.admissible j h1

/-! ## The collision parameters as functions of the centres -/

/-- The admissible and good collision sequences. -/
def goodCollisions (ε : ℝ) (y w : Space3) (t : ℝ) (n : ℕ) : Set (Collisions n) :=
  {p | IsAdmissible n p w t ∧ IsGoodPath ε n p y w t}

theorem measurableSet_goodCollisions (ε : ℝ) (y w : Space3) (t : ℝ) (n : ℕ) :
    MeasurableSet (goodCollisions ε y w t n) :=
  (measurableSet_isAdmissible n measurable_id measurable_const measurable_const).inter
    (measurableSet_isGoodPath ε n measurable_id measurable_const measurable_const
      measurable_const)

theorem measurableEmbedding_centres (hε : 0 < ε) (y w : Space3) (t : ℝ) (n : ℕ) :
    MeasurableEmbedding fun p : goodCollisions ε y w t n => centres ε n p.1 y w := by
  have := (measurableSet_goodCollisions ε y w t n).standardBorel
  refine Measurable.measurableEmbedding
    ((measurable_centres ε n measurable_id measurable_const measurable_const).comp
      measurable_subtypeVal) fun p q h => Subtype.ext ?_
  exact injOn_centres hε n y w t p.2.1 q.2.1 h

/-- The collision sequence that the centres `d` produce. -/
noncomputable def collisionsOf (ε : ℝ) (y w : Space3) (t : ℝ) (n : ℕ) (d : Fin n → Space3) :
    Collisions n :=
  Function.extend (fun p : goodCollisions ε y w t n => centres ε n p.1 y w) Subtype.val
    (fun _ => 0) d

theorem collisionsOf_centres (hε : 0 < ε) (hp : p ∈ goodCollisions ε y w t n) :
    collisionsOf ε y w t n (centres ε n p y w) = p :=
  (measurableEmbedding_centres hε y w t n).injective.extend_apply _ _ ⟨p, hp⟩

theorem measurable_collisionsOf (hε : 0 < ε) (y w : Space3) (t : ℝ) (n : ℕ) :
    Measurable (collisionsOf ε y w t n) :=
  (measurableEmbedding_centres hε y w t n).measurable_extend measurable_subtypeVal
    measurable_const

/-- The centres that come from a good collision sequence. -/
noncomputable def goodCentres (ε : ℝ) (y w : Space3) (t : ℝ) (n : ℕ) : Set (Fin n → Space3) :=
  range fun p : goodCollisions ε y w t n => centres ε n p.1 y w

theorem measurableSet_goodCentres (hε : 0 < ε) (y w : Space3) (t : ℝ) (n : ℕ) :
    MeasurableSet (goodCentres ε y w t n) :=
  (measurableEmbedding_centres hε y w t n).measurableSet_range

/-- The region that the other spheres have to avoid. -/
def forbidden (ε : ℝ) (y w : Space3) (t : ℝ) (n : ℕ) (d : Fin n → Space3) : Set Space3 :=
  {x | ¬AvoidsPath ε n (collisionsOf ε y w t n d) y w t x}

theorem measurableSet_forbidden (hε : 0 < ε) (y w : Space3) (t : ℝ) (n : ℕ) :
    MeasurableSet {q : (Fin n → Space3) × Space3 | q.2 ∈ forbidden ε y w t n q.1} :=
  (measurableSet_avoidsPath ε n ((measurable_collisionsOf hε y w t n).comp measurable_fst)
    measurable_const measurable_const measurable_const measurable_snd).compl

theorem isCollisionSequence_iff (hε : 0 < ε) :
    (∃ p, IsCollisionSequence ε y w t c n p e) ↔ c.2 ∘ e ∈ goodCentres ε y w t n ∧
      ∀ i, i ∉ range e → c.2 i ∉ forbidden ε y w t n (c.2 ∘ e) := by
  constructor
  · rintro ⟨p, h⟩
    have hp : p ∈ goodCollisions ε y w t n := ⟨h.admissible, h.good⟩
    refine ⟨⟨⟨p, hp⟩, h.centres_eq.symm⟩, fun i hi hmem => hmem ?_⟩
    rw [h.centres_eq, collisionsOf_centres hε hp]
    exact h.others i hi
  · rintro ⟨⟨⟨p, hp⟩, h⟩, hothers⟩
    refine ⟨p, hp.1, hp.2, h.symm, fun i hi => ?_⟩
    have := hothers i hi
    rw [← h, forbidden, collisionsOf_centres hε hp] at this
    exact not_not.1 this

theorem measurableSet_isRegular (hε : 0 < ε) (y w : Space3) (t : ℝ) :
    MeasurableSet {c : Configuration Space3 | IsRegular ε y w t c} := by
  refine MeasurableSpace.measurableSet_iInf.2 fun N => ?_
  change MeasurableSet {d : Fin N → Space3 | IsRegular ε y w t ⟨N, d⟩}
  have h : {d : Fin N → Space3 | IsRegular ε y w t ⟨N, d⟩}
      = ⋃ (n : ℕ) (e : Fin n ↪ Fin N), {d | d ∘ e ∈ goodCentres ε y w t n}
        ∩ ⋂ (i : Fin N) (_ : i ∉ range e), {d | d i ∈ forbidden ε y w t n (d ∘ e)}ᶜ := by
    ext d
    simp only [mem_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨n, p, e, h⟩
      exact ⟨n, e, (isCollisionSequence_iff (c := ⟨N, d⟩) hε).1 ⟨p, h⟩⟩
    · rintro ⟨n, e, h⟩
      obtain ⟨p, hp⟩ := (isCollisionSequence_iff (c := ⟨N, d⟩) hε).2 h
      exact ⟨n, p, e, hp⟩
  rw [h]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun e => ?_
  have he : Measurable fun d : Fin N → Space3 => d ∘ e :=
    measurable_pi_iff.2 fun j => measurable_pi_apply (e j)
  exact ((measurableSet_goodCentres hε y w t n).preimage he).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      ((measurableSet_forbidden hε y w t n).preimage (he.prodMk (measurable_pi_apply i))).compl)

end PhysicsMath.StatisticalMechanics.LorentzGas
