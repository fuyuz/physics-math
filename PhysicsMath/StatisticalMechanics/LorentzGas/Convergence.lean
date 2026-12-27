module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PhysicsMath.Mathematics.PoissonConfigurations
public import PhysicsMath.StatisticalMechanics.LorentzGas.Genericity

/-!
# Gallavotti's theorem: from Newton's equations to the random flight

A point particle starts at `y` with the velocity `w ≠ 0` and moves among hard spheres of radius
`ε` whose centres are a Poisson process of intensity `λ ε⁻²` (`obstacleLaw`). In the
Boltzmann–Grad limit `ε → 0`, with the mean free path `1/(λπ)` fixed, the position and velocity at
the time `t` converge in law to those of the random flight (`flightLaw`).

The motion for given spheres is deterministic and reversible. The only randomness is in the
positions of the spheres, and no statistical independence of the particle from the spheres that it
is going to meet (molecular chaos) is assumed: it comes out of the limit.

The proof is Gallavotti's. The configurations in which the particle hits `n` spheres once each
and nothing else interferes have, in the limit, at least the probability of `n` collisions of the
random flight; these probabilities add up to one; so nothing else matters. No separate estimate of
recollisions is needed.

## Physical assumptions
Those of `Postulates.lean`: a particle among fixed hard spheres (`IsBilliardMotion`). The system
is described by the Poisson distribution of the centres, which is an input.

## Main definitions
- `obstacleLaw λ ε y R`: the centres within the distance `R` of `y`
- `AgreesWithNewton`: a function of the configuration that gives the state at the time `t`
  whenever the equations of motion determine it
- `IsRegular`, `regularState`: the configurations with one collision per sphere, and the state in
  them as a measurable function

## Main results
- `tendsto_lintegral_of_agreesWithNewton`, `tendsto_integral_of_agreesWithNewton`:
  **convergence to the random flight**, for every bounded measurable observable
- `IsRegular.exists_unique_motion`, `tendsto_obstacleLaw_isRegular`: with probability tending to
  one the motion exists and is unique
- `tendsto_integral_regularState`: the same for a measurable state
- `isBilliardMotion_inter_iff`: only the centres within `|w| t + ε` of `y` matter

## Not covered
See `Postulates.lean`. No rate of convergence is given.

## References
- G. Gallavotti, *Divergences and the approach to equilibrium in the Lorentz and the wind-tree
  models*, Phys. Rev. **185** (1969) 308
- H. Spohn, *The Lorentz process converges to a random flight process*, Commun. Math. Phys. **60**
  (1978) 277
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
    refine ⟨h.continuousOn, fun τ hτ c hc => ?_, h.free_after, h.free_before,
      fun τ hτ u hu hfree => ?_, fun τ hτ u hu c hc hct hone => ?_, h.energy,
      fun τ hτ c hc hct => ?_⟩
    · by_cases hcB : c ∈ B
      · exact h.outside τ hτ c ⟨hc, hcB⟩
      · exact (hfar h τ hτ c hcB).le
    · exact h.velocity_of_no_contact τ hτ u hu fun c hc => hfree c hc.1
    · exact h.momentum_transfer τ hτ u hu c (hmem h τ (hIoc τ hτ) c hc hct) hct
        fun c' hc' => hone c' hc'.1
    · exact h.leaves τ hτ c (hmem h τ (hIoc τ hτ) c hc hct) hct
  · intro h
    refine ⟨h.continuousOn, fun τ hτ c hc => h.outside τ hτ c hc.1, h.free_after, h.free_before,
      fun τ hτ u hu hfree => ?_, fun τ hτ u hu c hc hct hone => ?_, h.energy,
      fun τ hτ c hc hct => h.leaves τ hτ c hc.1 hct⟩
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

/-! ## The lower bound -/

/-- The centres of an admissible sequence lie within `|w| t + ε` of the initial point. -/
theorem radius_centres_sub_le (hε : 0 ≤ ε) (ha : IsAdmissible n p w t) (ht : 0 ≤ t)
    (i : Fin n) : radius (centres ε n p y w i - y) ≤ radius w * t + ε := by
  induction n generalizing y w t with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨hs, hm, -, ha'⟩ := ha
    have hsw : radius ((p 0).1 • w) = (p 0).1 * radius w := by
      rw [radius_smul, abs_of_pos hs.1]
    induction i using Fin.cases with
    | zero =>
      have h1 : centres ε (n + 1) p y w 0 - y = (p 0).1 • w + (-ε) • (p 0).2 := by
        simp only [centres, Fin.cons_zero, neg_smul]
        abel
      have h2 : radius (p 0).2 = 1 := by
        rw [radius, radiusSq_eq_dotProduct_self, hm, sqrt_one]
      refine h1 ▸ (radius_add_le _ _).trans ?_
      rw [hsw, radius_smul, abs_neg, abs_of_nonneg hε, h2, mul_one, mul_comm (radius w)]
      exact add_le_add (mul_le_mul_of_nonneg_right hs.2.le (radius_nonneg w)) le_rfl
    | succ j =>
      have h1 := ih (y := y + (p 0).1 • w) ha' (by linarith [hs.2]) j
      rw [radius_reflect hm] at h1
      have h2 : centres ε (n + 1) p y w j.succ - y
          = (p 0).1 • w + (centres ε n (Fin.tail p) (y + (p 0).1 • w) (reflect (p 0).2 w) j
            - (y + (p 0).1 • w)) := by
        simp only [centres, Fin.cons_succ]
        abel
      refine h2 ▸ (radius_add_le _ _).trans ?_
      rw [hsw]
      linear_combination h1

theorem collisionDensity_mul_pow {a b : ℝ} (hb : 0 ≤ b) (n : ℕ) (p : Collisions n) (w : Space3)
    (t : ℝ) : ENNReal.ofReal b ^ n * collisionDensity a n p w t
      = collisionDensity (b * a) n p w t := by
  induction n generalizing w t with
  | zero => simp [collisionDensity]
  | succ n ih =>
    simp only [collisionDensity, indicator_apply]
    split_ifs
    · rw [← ih, pow_succ, mul_assoc b, ENNReal.ofReal_mul hb]
      ring
    · exact mul_zero _

theorem flightWeight_eq_of_unit (hlam : 0 ≤ lam) (n : ℕ) (w : Space3) (t : ℝ)
    (p : Collisions n) (hp : ∀ i, (p i).2 ⬝ᵥ (p i).2 = 1) :
    flightWeight lam n p w t
      = {p | IsAdmissible n p w t}.indicator (fun p =>
          ENNReal.ofReal (exp (-(collisionRate lam w * t))) * collisionDensity lam n p w t) p := by
  induction n generalizing w t with
  | zero => simp [flightWeight, IsAdmissible, collisionDensity]
  | succ n ih =>
    have hm := hp 0
    have htail := ih (reflect (p 0).2 w) (t - (p 0).1) (Fin.tail p) fun i => hp i.succ
    by_cases hs : (p 0).1 ∈ Ioo 0 t
    swap
    · rw [indicator_of_notMem (show p ∉ {p | IsAdmissible (n + 1) p w t} from fun h => hs h.1)]
      simp [flightWeight, indicator_of_notMem hs]
    by_cases hwm : w ⬝ᵥ (p 0).2 < 0
    swap
    · rw [indicator_of_notMem (show p ∉ {p | IsAdmissible (n + 1) p w t} from
        fun h => hwm h.2.2.1)]
      simp only [flightWeight, indicator_of_mem hs]
      rw [ENNReal.ofReal_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos hlam (neg_nonpos.2 (not_lt.1 hwm))), zero_mul, zero_mul]
    have hexp : ENNReal.ofReal (exp (-(collisionRate lam w * (p 0).1)))
        * ENNReal.ofReal (exp (-(collisionRate lam w * (t - (p 0).1))))
        = ENNReal.ofReal (exp (-(collisionRate lam w * t))) := by
      rw [← ENNReal.ofReal_mul (exp_nonneg _), ← exp_add]
      congr 2
      ring
    rw [collisionRate_reflect hm] at htail
    simp only [flightWeight, indicator_of_mem hs, htail]
    by_cases ha : IsAdmissible n (Fin.tail p) (reflect (p 0).2 w) (t - (p 0).1)
    · have h1 : p ∈ {p | IsAdmissible (n + 1) p w t} := ⟨hs, hm, hwm, ha⟩
      have h2 : Fin.tail p ∈ {q | IsAdmissible n q (reflect (p 0).2 w) (t - (p 0).1)} := ha
      rw [indicator_of_mem h1, indicator_of_mem h2]
      simp only [collisionDensity, indicator_of_mem hs, ← hexp]
      ring
    · have h1 : p ∉ {p | IsAdmissible (n + 1) p w t} := fun h => ha h.2.2.2
      have h2 : Fin.tail p ∉ {q | IsAdmissible n q (reflect (p 0).2 w) (t - (p 0).1)} := ha
      rw [indicator_of_notMem h1, indicator_of_notMem h2, mul_zero]

/-- The density of the random flight is `e^{-λπ|w|t}` times the product of `λ (w·m)₋`. -/
theorem ae_flightWeight_eq (hlam : 0 ≤ lam) (n : ℕ) (w : Space3) (t : ℝ) :
    ∀ᵐ p ∂collisionMeasure n, flightWeight lam n p w t
      = {p | IsAdmissible n p w t}.indicator (fun p =>
          ENNReal.ofReal (exp (-(collisionRate lam w * t))) * collisionDensity lam n p w t) p := by
  have hunit : ∀ᵐ p ∂collisionMeasure n, ∀ i, (p i).2 ⬝ᵥ (p i).2 = 1 := by
    refine eventually_all.2 fun i => ?_
    refine (Measure.tendsto_eval_ae_ae (i := i)).eventually
      (p := fun q : ℝ × Space3 => q.2 ⬝ᵥ q.2 = 1) ?_
    exact Measure.quasiMeasurePreserving_snd.ae ae_dotProduct_self_eq_one
  filter_upwards [hunit] with p hp
  exact flightWeight_eq_of_unit hlam n w t p hp

/-- The contribution of the good collision sequences with `n` collisions for spheres of radius
`ε`, a lower bound for the expectation. -/
noncomputable def goodContribution (lam ε : ℝ) (y w : Space3) (t : ℝ) (n : ℕ)
    (f : Space3 × Space3 → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (-(lam * π * (2 * (n + 1) * ε))))
    * ∫⁻ p, (goodCollisions ε y w t n).indicator
        (fun p => flightWeight lam n p w t * f (pathState n p y w t)) p ∂collisionMeasure n

open Classical in
/-- The term of the spheres with the indices `e`, if they form a good collision sequence. -/
noncomputable def collisionTerm (ε : ℝ) (y w : Space3) (t : ℝ) (f : Space3 × Space3 → ℝ≥0∞)
    (c : Configuration Space3) (n : ℕ) (e : Fin n ↪ Fin c.1) : ℝ≥0∞ :=
  if ∀ i, i ∉ range e → c.2 i ∉ forbidden ε y w t n (c.2 ∘ e) then
    (goodCentres ε y w t n).indicator
      (fun d => f (pathState n (collisionsOf ε y w t n d) y w t)) (c.2 ∘ e)
  else 0

theorem collisionTerm_ne_zero (hε : 0 < ε) {f : Space3 × Space3 → ℝ≥0∞}
    (h : collisionTerm ε y w t f c n e ≠ 0) :
    ∃ p, IsCollisionSequence ε y w t c n p e ∧
      collisionTerm ε y w t f c n e = f (pathState n p y w t) := by
  unfold collisionTerm at h ⊢
  split_ifs at h ⊢ with h1
  swap
  · exact absurd rfl h
  have h2 := mem_of_indicator_ne_zero h
  obtain ⟨p, hp⟩ := (isCollisionSequence_iff hε).2 ⟨h2, h1⟩
  refine ⟨p, hp, ?_⟩
  rw [indicator_of_mem h2, hp.centres_eq, collisionsOf_centres hε ⟨hp.admissible, hp.good⟩]

theorem sum_collisionTerm_le (hε : 0 < ε) {f : Space3 × Space3 → ℝ≥0∞}
    {Φ : Configuration Space3 → ℝ≥0∞} {c : Configuration Space3}
    (hΦ : ∀ n p e, IsCollisionSequence ε y w t c n p e → f (pathState n p y w t) ≤ Φ c)
    (K : ℕ) :
    ∑ n ∈ Finset.range K, ∑ e : Fin n ↪ Fin c.1, collisionTerm ε y w t f c n e ≤ Φ c := by
  rw [Finset.sum_sigma']
  by_cases h : ∀ x ∈ (Finset.range K).sigma fun n => (Finset.univ : Finset (Fin n ↪ Fin c.1)),
      collisionTerm ε y w t f c x.1 x.2 = 0
  · rw [Finset.sum_eq_zero h]
    exact zero_le
  push Not at h
  obtain ⟨⟨n, e⟩, hx, hne⟩ := h
  obtain ⟨p, hp, heq⟩ := collisionTerm_ne_zero hε hne
  rw [Finset.sum_eq_single_of_mem _ hx, heq]
  · exact hΦ n p e hp
  · rintro ⟨n', e'⟩ - hne'
    by_contra h0
    obtain ⟨p', hp', -⟩ := collisionTerm_ne_zero hε h0
    have := hp.unique hε hp'
    obtain ⟨hn, h2⟩ := Sigma.mk.inj_iff.1 this
    subst hn
    exact hne' (congrArg _ (Prod.ext_iff.1 (eq_of_heq h2)).2.symm)

theorem Measure_pi_smul {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
    {k : ℝ≥0∞} (hk : k ≠ ∞) (n : ℕ) :
    Measure.pi (fun _ : Fin n => k • μ) = k ^ n • Measure.pi fun _ : Fin n => μ := by
  have : SigmaFinite (k • μ) := by
    lift k to NNReal using hk
    exact inferInstanceAs (SigmaFinite (k • μ))
  refine Measure.pi_eq fun s _ => ?_
  simp only [smul_apply, Measure.pi_pi, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- The bound for `n` collisions, from Mecke's formula and the change of variables. -/
theorem goodContribution_le_lintegral (hlam : 0 ≤ lam) (hε : 0 < ε) (hw : w ≠ 0) (ht : 0 ≤ t)
    (hR : radius w * t + ε ≤ R) (n : ℕ) {f : Space3 × Space3 → ℝ≥0∞} (hf : Measurable f) :
    goodContribution lam ε y w t n f
      ≤ ∫⁻ c, ∑ e : Fin n ↪ Fin c.1, collisionTerm ε y w t f c n e ∂obstacleLaw lam ε y R := by
  classical
  set k := lam * (ε ^ 2)⁻¹ with hk
  have hk0 : 0 ≤ k := mul_nonneg hlam (inv_nonneg.2 (sq_nonneg _))
  set G : (Fin n → Space3) → ℝ≥0∞ := (goodCentres ε y w t n).indicator
    (fun d => f (pathState n (collisionsOf ε y w t n d) y w t)) with hG
  have hGm : Measurable G :=
    (hf.comp (measurable_pathState_comp n (measurable_collisionsOf hε y w t n) measurable_const
      measurable_const measurable_const)).indicator (measurableSet_goodCentres hε y w t n)
  have hMecke := lintegral_sum_embedding (obstacleIntensity lam ε y R) hGm
    (T := forbidden ε y w t n) (measurableSet_forbidden hε y w t n)
  have hleft : ∫⁻ c, ∑ e : Fin n ↪ Fin c.1, collisionTerm ε y w t f c n e ∂obstacleLaw lam ε y R
      = ∫⁻ d, G d * ENNReal.ofReal
          (exp (-(obstacleIntensity lam ε y R (forbidden ε y w t n d)).toReal))
        ∂Measure.pi fun _ : Fin n => obstacleIntensity lam ε y R := by
    rw [← hMecke]
    rfl
  rw [hleft]
  -- the intensity measure
  set δ := ENNReal.ofReal (exp (-(lam * π * (radius w * t + 2 * (n + 1) * ε)))) with hδ
  have hsupp : ∀ d ∈ goodCentres ε y w t n, d ∈ univ.pi fun _ => obstacleRegion y R := by
    rintro d ⟨⟨p, hp⟩, rfl⟩ i -
    exact (radius_centres_sub_le hε.le hp.1 ht i).trans hR
  have hexp : ∀ d, G d * δ ≤ G d * ENNReal.ofReal
      (exp (-(obstacleIntensity lam ε y R (forbidden ε y w t n d)).toReal)) := by
    intro d
    by_cases hd : d ∈ goodCentres ε y w t n
    swap
    · rw [hG, indicator_of_notMem hd, zero_mul, zero_mul]
    obtain ⟨⟨p, hp⟩, hpd⟩ := hd
    dsimp only at hpd
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (neg_le_neg ?_))) _
    have hvol : volume (forbidden ε y w t n d)
        ≤ ENNReal.ofReal (π * ε ^ 2 * (radius w * t + 2 * (n + 1) * ε)) := by
      rw [← hpd, forbidden, collisionsOf_centres hε hp]
      exact volume_not_avoidsPath_le hε.le hp.1 ht
    have hC : 0 ≤ radius w * t + 2 * (n + 1) * ε :=
      add_nonneg (mul_nonneg (radius_nonneg w) ht) (mul_nonneg (by positivity) hε.le)
    have h1 : obstacleIntensity lam ε y R (forbidden ε y w t n d)
        ≤ ENNReal.ofReal (lam * π * (radius w * t + 2 * (n + 1) * ε)) := by
      rw [obstacleIntensity, smul_apply, smul_eq_mul, ← hk]
      refine (mul_le_mul_right ((Measure.restrict_apply_le _ _).trans hvol) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul hk0, hk]
      congr 1
      field_simp
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg hlam pi_pos.le) hC) h1
  have hpi : (Measure.pi fun _ : Fin n => obstacleIntensity lam ε y R)
      = ENNReal.ofReal k ^ n • (volume.restrict (univ.pi fun _ : Fin n => obstacleRegion y R)) := by
    have : Fact (volume (obstacleRegion y R) < ∞) := ⟨volume_obstacleRegion_lt_top y R⟩
    unfold obstacleIntensity
    rw [Measure_pi_smul _ ENNReal.ofReal_ne_top, ← hk, ← Measure.restrict_pi_pi, ← volume_pi]
  have hrestrict : ∫⁻ d in univ.pi fun _ : Fin n => obstacleRegion y R, G d = ∫⁻ d, G d := by
    refine setLIntegral_eq_of_support_subset fun d hd => ?_
    exact hsupp d (mem_of_indicator_ne_zero hd)
  have hchange : ∫⁻ p, collisionDensity (ε ^ 2) n p w t * G (centres ε n p y w)
      ∂collisionMeasure n ≤ ∫⁻ d, G d := lintegral_centres_ge hε n hw y t hGm
  refine le_trans ?_ (lintegral_mono hexp)
  rw [lintegral_mul_const _ hGm, hpi, lintegral_smul_measure, hrestrict, smul_eq_mul]
  refine le_trans ?_ (mul_le_mul_left (mul_le_mul_right hchange _) _)
  have hgood : ∀ᵐ p ∂collisionMeasure n, (goodCollisions ε y w t n).indicator
        (fun p => flightWeight lam n p w t * f (pathState n p y w t)) p
      ≤ ENNReal.ofReal (exp (-(collisionRate lam w * t)))
        * (ENNReal.ofReal k ^ n * (collisionDensity (ε ^ 2) n p w t * G (centres ε n p y w))) := by
    filter_upwards [ae_flightWeight_eq hlam n w t] with p hp
    by_cases h : p ∈ goodCollisions ε y w t n
    swap
    · rw [indicator_of_notMem h]
      exact zero_le
    have hGp : G (centres ε n p y w) = f (pathState n p y w t) := by
      rw [hG, indicator_of_mem (show centres ε n p y w ∈ goodCentres ε y w t n from ⟨⟨p, h⟩, rfl⟩),
        collisionsOf_centres hε h]
    have hkε : k * ε ^ 2 = lam := by
      rw [hk]
      field_simp
    rw [indicator_of_mem h, hp, indicator_of_mem (show p ∈ {p | IsAdmissible n p w t} from h.1),
      hGp, ← mul_assoc (ENNReal.ofReal k ^ n), collisionDensity_mul_pow hk0, hkε, mul_assoc]
  have hsplit : ENNReal.ofReal (exp (-(lam * π * (2 * (n + 1) * ε))))
      * ENNReal.ofReal (exp (-(collisionRate lam w * t))) = δ := by
    rw [hδ, ← ENNReal.ofReal_mul (exp_nonneg _), ← exp_add, collisionRate]
    congr 2
    ring
  unfold goodContribution
  refine (mul_le_mul_right (lintegral_mono_ae hgood) _).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top), ← mul_assoc, hsplit]
  ring

theorem sum_lintegral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) (s : Finset ℕ)
    (g : ℕ → α → ℝ≥0∞) : ∑ n ∈ s, ∫⁻ a, g n a ∂μ ≤ ∫⁻ a, ∑ n ∈ s, g n a ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

/-- **The lower bound**: the expectation of a function that is at least `f` of the path in every
good collision sequence. -/
theorem sum_goodContribution_le (hlam : 0 ≤ lam) (hε : 0 < ε) (hw : w ≠ 0) (ht : 0 ≤ t)
    (hR : radius w * t + ε ≤ R) {f : Space3 × Space3 → ℝ≥0∞} (hf : Measurable f)
    {Φ : Configuration Space3 → ℝ≥0∞}
    (hΦ : ∀ c n p e, IsCollisionSequence ε y w t c n p e → f (pathState n p y w t) ≤ Φ c)
    (K : ℕ) :
    ∑ n ∈ Finset.range K, goodContribution lam ε y w t n f
      ≤ ∫⁻ c, Φ c ∂obstacleLaw lam ε y R :=
  calc ∑ n ∈ Finset.range K, goodContribution lam ε y w t n f
      ≤ ∑ n ∈ Finset.range K, ∫⁻ c, ∑ e : Fin n ↪ Fin c.1, collisionTerm ε y w t f c n e
          ∂obstacleLaw lam ε y R :=
        Finset.sum_le_sum fun n _ => goodContribution_le_lintegral hlam hε hw ht hR n hf
    _ ≤ ∫⁻ c, ∑ n ∈ Finset.range K, ∑ e : Fin n ↪ Fin c.1, collisionTerm ε y w t f c n e
          ∂obstacleLaw lam ε y R := sum_lintegral_le _ _ _
    _ ≤ ∫⁻ c, Φ c ∂obstacleLaw lam ε y R :=
        lintegral_mono fun c => sum_collisionTerm_le hε (hΦ c) K

/-- In the limit the good collision sequences give the whole term of the random flight. -/
theorem tendsto_goodContribution (hlam : 0 ≤ lam) (hw : w ≠ 0) (n : ℕ) {f : Space3 × Space3 → ℝ≥0∞}
    (hf : Measurable f) (hfin : flightIntegral lam n f t y w ≠ ∞) :
    Tendsto (fun ε => goodContribution lam ε y w t n f) (𝓝[>] 0)
      (𝓝 (flightIntegral lam n f t y w)) := by
  have hexp : Tendsto (fun ε : ℝ => ENNReal.ofReal (exp (-(lam * π * (2 * (n + 1) * ε)))))
      (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous fun ε : ℝ => ENNReal.ofReal (exp (-(lam * π * (2 * (n + 1) * ε)))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have := h.tendsto 0
    simp only [mul_zero, neg_zero, exp_zero, ENNReal.ofReal_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hm : Measurable fun p : Collisions n =>
      flightWeight lam n p w t * f (pathState n p y w t) :=
    ((measurable_flightWeight lam n).comp (by fun_prop : Measurable
      fun p : Collisions n => (p, w, t))).mul (hf.comp (measurable_pathState_comp _
        measurable_id measurable_const measurable_const measurable_const))
  have hint : Tendsto (fun ε => ∫⁻ p, (goodCollisions ε y w t n).indicator
        (fun p => flightWeight lam n p w t * f (pathState n p y w t)) p ∂collisionMeasure n)
      (𝓝[>] 0) (𝓝 (flightIntegral lam n f t y w)) := by
    rw [← lintegral_flightWeight lam n hf]
    refine tendsto_lintegral_filter_of_dominated_convergence
      (fun p => flightWeight lam n p w t * f (pathState n p y w t))
      (Eventually.of_forall fun ε => hm.indicator (measurableSet_goodCollisions ε y w t n))
      (Eventually.of_forall fun ε => Eventually.of_forall fun p =>
        indicator_le_self _ (fun p => flightWeight lam n p w t * f (pathState n p y w t)) p)
      (by rwa [lintegral_flightWeight lam n hf]) ?_
    filter_upwards [ae_isGoodPath_zero n y hw t, ae_flightWeight_eq hlam n w t]
      with p hgood hweight
    by_cases ha : IsAdmissible n p w t
    swap
    · have h0 : flightWeight lam n p w t = 0 := by
        rw [hweight, indicator_of_notMem (show p ∉ {p | IsAdmissible n p w t} from ha)]
      refine tendsto_const_nhds.congr fun ε => ?_
      by_cases h : p ∈ goodCollisions ε y w t n
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h, h0, zero_mul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(hgood ha).eventually.filter_mono nhdsWithin_le_nhds] with ε hε
    rw [indicator_of_mem (show p ∈ goodCollisions ε y w t n from ⟨ha, hε⟩)]
  have := ENNReal.Tendsto.mul hexp (Or.inl one_ne_zero) hint (Or.inr ENNReal.one_ne_top)
  rwa [one_mul] at this

/-! ## The convergence -/

theorem lintegral_flightLaw_le (hlam : 0 ≤ lam) (ht : 0 ≤ t) (y w : Space3)
    {f : Space3 × Space3 → ℝ≥0∞} {M : ℝ≥0∞} (hfM : ∀ z, f z ≤ M) :
    ∫⁻ z, f z ∂flightLaw lam t y w ≤ M := by
  have := isProbabilityMeasure_flightLaw hlam ht y w
  exact (lintegral_mono hfM).trans_eq (by simp)

/-- The limit of the lower bounds is the expectation in the random flight. -/
theorem eventually_lt_of_lt_flight (hlam : 0 ≤ lam) (hw : w ≠ 0) (ht : 0 ≤ t)
    {f : Space3 × Space3 → ℝ≥0∞} (hf : Measurable f) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hfM : ∀ z, f z ≤ M) {b : ℝ≥0∞} (hb : b < ∫⁻ z, f z ∂flightLaw lam t y w) :
    ∃ K, ∀ᶠ ε in 𝓝[>] 0, b < ∑ n ∈ Finset.range K, goodContribution lam ε y w t n f := by
  have hfin : ∀ n, flightIntegral lam n f t y w ≠ ∞ := by
    intro n
    refine ne_top_of_le_ne_top hM (le_trans ?_ (lintegral_flightLaw_le hlam ht y w hfM))
    rw [lintegral_flightLaw lam t y w hf]
    exact le_tsum (fun n => flightIntegral lam n f t y w) n
  rw [lintegral_flightLaw lam t y w hf, ENNReal.tsum_eq_iSup_nat, lt_iSup_iff] at hb
  obtain ⟨K, hK⟩ := hb
  exact ⟨K, (tendsto_finsetSum _ fun n _ =>
    tendsto_goodContribution hlam hw n hf (hfin n)).eventually (lt_mem_nhds hK)⟩

/-- Convergence for functions of the configuration that are given by the path in every good
collision sequence. No measurability is needed: `∫⁻` is the lower integral. -/
theorem tendsto_lintegral_of_eq_pathState (hlam : 0 ≤ lam) (hw : w ≠ 0) (ht : 0 ≤ t)
    {R : ℝ → ℝ} (hR : ∀ ε, 0 < ε → radius w * t + ε ≤ R ε)
    {F : ℝ → Configuration Space3 → Space3 × Space3}
    (hF : ∀ ε, 0 < ε → ∀ c n p e, IsCollisionSequence ε y w t c n p e →
      F ε c = pathState n p y w t)
    {f : Space3 × Space3 → ℝ≥0∞} (hf : Measurable f) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hfM : ∀ z, f z ≤ M) :
    Tendsto (fun ε => ∫⁻ c, f (F ε c) ∂obstacleLaw lam ε y (R ε)) (𝓝[>] 0)
      (𝓝 (∫⁻ z, f z ∂flightLaw lam t y w)) := by
  have hlower : ∀ g : Space3 × Space3 → ℝ≥0∞, Measurable g → (∀ z, g z ≤ M) →
      ∀ b < ∫⁻ z, g z ∂flightLaw lam t y w,
        ∀ᶠ ε in 𝓝[>] 0, b < ∫⁻ c, g (F ε c) ∂obstacleLaw lam ε y (R ε) := by
    intro g hg hgM b hb
    obtain ⟨K, hK⟩ := eventually_lt_of_lt_flight hlam hw ht hg hM hgM hb
    filter_upwards [hK, self_mem_nhdsWithin] with ε h1 (hε : 0 < ε)
    refine h1.trans_le (sum_goodContribution_le hlam hε hw ht (hR ε hε) hg
      (fun c n p e h => ?_) K)
    rw [hF ε hε c n p e h]
  have := isProbabilityMeasure_flightLaw hlam ht y w
  have hsum : ∫⁻ z, f z ∂flightLaw lam t y w + ∫⁻ z, M - f z ∂flightLaw lam t y w = M := by
    rw [← lintegral_add_left hf, lintegral_congr fun z => add_tsub_cancel_of_le (hfM z)]
    simp
  have hsumF : ∀ ε, ∫⁻ c, f (F ε c) ∂obstacleLaw lam ε y (R ε)
      + ∫⁻ c, M - f (F ε c) ∂obstacleLaw lam ε y (R ε) ≤ M := by
    intro ε
    refine (le_lintegral_add _ _).trans_eq ?_
    rw [lintegral_congr fun c => add_tsub_cancel_of_le (hfM (F ε c))]
    simp
  have hLM : ∫⁻ z, f z ∂flightLaw lam t y w ≤ M := lintegral_flightLaw_le hlam ht y w hfM
  refine tendsto_order.2 ⟨hlower f hf hfM, fun b hb => ?_⟩
  rcases lt_or_ge M b with hMb | hbM
  · exact Eventually.of_forall fun ε => (le_self_add.trans (hsumF ε)).trans_lt hMb
  have hL : ∫⁻ z, f z ∂flightLaw lam t y w ≠ ∞ := ne_top_of_le_ne_top hM hLM
  have h1 : M - b < ∫⁻ z, M - f z ∂flightLaw lam t y w := by
    rw [show ∫⁻ z, M - f z ∂flightLaw lam t y w = M - ∫⁻ z, f z ∂flightLaw lam t y w from
      ENNReal.eq_sub_of_add_eq hL (by rw [add_comm]; exact hsum)]
    refine lt_of_not_ge fun h => not_le.2 hb ?_
    exact (ENNReal.sub_le_sub_iff_left hbM hM).1 h
  filter_upwards [hlower (fun z => M - f z) (hf.const_sub M) (fun z => tsub_le_self) _ h1]
    with ε hε
  by_contra hcon
  rw [not_lt] at hcon
  have h2 := (ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top hM hbM) hcon hε).trans_le
    (hsumF ε)
  rw [add_tsub_cancel_of_le hbM] at h2
  exact lt_irrefl _ h2

/-- **Gallavotti's theorem.** Let a particle start at `y` with the velocity `w ≠ 0` among hard
spheres of radius `ε` with random centres (Poisson, intensity `λ ε⁻²`), and let `F ε` give its
position and velocity at the time `t` according to **Newton's equations**. Then, as `ε → 0`, its
distribution converges to that of the **random flight**. -/
theorem tendsto_lintegral_of_agreesWithNewton (hlam : 0 ≤ lam) (hw : w ≠ 0) (ht : 0 ≤ t)
    {R : ℝ → ℝ} (hR : ∀ ε, 0 < ε → radius w * t + ε ≤ R ε)
    {F : ℝ → Configuration Space3 → Space3 × Space3}
    (hF : ∀ ε, 0 < ε → AgreesWithNewton ε y w t (F ε))
    {f : Space3 × Space3 → ℝ≥0∞} (hf : Measurable f) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hfM : ∀ z, f z ≤ M) :
    Tendsto (fun ε => ∫⁻ c, f (F ε c) ∂obstacleLaw lam ε y (R ε)) (𝓝[>] 0)
      (𝓝 (∫⁻ z, f z ∂flightLaw lam t y w)) :=
  tendsto_lintegral_of_eq_pathState hlam hw ht hR
    (fun ε hε _ _ _ _ h => (hF ε hε).eq_pathState hε ht h) hf hM hfM

/-- Convergence of expectations of bounded real functions. -/
theorem tendsto_integral_of_eq_pathState (hlam : 0 ≤ lam) (hw : w ≠ 0) (ht : 0 ≤ t)
    {R : ℝ → ℝ} (hR : ∀ ε, 0 < ε → radius w * t + ε ≤ R ε)
    {F : ℝ → Configuration Space3 → Space3 × Space3}
    (hF : ∀ ε, 0 < ε → ∀ c n p e, IsCollisionSequence ε y w t c n p e →
      F ε c = pathState n p y w t)
    {φ : Space3 × Space3 → ℝ} (hφ : Measurable φ) {M : ℝ} (hφM : ∀ z, |φ z| ≤ M)
    (hm : ∀ ε, 0 < ε → AEMeasurable (fun c => φ (F ε c)) (obstacleLaw lam ε y (R ε))) :
    Tendsto (fun ε => ∫ c, φ (F ε c) ∂obstacleLaw lam ε y (R ε)) (𝓝[>] 0)
      (𝓝 (∫ z, φ z ∂flightLaw lam t y w)) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hφM 0)
  have hpos : ∀ z, 0 ≤ φ z + M := fun z => by
    have := (abs_le.1 (hφM z)).1
    linarith
  have hle : ∀ z, φ z + M ≤ 2 * M := fun z => by
    have := (abs_le.1 (hφM z)).2
    linarith
  have htend := tendsto_lintegral_of_eq_pathState hlam hw ht hR hF
    (f := fun z => ENNReal.ofReal (φ z + M)) (hφ.add_const M).ennreal_ofReal
    (M := ENNReal.ofReal (2 * M)) ENNReal.ofReal_ne_top
    fun z => ENNReal.ofReal_le_ofReal (hle z)
  have hshift : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (g : α → ℝ), AEMeasurable g μ → (∀ a, |g a| ≤ M) →
      ∫ a, g a ∂μ = (∫⁻ a, ENNReal.ofReal (g a + M) ∂μ).toReal - M := by
    intro α _ μ _ g hg hgM
    have hint : Integrable g μ :=
      Integrable.of_bound hg.aestronglyMeasurable M (Eventually.of_forall hgM)
    have h0 : ∀ a, 0 ≤ g a + M := fun a => by
      have := (abs_le.1 (hgM a)).1
      linarith
    rw [← integral_eq_lintegral_of_nonneg_ae (f := fun a => g a + M) (Eventually.of_forall h0)
      (hg.add_const M).aestronglyMeasurable, integral_add hint (integrable_const M),
      integral_const, probReal_univ, one_smul, add_sub_cancel_right]
  have := isProbabilityMeasure_flightLaw hlam ht y w
  have hfin : ∫⁻ z, ENNReal.ofReal (φ z + M) ∂flightLaw lam t y w ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_flightLaw_le hlam ht y w
      fun z => ENNReal.ofReal_le_ofReal (hle z))
  rw [hshift _ φ hφ.aemeasurable hφM]
  refine (((ENNReal.tendsto_toReal hfin).comp htend).sub_const M).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (hshift _ _ (hm ε hε) fun c => hφM _).symm

/-- **Gallavotti's theorem** for expectations: `E_ε[φ(x_ε(t), v_ε(t))] → E φ(X_t, V_t)` for every
bounded measurable `φ`. -/
theorem tendsto_integral_of_agreesWithNewton (hlam : 0 ≤ lam) (hw : w ≠ 0) (ht : 0 ≤ t)
    {R : ℝ → ℝ} (hR : ∀ ε, 0 < ε → radius w * t + ε ≤ R ε)
    {F : ℝ → Configuration Space3 → Space3 × Space3}
    (hF : ∀ ε, 0 < ε → AgreesWithNewton ε y w t (F ε))
    {φ : Space3 × Space3 → ℝ} (hφ : Measurable φ) {M : ℝ} (hφM : ∀ z, |φ z| ≤ M)
    (hm : ∀ ε, 0 < ε → AEMeasurable (fun c => φ (F ε c)) (obstacleLaw lam ε y (R ε))) :
    Tendsto (fun ε => ∫ c, φ (F ε c) ∂obstacleLaw lam ε y (R ε)) (𝓝[>] 0)
      (𝓝 (∫ z, φ z ∂flightLaw lam t y w)) :=
  tendsto_integral_of_eq_pathState hlam hw ht hR
    (fun ε hε _ _ _ _ h => (hF ε hε).eq_pathState hε ht h) hφ hφM hm

/-! ## A measurable state, and the probability of the regular configurations -/

open Classical in
/-- The position and velocity at the time `t` in a regular configuration, as a measurable function
of the configuration; zero for the others. -/
noncomputable def regularState (ε : ℝ) (y w : Space3) (t : ℝ) (c : Configuration Space3) :
    Space3 × Space3 :=
  ∑ n ∈ Finset.range (c.1 + 1), ∑ e : Fin n ↪ Fin c.1,
    if c.2 ∘ e ∈ goodCentres ε y w t n ∧
        ∀ i, i ∉ range e → c.2 i ∉ forbidden ε y w t n (c.2 ∘ e) then
      pathState n (collisionsOf ε y w t n (c.2 ∘ e)) y w t
    else 0

theorem regularState_eq (hε : 0 < ε) (h : IsCollisionSequence ε y w t c n p e) :
    regularState ε y w t c = pathState n p y w t := by
  classical
  have hn : n ∈ Finset.range (c.1 + 1) := by
    have := Fintype.card_le_of_embedding e
    simp only [Fintype.card_fin] at this
    exact Finset.mem_range.2 (Nat.lt_succ_of_le this)
  have hcond := (isCollisionSequence_iff hε).1 ⟨p, h⟩
  have hother : ∀ (m : ℕ) (e' : Fin m ↪ Fin c.1),
      (c.2 ∘ e' ∈ goodCentres ε y w t m ∧
        ∀ i, i ∉ range e' → c.2 i ∉ forbidden ε y w t m (c.2 ∘ e')) →
      (⟨n, e⟩ : Σ n, Fin n ↪ Fin c.1) = ⟨m, e'⟩ := by
    intro m e' h'
    obtain ⟨p', hp'⟩ := (isCollisionSequence_iff hε).2 h'
    obtain ⟨hm, h2⟩ := Sigma.mk.inj_iff.1 (h.unique hε hp')
    subst hm
    exact congrArg _ (Prod.ext_iff.1 (eq_of_heq h2)).2
  unfold regularState
  rw [Finset.sum_eq_single_of_mem n hn, Finset.sum_eq_single_of_mem e (Finset.mem_univ _),
    ite_eq_left hcond, h.centres_eq, collisionsOf_centres hε ⟨h.admissible, h.good⟩]
  · intro e' _ hne
    refine ite_eq_right fun h' => hne ?_
    have := hother n e' h'
    exact (eq_of_heq (Sigma.mk.inj_iff.1 this).2).symm
  · intro m _ hne
    refine Finset.sum_eq_zero fun e' _ => ite_eq_right fun h' => hne ?_
    exact (Sigma.mk.inj_iff.1 (hother m e' h')).1.symm

theorem measurable_regularState (hε : 0 < ε) (y w : Space3) (t : ℝ) :
    Measurable (regularState ε y w t) := by
  classical
  refine measurable_of_sigma fun N => ?_
  change Measurable fun d : Fin N → Space3 => ∑ n ∈ Finset.range (N + 1), ∑ e : Fin n ↪ Fin N,
    if d ∘ e ∈ goodCentres ε y w t n ∧
        ∀ i, i ∉ range e → d i ∉ forbidden ε y w t n (d ∘ e) then
      pathState n (collisionsOf ε y w t n (d ∘ e)) y w t
    else 0
  refine Finset.measurable_sum _ fun n _ => Finset.measurable_sum _ fun e _ => ?_
  have he : Measurable fun d : Fin N → Space3 => d ∘ e :=
    measurable_pi_iff.2 fun j => measurable_pi_apply (e j)
  refine Measurable.ite ?_ (measurable_pathState_comp n
    ((measurable_collisionsOf hε y w t n).comp he) measurable_const measurable_const
    measurable_const) measurable_const
  have h : {d : Fin N → Space3 | d ∘ e ∈ goodCentres ε y w t n ∧
        ∀ i, i ∉ range e → d i ∉ forbidden ε y w t n (d ∘ e)}
      = {d | d ∘ e ∈ goodCentres ε y w t n}
        ∩ ⋂ (i : Fin N) (_ : i ∉ range e), {d | d i ∈ forbidden ε y w t n (d ∘ e)}ᶜ := by
    ext d
    simp only [mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq]
  rw [h]
  exact ((measurableSet_goodCentres hε y w t n).preimage he).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      ((measurableSet_forbidden hε y w t n).preimage (he.prodMk (measurable_pi_apply i))).compl)

/-- The same convergence for the measurable state `regularState`, without hypotheses on it. -/
theorem tendsto_integral_regularState (hlam : 0 ≤ lam) (hw : w ≠ 0) (ht : 0 ≤ t)
    {R : ℝ → ℝ} (hR : ∀ ε, 0 < ε → radius w * t + ε ≤ R ε)
    {φ : Space3 × Space3 → ℝ} (hφ : Measurable φ) {M : ℝ} (hφM : ∀ z, |φ z| ≤ M) :
    Tendsto (fun ε => ∫ c, φ (regularState ε y w t c) ∂obstacleLaw lam ε y (R ε)) (𝓝[>] 0)
      (𝓝 (∫ z, φ z ∂flightLaw lam t y w)) :=
  tendsto_integral_of_eq_pathState hlam hw ht hR
    (fun _ hε _ _ _ _ h => regularState_eq hε h) hφ hφM
    fun _ hε => (hφ.comp (measurable_regularState hε y w t)).aemeasurable

/-- **The exceptional configurations are negligible**: the probability of the regular
configurations, in which the motion exists and is unique, tends to one. -/
theorem tendsto_obstacleLaw_isRegular (hlam : 0 ≤ lam) (hw : w ≠ 0) (ht : 0 ≤ t)
    {R : ℝ → ℝ} (hR : ∀ ε, 0 < ε → radius w * t + ε ≤ R ε) :
    Tendsto (fun ε => obstacleLaw lam ε y (R ε) {c | IsRegular ε y w t c}) (𝓝[>] 0) (𝓝 1) := by
  have := isProbabilityMeasure_flightLaw hlam ht y w
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb =>
    Eventually.of_forall fun ε => prob_le_one.trans_lt hb⟩
  have hb' : b < ∫⁻ z, (1 : Space3 × Space3 → ℝ≥0∞) z ∂flightLaw lam t y w := by
    simpa using hb
  obtain ⟨K, hK⟩ := eventually_lt_of_lt_flight hlam hw ht measurable_one ENNReal.one_ne_top
    (fun _ => le_rfl) hb'
  filter_upwards [hK, self_mem_nhdsWithin] with ε h1 (hε : 0 < ε)
  refine h1.trans_le ((sum_goodContribution_le hlam hε hw ht (hR ε hε) measurable_one
    (Φ := {c | IsRegular ε y w t c}.indicator 1) (fun c n p e h => ?_) K).trans_eq ?_)
  · rw [indicator_of_mem (show c ∈ {c | IsRegular ε y w t c} from ⟨n, p, e, h⟩)]
    rfl
  · exact lintegral_indicator_one (measurableSet_isRegular hε y w t)

end PhysicsMath.StatisticalMechanics.LorentzGas
