module

public import PhysicsMath.ClassicalMechanics.Lagrangian.StationaryAction
public import PhysicsMath.ClassicalMechanics.RigidBodies.Kinematics
public import PhysicsMath.ClassicalMechanics.RigidBodies.Postulates
public import PhysicsMath.ClassicalMechanics.RigidBodies.Variation

/-!
# The equations of motion of a rigid body

The principle of stationary action for a rigid body, with the origin of the body coordinates at the
centre of mass, is equivalent to
`M c̈ = F` for the centre of mass and **Euler's equations** `I Ω̇ + Ω × I Ω = N` in the body frame,
where `F = ∑ i, F i` is the total force, `N = R⁻¹ (∑ i, R (X i) × F i)` the torque in the body frame
and `F i = -∇_i U` the force on the particle `i`.

## Physical assumptions
- The principle of stationary action for a rigid body, `IsStationaryRigidOn` (from
  `RigidBodies/Postulates.lean`).

## Main results
- `isStationaryRigidOn_iff`: equivalence with `M c̈ = F` and `dL/dt = N` for the angular momentum
  `L` about the centre of mass
- `isStationaryRigidOn_iff_euler`: equivalence with `M c̈ = F` and Euler's equations

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §34, §36
-/

@[expose] public section

open ContinuousLinearMap MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace PhysicsMath.ClassicalMechanics.RigidBodies

open Kepler Lagrangian

/-- A function `p` that is `C¹` on the open set `s` has the derivative `g` there if
`∫ (φ g + φ' p) = 0` for all smooth `φ` vanishing at the end points. -/
theorem hasDerivAt_of_integral_eq_zero {p g : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hp : ContDiffOn ℝ 1 p s) (hg : ContinuousOn g s)
    (h : ∀ a b : ℝ, a < b → Icc a b ⊆ s → ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → φ a = 0 → φ b = 0 →
      ∫ t in a..b, (φ t * g t + deriv φ t * p t) = 0) :
    ∀ t ∈ s, HasDerivAt p (g t) t := by
  have hpd : ∀ r ∈ s, HasDerivAt p (deriv p r) r := fun r hr =>
    ((hp.contDiffAt (hs.mem_nhds hr)).differentiableAt one_ne_zero).hasDerivAt
  have hp' : ContinuousOn (deriv p) s := hp.continuousOn_deriv_of_isOpen hs le_rfl
  have key : EqOn (fun r => g r - deriv p r) 0 s := by
    refine eqOn_zero_of_integral_variation_mul_eq_zero hs (hg.sub hp')
      fun a b hab hsub φ hφ ha hb => ?_
    have hu : uIcc a b ⊆ s := by rwa [uIcc_of_le hab.le]
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
    have hφc : Continuous φ := hφ1.continuous
    have hφ' : Continuous (deriv φ) := hφ1.continuous_deriv le_rfl
    have hφd : ∀ r, HasDerivAt φ (deriv φ r) r := fun r =>
      ((hφ1.differentiable one_ne_zero) r).hasDerivAt
    have h2 : ∫ r in a..b, deriv φ r * p r = -∫ r in a..b, φ r * deriv p r := by
      have := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
        (fun r hr => hpd r (hu hr)) (fun r _ => hφd r) (hp'.mono hu).intervalIntegrable
        (hφ'.intervalIntegrable _ _)
      simpa only [ha, hb, mul_zero, zero_mul, sub_zero, zero_sub, mul_comm] using this
    have hA : IntervalIntegrable (fun r => φ r * g r) volume a b :=
      (hφc.continuousOn.mul (hg.mono hu)).intervalIntegrable
    have hB : IntervalIntegrable (fun r => deriv φ r * p r) volume a b :=
      (hφ'.continuousOn.mul (hp.continuousOn.mono hu)).intervalIntegrable
    have hC : IntervalIntegrable (fun r => φ r * deriv p r) volume a b :=
      (hφc.continuousOn.mul (hp'.mono hu)).intervalIntegrable
    have h1 := h a b hab hsub φ hφ ha hb
    rw [intervalIntegral.integral_add hA hB, h2, ← sub_eq_add_neg] at h1
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub hA hC]
    exact h1
  intro t ht
  rw [show g t = deriv p t from sub_eq_zero.1 (key ht)]
  exact hpd t ht

variable {ι : Type*} [Fintype ι] {B : Body ι} {c : ℝ → Space} {R : ℝ → Space →L[ℝ] Space}
  {s : Set ℝ} {t : ℝ}

/-- The angular momentum `∑ i, m i r i × ṙ i` about the centre of mass, `r i = R (X i)`. -/
noncomputable def spin (B : Body ι) (R : ℝ → Space →L[ℝ] Space) (t : ℝ) : Space :=
  ∑ i, B.mass i • cross (R t (B.pos i)) (deriv R t (B.pos i))

/-- The torque `∑ i, r i × F i` about the centre of mass of the forces `F i`. -/
noncomputable def torque (B : Body ι) (R : ℝ → Space →L[ℝ] Space) (F : ι → Space) (t : ℝ) :
    Space :=
  ∑ i, cross (R t (B.pos i)) (F i)

/-- The angular momentum about the centre of mass is `R (I Ω)`. -/
theorem spin_eq (hs : IsOpen s) (hR : ∀ r ∈ s, IsRotation (R r)) (ht : t ∈ s)
    (hd : DifferentiableAt ℝ R t) :
    spin B R t = R t (B.inertia (bodyAngularVelocity R t)) := by
  rw [spin, ← B.sum_cross_velocity (hR t ht)]
  simp only [deriv_rotation_apply_body hs hR ht hd]

/-! ### Derivatives of a rigid motion -/

theorem differentiableAt_of_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hs : IsOpen s) (hf : ContDiffOn ℝ 2 f s) (ht : t ∈ s) :
    DifferentiableAt ℝ f t :=
  (hf.contDiffAt (hs.mem_nhds ht)).differentiableAt two_ne_zero

theorem differentiableAt_deriv_of_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hs : IsOpen s) (hf : ContDiffOn ℝ 2 f s) (ht : t ∈ s) :
    DifferentiableAt ℝ (deriv f) t := by
  have h : ContDiffOn ℝ 1 (deriv f) s := hf.deriv_of_isOpen hs (by norm_num)
  exact (h.contDiffAt (hs.mem_nhds ht)).differentiableAt one_ne_zero

variable (hs : IsOpen s) (hc : ContDiffOn ℝ 2 c s) (hR : ContDiffOn ℝ 2 R s)
include hs hR

/-- The velocity of `r i = R (X i)`. -/
theorem hasDerivAt_arm (ht : t ∈ s) (p : Space) :
    HasDerivAt (fun r => R r p) (deriv R t p) t :=
  hasDerivAt_rotation_apply (differentiableAt_of_contDiffOn hs hR ht).hasDerivAt p

/-- The acceleration of `r i = R (X i)`. -/
theorem hasDerivAt_arm_velocity (ht : t ∈ s) (p : Space) :
    HasDerivAt (fun r => deriv R r p) (deriv (deriv R) t p) t :=
  hasDerivAt_rotation_apply (differentiableAt_deriv_of_contDiffOn hs hR ht).hasDerivAt p

/-- `dL/dt = ∑ i, m i r i × r̈ i`. -/
theorem hasDerivAt_spin (ht : t ∈ s) :
    HasDerivAt (spin B R)
      (∑ i, B.mass i • cross (R t (B.pos i)) (deriv (deriv R) t (B.pos i))) t := by
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h := (crossL.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_arm hs hR ht (B.pos i))).clm_apply
    (hasDerivAt_arm_velocity hs hR ht (B.pos i))
  refine (h.const_smul (B.mass i)).congr_deriv ?_
  simp

theorem contDiffOn_spin : ContDiffOn ℝ 1 (spin B R) s := by
  have hR1 : ContDiffOn ℝ 1 R s := hR.of_le (by norm_num)
  have hR' : ContDiffOn ℝ 1 (deriv R) s := hR.deriv_of_isOpen hs (by norm_num)
  refine ContDiffOn.sum fun i _ => ?_
  exact (((crossL.contDiff.comp_contDiffOn (hR1.clm_apply contDiffOn_const)).clm_apply
    (hR'.clm_apply contDiffOn_const))).const_smul (B.mass i)

include hc

omit [Fintype ι] in
theorem hasDerivAt_rigidPath (ht : t ∈ s) :
    HasDerivAt (rigidPath B c R) (fun i => deriv c t + deriv R t (B.pos i)) t :=
  hasDerivAt_pi.2 fun i => (differentiableAt_of_contDiffOn hs hc ht).hasDerivAt.add
    (hasDerivAt_arm hs hR ht (B.pos i))

omit hs in
theorem contDiffOn_rigidPath : ContDiffOn ℝ 2 (rigidPath B c R) s :=
  contDiffOn_pi.2 fun _ => hc.add (hR.clm_apply contDiffOn_const)

/-! ### The first variation -/

omit hs hc hR in
/-- The sums `∑ m R (X i)`, and those of its derivatives, vanish for the centre of mass. -/
theorem sum_mass_smul_apply (hB : B.IsCentered) (A : Space →L[ℝ] Space) :
    ∑ i, B.mass i • A (B.pos i) = 0 := by
  have h : ∑ i, B.mass i • A (B.pos i) = A (∑ i, B.mass i • B.pos i) := by
    simp only [map_sum, map_smul]
  rw [h, hB, map_zero]

variable {U : (ι → Space) → ℝ} {D : Set (ι → Space)} {hD : IsOpen D} {hU : ContDiffOn ℝ 2 U D}

omit hR hs hc in
/-- The force on each particle depends continuously on the configuration. -/
theorem continuousOn_particleForce [DecidableEq ι] (hD : IsOpen D) (hU : ContDiffOn ℝ 2 U D)
    (i : ι) : ContinuousOn (fun x => particleForce U x i) D :=
  (InnerProductSpace.toDual ℝ Space).symm.continuous.comp_continuousOn
    (((hU.continuousOn_fderiv_of_isOpen hD (by norm_num)).clm_comp continuousOn_const).neg)

/-- **The first variation of the action of a rigid body** along the rigid variations
`(c + ε η, Q ε R)`: with `δ i = η + Q' (R (X i))` it is
`∫ ∑ i, (⟪F i, δ i⟫ + m i ⟪ẋ i, δ̇ i⟫) dt`. -/
theorem hasDerivAt_action_rigid [DecidableEq ι] {a b : ℝ} (hab : uIcc a b ⊆ s)
    (hmem : ∀ t ∈ s, rigidPath B c R t ∈ D) {η : ℝ → Space} (hη : ContDiff ℝ ∞ η)
    {Q : ℝ → ℝ → Space →L[ℝ] Space} (hQ : ContDiff ℝ ∞ (Function.uncurry Q))
    (hQ0 : ∀ t, Q 0 t = ContinuousLinearMap.id ℝ Space) :
    HasDerivAt
      (fun ε : ℝ => (particleLagrangian B U D hD hU).action a b
        fun t i => c t + ε • η t + Q ε t (R t (B.pos i)))
      (∫ t in a..b, ∑ i, (⟪particleForce U (rigidPath B c R t) i,
          η t + deriv (fun ε => Q ε t) 0 (R t (B.pos i))⟫_ℝ
        + B.mass i * ⟪deriv c t + deriv R t (B.pos i),
          deriv (fun r => η r + deriv (fun ε => Q ε r) 0 (R r (B.pos i))) t⟫_ℝ)) 0 := by
  set y : ℝ → ℝ → ι → Space := fun ε t i => c t + ε • η t + Q ε t (R t (B.pos i)) with hy
  have hsnd : MapsTo Prod.snd ((univ : Set ℝ) ×ˢ s) s := fun p hp => hp.2
  have hy2 : ContDiffOn ℝ 2 (Function.uncurry y) ((univ : Set ℝ) ×ˢ s) := by
    refine contDiffOn_pi.2 fun i => ?_
    have h2 : (2 : WithTop ℕ∞) ≤ ∞ :=
      show ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from WithTop.coe_le_coe.2 le_top
    have hη2 : ContDiff ℝ 2 η := hη.of_le h2
    have hQ2 : ContDiff ℝ 2 (Function.uncurry Q) := hQ.of_le h2
    exact ((hc.comp contDiffOn_snd hsnd).add
      (contDiffOn_fst.smul (hη2.comp contDiff_snd).contDiffOn)).add
      (hQ2.contDiffOn.clm_apply ((hR.comp contDiffOn_snd hsnd).clm_apply contDiffOn_const))
  have hy0 : y 0 = rigidPath B c R := by
    funext t i
    simp [hy, rigidPath, hQ0]
  have h := hasDerivAt_action_family (particleLagrangian B U D hD hU) y
    (isOpen_univ.prod hs) hy2 (a := a) (b := b) (fun t ht => ⟨mem_univ _, hab ht⟩)
    (fun t ht => by
      change y 0 t ∈ D
      rw [hy0]
      exact hmem t (hab ht))
  refine h.congr_deriv (intervalIntegral.integral_congr fun t ht => ?_)
  -- the variation `δ` and its time derivative
  have hQd : ∀ r, HasDerivAt (fun ε => Q ε r) (deriv (fun ε => Q ε r) 0) 0 := fun r => by
    have : ContDiff ℝ ∞ fun ε => Q ε r := hQ.comp (contDiff_id.prodMk contDiff_const)
    exact ((this.differentiable (by simp)) 0).hasDerivAt
  have hδ : ∀ r, deriv (fun ε => y ε r) 0
      = fun i => η r + deriv (fun ε => Q ε r) 0 (R r (B.pos i)) := fun r => by
    refine (hasDerivAt_pi.2 fun i => ?_).deriv
    have h1 := (((hasDerivAt_id (0 : ℝ)).smul_const (η r)).const_add (c r)).add
      ((hQd r).clm_apply (hasDerivAt_const (0 : ℝ) (R r (B.pos i))))
    rw [one_smul, map_zero, add_zero] at h1
    exact h1
  have hQ' : ContDiff ℝ ∞ fun r => deriv (fun ε => Q ε r) 0 := by
    have h : (fun r => deriv (fun ε => Q ε r) 0)
        = fun r => fderiv ℝ (Function.uncurry Q) (0, r) (1, 0) := funext fun r => by
      have h1 := ((hQ.differentiable (by simp)) ((0 : ℝ), r)).hasFDerivAt.comp_hasDerivAt
        (f := fun ε => (ε, r)) 0 ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 r))
      exact h1.deriv
    rw [h]
    exact ((hQ.fderiv_right (m := ∞) (by simp)).comp
      (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
  have hts : t ∈ s := hab ht
  have hδd : deriv (fun r => deriv (fun ε => y ε r) 0) t
      = fun i => deriv (fun r => η r + deriv (fun ε => Q ε r) 0 (R r (B.pos i))) t := by
    rw [funext hδ]
    refine (hasDerivAt_pi.2 fun i => (DifferentiableAt.hasDerivAt ?_)).deriv
    exact ((hη.differentiable (by simp)) t).add
      (((hQ'.differentiable (by simp)) t).clm_apply
        (hasDerivAt_arm hs hR hts (B.pos i)).differentiableAt)
  have hv : deriv (y 0) t = fun i => deriv c t + deriv R t (B.pos i) := by
    rw [hy0]
    exact (hasDerivAt_rigidPath hs hc hR hts).deriv
  rw [force_particle, momentum_particle, hv, hδd, hδ t, hy0, ← Finset.sum_add_distrib]

/-! ### The equations of motion -/

omit hs hc hR

/-- **The principle of stationary action for a rigid body is equivalent to** `M c̈ = F` **and**
`dL/dt = N`, where `L = spin` is the angular momentum and `N = torque` the torque about the centre
of mass. -/
theorem isStationaryRigidOn_iff [DecidableEq ι] (hB : B.IsCentered) :
    IsStationaryRigidOn B (particleLagrangian B U D hD hU) s c R ↔
      IsOpen s ∧ ContDiffOn ℝ 2 c s ∧ ContDiffOn ℝ 2 R s ∧ (∀ t ∈ s, IsRotation (R t))
        ∧ (∀ t ∈ s, rigidPath B c R t ∈ D)
        ∧ ∀ t ∈ s, B.totalMass • deriv (deriv c) t = ∑ i, particleForce U (rigidPath B c R t) i
          ∧ HasDerivAt (spin B R) (torque B R (particleForce U (rigidPath B c R t)) t) t := by
  -- facts about every rigid motion
  have htrans : IsOpen s → ContDiffOn ℝ 2 c s → ContDiffOn ℝ 2 R s → ∀ t ∈ s,
      ∑ i, B.mass i • (deriv c t + deriv R t (B.pos i)) = B.totalMass • deriv c t := by
    intro _ _ _ t _
    simp only [smul_add, Finset.sum_add_distrib, sum_mass_smul_apply hB, add_zero]
    rw [Body.totalMass, Finset.sum_smul]
  have harm : ∀ (A : Space →L[ℝ] Space) (w : Space),
      ∑ i, B.mass i • cross (A (B.pos i)) w = 0 := by
    intro A w
    have h : ∑ i, B.mass i • cross (A (B.pos i)) w
        = cross (∑ i, B.mass i • A (B.pos i)) w := by
      simp only [cross_sum_left, cross_smul_left]
    rw [h, sum_mass_smul_apply hB, cross_zero_left]
  have hforce : ContDiffOn ℝ 2 c s → ContDiffOn ℝ 2 R s → IsOpen s →
      (∀ t ∈ s, rigidPath B c R t ∈ D) → ∀ i,
      ContinuousOn (fun t => particleForce U (rigidPath B c R t) i) s := fun hc hR hs hmem i =>
    (continuousOn_particleForce hD hU i).comp (contDiffOn_rigidPath hc hR).continuousOn hmem
  constructor
  · intro h
    have hs := h.isOpen
    have hc := h.contDiffOn_position
    have hR := h.contDiffOn_rotation
    have hmem : ∀ t ∈ s, rigidPath B c R t ∈ D := h.mem_domain
    have hc1 : ContDiffOn ℝ 1 (deriv c) s := hc.deriv_of_isOpen hs (by norm_num)
    have hR1 : ContDiffOn ℝ 1 (deriv R) s := hR.deriv_of_isOpen hs (by norm_num)
    -- translations: `d/dt (M ċ) = F`
    have htr : ∀ k : Fin 3, ∀ t ∈ s,
        HasDerivAt (fun t => B.totalMass * ⟪unit k, deriv c t⟫_ℝ)
          (⟪unit k, ∑ i, particleForce U (rigidPath B c R t) i⟫_ℝ) t := by
      intro k
      refine hasDerivAt_of_integral_eq_zero hs
        (contDiffOn_const.mul (contDiffOn_const.inner ℝ hc1))
        (continuousOn_const.inner (continuousOn_finsetSum _ fun i _ => hforce hc hR hs hmem i))
        fun a b hab hsub φ hφ ha hb => ?_
      have hu : uIcc a b ⊆ s := by rwa [uIcc_of_le hab.le]
      have hfirst := hasDerivAt_action_rigid (B := B) (U := U) (hD := hD) (hU := hU) hs hc hR hu
        hmem (η := fun t => φ t • unit k) (hφ.smul contDiff_const)
        (Q := fun _ _ => ContinuousLinearMap.id ℝ Space) contDiff_const fun _ => rfl
      have h0 := h.stationary a b hab hsub (fun t => φ t • unit k) (hφ.smul contDiff_const)
        (by simp [ha]) (by simp [hb]) (fun _ _ => ContinuousLinearMap.id ℝ Space) contDiff_const
        (fun _ _ => ⟨fun _ _ => rfl, by simp⟩) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      rw [h0.unique hfirst]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have hφd : HasDerivAt φ (deriv φ t) t :=
        ((hφ.differentiable (by simp)) t).hasDerivAt
      have hd : deriv (fun r => φ r • unit k) t = deriv φ t • unit k :=
        (hφd.smul_const (unit k)).deriv
      have hsum : ∑ i, B.mass i * ⟪deriv c t + deriv R t (B.pos i), unit k⟫_ℝ
          = B.totalMass * ⟪unit k, deriv c t⟫_ℝ := by
        conv_lhs => simp only [← real_inner_smul_left]
        rw [← sum_inner, htrans hs hc hR t (hu ‹_›), real_inner_smul_left, real_inner_comm (unit k)]
      simp only [deriv_const, FunLike.coe_zero, Pi.zero_apply, add_zero, hd,
        real_inner_smul_right]
      rw [← hsum, inner_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_comm (particleForce U (rigidPath B c R t) i) (unit k)]
      ring
    -- rotations: `dL/dt = N`
    have hrot : ∀ k : Fin 3, ∀ t ∈ s,
        HasDerivAt (fun t => ⟪unit k, spin B R t⟫_ℝ)
          (⟪unit k, torque B R (particleForce U (rigidPath B c R t)) t⟫_ℝ) t := by
      intro k
      have hRc : ContinuousOn R s := hR.continuousOn
      refine hasDerivAt_of_integral_eq_zero hs
        (contDiffOn_const.inner ℝ (contDiffOn_spin hs hR))
        (continuousOn_const.inner (continuousOn_finsetSum _ fun i _ =>
          (crossL.continuous.comp_continuousOn (hRc.clm_apply continuousOn_const)).clm_apply
            (hforce hc hR hs hmem i)))
        fun a b hab hsub φ hφ ha hb => ?_
      have hu : uIcc a b ⊆ s := by rwa [uIcc_of_le hab.le]
      set Q : ℝ → ℝ → Space →L[ℝ] Space := fun ε t => axisRotation (unit k) (ε * φ t) with hQ
      have hn : ‖unit k‖ = 1 := by simp
      have hQs : ContDiff ℝ ∞ (Function.uncurry Q) :=
        (contDiff_axisRotation (unit k)).comp (contDiff_fst.mul (hφ.comp contDiff_snd))
      have hQ0 : ∀ t, Q 0 t = ContinuousLinearMap.id ℝ Space := fun t => by simp [hQ]
      have hQ' : ∀ t, deriv (fun ε => Q ε t) 0 = φ t • crossL (unit k) := fun t => by
        have h1 := (hasDerivAt_axisRotation (unit k) (0 * φ t)).scomp (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).mul_const (φ t))
        refine h1.deriv.trans ?_
        simp
        exact Or.inr (by ext; simp)
      have hfirst := hasDerivAt_action_rigid (B := B) (U := U) (hD := hD) (hU := hU) hs hc hR hu
        hmem (η := fun _ => 0) contDiff_const hQs hQ0
      have h0 := h.stationary a b hab hsub (fun _ => 0) contDiff_const rfl rfl Q hQs
        (fun ε t => isRotation_axisRotation hn _) hQ0 (fun ε => by simp [hQ, ha])
        (fun ε => by simp [hQ, hb])
      rw [h0.unique hfirst]
      refine intervalIntegral.integral_congr fun t ht => ?_
      have hts : t ∈ s := hu ht
      have hφd : HasDerivAt φ (deriv φ t) t :=
        ((hφ.differentiable (by simp)) t).hasDerivAt
      have hd : ∀ i, deriv (fun r => (0 : Space) + deriv (fun ε => Q ε r) 0 (R r (B.pos i))) t
          = deriv φ t • cross (unit k) (R t (B.pos i))
            + φ t • cross (unit k) (deriv R t (B.pos i)) := fun i => by
        have h1 : (fun r => (0 : Space) + deriv (fun ε => Q ε r) 0 (R r (B.pos i)))
            = fun r => φ r • crossL (unit k) (R r (B.pos i)) := funext fun r => by
          simp [hQ']
        rw [h1]
        have h2 := hφd.smul ((crossL (unit k)).hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_arm hs hR hts (B.pos i)))
        rw [add_comm] at h2
        exact h2.deriv
      -- `∑ m ṙ × ẋ = 0` and `∑ m r × ẋ = L`
      have h1 : ∑ i, B.mass i • cross (deriv R t (B.pos i)) (deriv c t + deriv R t (B.pos i))
          = 0 := by
        simp only [cross_add_right, cross_self, add_zero, harm]
      have h2 : ∑ i, B.mass i • cross (R t (B.pos i)) (deriv c t + deriv R t (B.pos i))
          = spin B R t := by
        simp only [cross_add_right, smul_add, Finset.sum_add_distrib, harm, zero_add]
        rfl
      have hterm : ∀ i, (⟪particleForce U (rigidPath B c R t) i,
            (0 : Space) + deriv (fun ε => Q ε t) 0 (R t (B.pos i))⟫_ℝ
          + B.mass i * ⟪deriv c t + deriv R t (B.pos i),
            deriv (fun r => (0 : Space) + deriv (fun ε => Q ε r) 0 (R r (B.pos i))) t⟫_ℝ)
          = φ t * (⟪unit k, cross (R t (B.pos i)) (particleForce U (rigidPath B c R t) i)⟫_ℝ
              + ⟪unit k, B.mass i
                • cross (deriv R t (B.pos i)) (deriv c t + deriv R t (B.pos i))⟫_ℝ)
            + deriv φ t * ⟪unit k, B.mass i
                • cross (R t (B.pos i)) (deriv c t + deriv R t (B.pos i))⟫_ℝ := fun i => by
        rw [hd i, hQ', zero_add, FunLike.coe_smul, Pi.smul_apply, crossL_apply, inner_add_right,
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_smul_right,
          inner_cross_cycle (particleForce U (rigidPath B c R t) i),
          inner_cross_cycle (deriv c t + deriv R t (B.pos i)) (unit k) (deriv R t (B.pos i)),
          inner_cross_cycle (deriv c t + deriv R t (B.pos i)) (unit k) (R t (B.pos i))]
        ring
      simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← inner_sum]
      rw [h1, h2, inner_zero_right, add_zero]
      rfl
    refine ⟨hs, hc, hR, h.isRotation, hmem, fun t ht => ⟨?_, ?_⟩⟩
    · ext k
      have h1 := htr k t ht
      have h2 : HasDerivAt (fun t => B.totalMass * ⟪unit k, deriv c t⟫_ℝ)
          (B.totalMass * ⟪unit k, deriv (deriv c) t⟫_ℝ) t := by
        have := ((hasDerivAt_const t (unit k)).inner ℝ
          (differentiableAt_deriv_of_contDiffOn hs hc ht).hasDerivAt).const_mul B.totalMass
        simpa using this
      have h3 := h2.unique h1
      simpa [EuclideanSpace.inner_single_left] using h3
    · have h1 := (hasDerivAt_spin (B := B) hs hR ht)
      have h2 : ∑ i, B.mass i • cross (R t (B.pos i)) (deriv (deriv R) t (B.pos i))
          = torque B R (particleForce U (rigidPath B c R t)) t := by
        ext k
        have h3 := ((hasDerivAt_const t (unit k)).inner ℝ h1).unique (by
          simpa using hrot k t ht)
        simpa [EuclideanSpace.inner_single_left] using h3
      rwa [h2] at h1
  · rintro ⟨hs, hc, hR, hrot, hmem, heq⟩
    refine ⟨hs, hc, hR, hrot, hmem, fun a b hab hsub η hη hηa hηb Q hQ _ hQ0 hQa hQb => ?_⟩
    have hu : uIcc a b ⊆ s := by rwa [uIcc_of_le hab.le]
    have hfirst := hasDerivAt_action_rigid (B := B) (U := U) (hD := hD) (hU := hU) hs hc hR hu
      hmem hη hQ hQ0
    set Q' : ℝ → Space →L[ℝ] Space := fun t => deriv (fun ε => Q ε t) 0 with hQ'def
    have hQ'fd : Q' = fun r => fderiv ℝ (Function.uncurry Q) (0, r) (1, 0) := funext fun r => by
      have h1 := ((hQ.differentiable (by simp)) ((0 : ℝ), r)).hasFDerivAt.comp_hasDerivAt
        (f := fun ε => (ε, r)) 0 ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 r))
      exact h1.deriv
    have hQ' : ContDiff ℝ ∞ Q' := by
      rw [hQ'fd]
      exact ((hQ.fderiv_right (m := ∞) (by simp)).comp
        (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
    have hQd : ∀ r, HasDerivAt (fun ε => Q ε r) (Q' r) 0 := fun r => by
      have : ContDiff ℝ ∞ fun ε => Q ε r := hQ.comp (contDiff_id.prodMk contDiff_const)
      exact ((this.differentiable (by simp)) 0).hasDerivAt
    -- the infinitesimal rotation `Q'` is antisymmetric, hence a cross product
    have hskew : ∀ t x y, ⟪Q' t x, y⟫_ℝ = -⟪x, Q' t y⟫_ℝ := by
      intro t x y
      have h1 := (hasDerivAt_rotation_apply (hQd t) x).inner ℝ
        (hasDerivAt_rotation_apply (hQd t) y)
      have h2 : HasDerivAt (fun ε => ⟪Q ε t x, Q ε t y⟫_ℝ) 0 0 := by
        have : (fun ε => ⟪Q ε t x, Q ε t y⟫_ℝ) = fun _ => ⟪x, y⟫_ℝ := funext fun ε =>
          (‹∀ ε t, IsRotation (Q ε t)› ε t).inner_map x y
        rw [this]
        exact hasDerivAt_const _ _
      have h3 := h1.unique h2
      simp only [hQ0, coe_id', id_eq] at h3
      linarith
    set θ : ℝ → Space := fun t => axial (Q' t) with hθdef
    have hθ : ContDiff ℝ ∞ θ := axialL.contDiff.comp hQ'
    have hQ'θ : ∀ t w, Q' t w = cross (θ t) w := fun t w => (cross_axial (hskew t) w).symm
    -- the variation of each particle vanishes at the end points
    have hQ'end : ∀ t, (∀ ε, Q ε t = ContinuousLinearMap.id ℝ Space) → Q' t = 0 := by
      intro t ht
      change deriv (fun ε => Q ε t) 0 = 0
      rw [funext ht, deriv_const]
    set δ : ι → ℝ → Space := fun i t => η t + Q' t (R t (B.pos i)) with hδdef
    set δ' : ι → ℝ → Space := fun i t => deriv (δ i) t with hδ'def
    have hR1 : ContDiffOn ℝ 1 R s := hR.of_le (by norm_num)
    have hδ1 : ∀ i, ContDiffOn ℝ 1 (δ i) s := fun i =>
      ((hη.of_le (by exact_mod_cast le_top)).contDiffOn).add
        (((hQ'.of_le (by exact_mod_cast le_top)).contDiffOn).clm_apply
          (hR1.clm_apply contDiffOn_const))
    have hδd : ∀ i, ∀ t ∈ s, HasDerivAt (δ i) (δ' i t) t := fun i t ht =>
      (((hδ1 i).contDiffAt (hs.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt
    -- the integrand is the total derivative of `∑ m ⟪ẋ, δ⟫`
    set P : ℝ → ℝ := fun t => ∑ i, B.mass i * ⟪deriv c t + deriv R t (B.pos i), δ i t⟫_ℝ with hP
    set g : ℝ → ℝ := fun t => ∑ i, (⟪particleForce U (rigidPath B c R t) i, δ i t⟫_ℝ
      + B.mass i * ⟪deriv c t + deriv R t (B.pos i), δ' i t⟫_ℝ) with hg
    have hPd : ∀ t ∈ s, HasDerivAt P (g t) t := by
      intro t ht
      have hcdd := (differentiableAt_deriv_of_contDiffOn hs hc ht).hasDerivAt
      have h1 : HasDerivAt P (∑ i, B.mass i *
          (⟪deriv c t + deriv R t (B.pos i), δ' i t⟫_ℝ
            + ⟪deriv (deriv c) t + deriv (deriv R) t (B.pos i), δ i t⟫_ℝ)) t :=
        HasDerivAt.fun_sum fun i _ =>
          ((hcdd.add (hasDerivAt_arm_velocity hs hR ht (B.pos i))).inner ℝ
            (hδd i t ht)).const_mul (B.mass i)
      refine h1.congr_deriv ?_
      obtain ⟨hcm, hsp⟩ := heq t ht
      -- the remaining terms vanish by the equations of motion
      have hN : torque B R (particleForce U (rigidPath B c R t)) t
          = ∑ i, B.mass i • cross (R t (B.pos i)) (deriv (deriv R) t (B.pos i)) :=
        hsp.unique (hasDerivAt_spin hs hR ht)
      have hzero : ∑ i, ⟪particleForce U (rigidPath B c R t) i
          - B.mass i • (deriv (deriv c) t + deriv (deriv R) t (B.pos i)), δ i t⟫_ℝ = 0 := by
        have h2 : ∑ i, (particleForce U (rigidPath B c R t) i
            - B.mass i • (deriv (deriv c) t + deriv (deriv R) t (B.pos i))) = 0 := by
          simp only [smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            sum_mass_smul_apply hB, add_zero]
          rw [← Finset.sum_smul, ← hcm, Body.totalMass, sub_self]
        have h3 : ∑ i, cross (R t (B.pos i)) (particleForce U (rigidPath B c R t) i
            - B.mass i • (deriv (deriv c) t + deriv (deriv R) t (B.pos i))) = 0 := by
          have h4 : ∀ i, cross (R t (B.pos i)) (particleForce U (rigidPath B c R t) i
              - B.mass i • (deriv (deriv c) t + deriv (deriv R) t (B.pos i)))
              = cross (R t (B.pos i)) (particleForce U (rigidPath B c R t) i)
                - B.mass i • cross (R t (B.pos i)) (deriv (deriv c) t)
                - B.mass i • cross (R t (B.pos i)) (deriv (deriv R) t (B.pos i)) := fun i => by
            simp only [← crossL_apply, map_sub, map_smul, map_add, smul_add]
            abel
          simp only [h4, Finset.sum_sub_distrib, harm, sub_zero]
          rw [← hN, torque, sub_self]
        have h5 : ∀ i, ⟪particleForce U (rigidPath B c R t) i
              - B.mass i • (deriv (deriv c) t + deriv (deriv R) t (B.pos i)), δ i t⟫_ℝ
            = ⟪particleForce U (rigidPath B c R t) i
              - B.mass i • (deriv (deriv c) t + deriv (deriv R) t (B.pos i)), η t⟫_ℝ
              + ⟪θ t, cross (R t (B.pos i)) (particleForce U (rigidPath B c R t) i
              - B.mass i • (deriv (deriv c) t + deriv (deriv R) t (B.pos i)))⟫_ℝ := fun i => by
          simp only [hδdef]
          rw [inner_add_right, hQ'θ, inner_cross_cycle]
        simp only [h5, Finset.sum_add_distrib, ← sum_inner, ← inner_sum]
        rw [h2, h3, inner_zero_left, inner_zero_right, add_zero]
      rw [← sub_eq_zero, hg]
      dsimp only
      rw [← Finset.sum_sub_distrib, ← neg_eq_zero, ← Finset.sum_neg_distrib, ← hzero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sub_left, real_inner_smul_left]
      ring
    have hgc : ContinuousOn g s := by
      have hc1 : ContinuousOn (deriv c) s := hc.continuousOn_deriv_of_isOpen hs (by norm_num)
      have hR1' : ContinuousOn (deriv R) s := hR.continuousOn_deriv_of_isOpen hs (by norm_num)
      refine continuousOn_finsetSum _ fun i _ => ?_
      exact ((hforce hc hR hs hmem i).inner (hδ1 i).continuousOn).add
        (continuousOn_const.mul ((hc1.add (hR1'.clm_apply continuousOn_const)).inner
          ((hδ1 i).continuousOn_deriv_of_isOpen hs le_rfl)))
    have hzero : ∫ t in a..b, g t = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hPd t (hu ht))
        (hgc.mono hu).intervalIntegrable]
      have hend : ∀ t, η t = 0 → Q' t = 0 → P t = 0 := by
        intro t h1 h2
        simp [hP, hδdef, h1, h2]
      rw [hend a hηa (hQ'end a hQa), hend b hηb (hQ'end b hQb), sub_self]
    change HasDerivAt _ (∫ t in a..b, g t) 0 at hfirst
    rwa [hzero] at hfirst

/-! ### Euler's equations -/

/-- The adjoint as a real linear map, to differentiate it. -/
noncomputable def adjointL : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => adjoint A
      map_add' := fun A B => map_add _ A B
      map_smul' := fun r A => by
        rw [map_smulₛₗ]
        simp }

/-- The angular velocity of a twice differentiable rotation is differentiable. -/
theorem differentiableAt_bodyAngularVelocity (hs : IsOpen s) (hR : ContDiffOn ℝ 2 R s)
    (ht : t ∈ s) : DifferentiableAt ℝ (bodyAngularVelocity R) t := by
  have h1 : DifferentiableAt ℝ (fun r => adjointL (R r)) t :=
    adjointL.differentiableAt.comp t (differentiableAt_of_contDiffOn hs hR ht)
  exact axialL.differentiableAt.comp t
    (h1.clm_comp (differentiableAt_deriv_of_contDiffOn hs hR ht))

/-- `dL/dt = R (I Ω̇ + Ω × I Ω)`. -/
theorem hasDerivAt_spin_body (hs : IsOpen s) (hR : ContDiffOn ℝ 2 R s)
    (hrot : ∀ r ∈ s, IsRotation (R r)) (ht : t ∈ s) :
    HasDerivAt (spin B R)
      (R t (B.inertia (deriv (bodyAngularVelocity R) t)
        + cross (bodyAngularVelocity R t) (B.inertia (bodyAngularVelocity R t)))) t := by
  have hRd := differentiableAt_of_contDiffOn hs hR ht
  have hΩ := (differentiableAt_bodyAngularVelocity hs hR ht).hasDerivAt
  have h := hRd.hasDerivAt.clm_apply (B.inertia.hasFDerivAt.comp_hasDerivAt t hΩ)
  have h' : HasDerivAt (spin B R) _ t := h.congr_of_eventuallyEq <| by
    filter_upwards [hs.mem_nhds ht] with r hr
    exact spin_eq hs hrot hr (differentiableAt_of_contDiffOn hs hR hr)
  refine h'.congr_deriv ?_
  rw [deriv_rotation_apply_body hs hrot ht hRd, map_add, add_comm, Function.comp_apply]

/-- **Euler's equations**: the principle of stationary action for a rigid body is equivalent to
`M c̈ = F` and `I Ω̇ + Ω × I Ω = N`, with the torque `N` in the body frame. -/
theorem isStationaryRigidOn_iff_euler [DecidableEq ι] (hB : B.IsCentered) :
    IsStationaryRigidOn B (particleLagrangian B U D hD hU) s c R ↔
      IsOpen s ∧ ContDiffOn ℝ 2 c s ∧ ContDiffOn ℝ 2 R s ∧ (∀ t ∈ s, IsRotation (R t))
        ∧ (∀ t ∈ s, rigidPath B c R t ∈ D)
        ∧ ∀ t ∈ s, B.totalMass • deriv (deriv c) t = ∑ i, particleForce U (rigidPath B c R t) i
          ∧ B.inertia (deriv (bodyAngularVelocity R) t)
              + cross (bodyAngularVelocity R t) (B.inertia (bodyAngularVelocity R t))
            = adjoint (R t) (torque B R (particleForce U (rigidPath B c R t)) t) := by
  rw [isStationaryRigidOn_iff hB]
  refine and_congr_right fun hs => and_congr_right fun _ => and_congr_right fun hR =>
    and_congr_right fun hrot => and_congr_right fun _ => forall₂_congr fun t ht =>
      and_congr_right fun _ => ?_
  have h := hasDerivAt_spin_body (B := B) hs hR hrot ht
  constructor
  · intro hsp
    rw [hsp.unique h, (hrot t ht).adjoint_apply_apply]
  · intro heq
    rw [heq, (hrot t ht).apply_adjoint_apply] at h
    exact h

end PhysicsMath.ClassicalMechanics.RigidBodies
