module

public import PhysicsMath.Mathematics.OrthonormalPair
public import PhysicsMath.ClassicalMechanics.Kepler.EccentricAnomaly
public import PhysicsMath.ClassicalMechanics.Kepler.Orbit
public import PhysicsMath.ClassicalMechanics.Lagrangian.Newton

/-!
# Elliptic motion and Kepler's third law

The explicit solutions of the Kepler problem with negative energy:
`x(t) = a (cos u - e) P + a √(1 - e²) (sin u) Q`, where `P` and `Q` are orthonormal vectors and the
eccentric anomaly `u` solves Kepler's equation `u - e sin u = ω (t - t₀)`. This is a motion if
`ω² a³ = k/m` (**Kepler's third law**). `P` points to the periapsis, which the particle passes at
the time `t₀`. `Kepler/Period.lean` shows that there are no other motions of negative energy and
nonzero angular momentum.

The period is `T = 2π/ω`, so that `T² = 4π² m a³/k`, and `T` is the smallest period. The energy is
`-k/(2a)`.

## Physical assumptions
- The principle of stationary action (through `Newtonian.Motion`, see `Lagrangian/Newton.lean`).

The system itself is an input: a particle of mass `m` in the potential `-k/‖x‖`.

## Main results
- `ellipticMotion`: the solution, a motion of the system
- `periodic_ellipsePosition`: it has the period `2π/ω`
- `ellipsePosition_eq_iff`: and no smaller one
- `third_law`: `T² = 4π² m a³/k`
- `energy_ellipticMotion`, `eccentricityVector_ellipticMotion`: its constants of motion

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §15
-/

@[expose] public section

open Real
open scoped InnerProductSpace

namespace PhysicsMath.ClassicalMechanics.Kepler

open Newtonian Lagrangian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a e ω t₀ : ℝ} {P Q : E}

/-- The data of an ellipse traversed around one of its foci: the semi-major axis `a`, the
eccentricity `e`, the mean angular velocity `ω`, and the orthonormal directions `P` (to the
periapsis) and `Q` (of the velocity there). -/
structure IsEllipseData (a e ω : ℝ) (P Q : E) : Prop where
  a_pos : 0 < a
  e_nonneg : 0 ≤ e
  e_lt_one : e < 1
  ω_pos : 0 < ω
  norm_P : ‖P‖ = 1
  norm_Q : ‖Q‖ = 1
  inner_PQ : ⟪P, Q⟫_ℝ = 0

/-- The position `a (cos u - e) P + a √(1 - e²) (sin u) Q` with `u - e sin u = ω (t - t₀)`. -/
noncomputable def ellipsePosition (a e ω t₀ : ℝ) (P Q : E) (t : ℝ) : E :=
  (a * (cos (eccentricAnomaly e (ω * (t - t₀))) - e)) • P
    + (a * √(1 - e ^ 2) * sin (eccentricAnomaly e (ω * (t - t₀)))) • Q

/-- The velocity of the elliptic motion. -/
noncomputable def ellipseVelocity (a e ω t₀ : ℝ) (P Q : E) (t : ℝ) : E :=
  (a * ω / (1 - e * cos (eccentricAnomaly e (ω * (t - t₀))))) •
    ((-sin (eccentricAnomaly e (ω * (t - t₀)))) • P
      + (√(1 - e ^ 2) * cos (eccentricAnomaly e (ω * (t - t₀)))) • Q)

namespace IsEllipseData

variable (h : IsEllipseData a e ω P Q)
include h

theorem abs_e_lt_one : |e| < 1 := by
  rw [abs_of_nonneg h.e_nonneg]
  exact h.e_lt_one

theorem sq_sqrt_one_sub : √(1 - e ^ 2) ^ 2 = 1 - e ^ 2 := by
  refine sq_sqrt (sub_nonneg.2 ?_)
  exact pow_le_one₀ h.e_nonneg h.e_lt_one.le

theorem sqrt_one_sub_pos : 0 < √(1 - e ^ 2) :=
  sqrt_pos.2 (sub_pos.2 (pow_lt_one₀ h.e_nonneg h.e_lt_one two_ne_zero))

/-- The inner product of two vectors of the plane of the orbit. -/
theorem inner_comb (α β γ δ : ℝ) :
    ⟪α • P + β • Q, γ • P + δ • Q⟫_ℝ = α * γ + β * δ :=
  Mathematics.inner_add_smul_add_smul h.norm_P h.norm_Q h.inner_PQ α β γ δ

/-- The distance from the centre is `a (1 - e cos u)`. -/
theorem norm_ellipsePosition (t : ℝ) :
    ‖ellipsePosition a e ω t₀ P Q t‖ = a * (1 - e * cos (eccentricAnomaly e (ω * (t - t₀)))) := by
  have hpos := mul_pos h.a_pos
    (one_sub_mul_cos_pos h.abs_e_lt_one (eccentricAnomaly e (ω * (t - t₀))))
  rw [← sq_eq_sq₀ (norm_nonneg _) hpos.le, ← real_inner_self_eq_norm_sq, ellipsePosition,
    h.inner_comb]
  set u := eccentricAnomaly e (ω * (t - t₀))
  linear_combination a ^ 2 * sin u ^ 2 * h.sq_sqrt_one_sub
    + a ^ 2 * (1 - e ^ 2) * sin_sq_add_cos_sq u

/-- The particle never reaches the centre. -/
theorem ellipsePosition_ne_zero (t : ℝ) : ellipsePosition a e ω t₀ P Q t ≠ 0 := by
  rw [← norm_ne_zero_iff, h.norm_ellipsePosition]
  exact (mul_pos h.a_pos (one_sub_mul_cos_pos h.abs_e_lt_one _)).ne'

/-- The rate of change of the eccentric anomaly. -/
theorem hasDerivAt_anomaly (t : ℝ) :
    HasDerivAt (fun r => eccentricAnomaly e (ω * (r - t₀)))
      (ω / (1 - e * cos (eccentricAnomaly e (ω * (t - t₀))))) t := by
  have hθ : HasDerivAt (fun r => ω * (r - t₀)) ω t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).const_mul ω
  exact ((hasDerivAt_eccentricAnomaly h.abs_e_lt_one _).comp t hθ).congr_deriv
    (by rw [inv_mul_eq_div])

theorem hasDerivAt_ellipsePosition (t : ℝ) :
    HasDerivAt (ellipsePosition a e ω t₀ P Q) (ellipseVelocity a e ω t₀ P Q t) t := by
  have hu := h.hasDerivAt_anomaly (t₀ := t₀) t
  refine (((hu.cos.sub_const e).const_mul a |>.smul_const P).fun_add
    ((hu.sin.const_mul (a * √(1 - e ^ 2))).smul_const Q)).congr_deriv ?_
  rw [ellipseVelocity, smul_add, smul_smul, smul_smul]
  congr 2 <;> ring

/-- The acceleration is `-ω² a³ x/‖x‖³`. -/
theorem hasDerivAt_ellipseVelocity (t : ℝ) :
    HasDerivAt (ellipseVelocity a e ω t₀ P Q)
      (-(ω ^ 2 * a ^ 3 / ‖ellipsePosition a e ω t₀ P Q t‖ ^ 3) • ellipsePosition a e ω t₀ P Q t)
      t := by
  have hu := h.hasDerivAt_anomaly (t₀ := t₀) t
  have hD := (one_sub_mul_cos_pos h.abs_e_lt_one (eccentricAnomaly e (ω * (t - t₀)))).ne'
  have ha := h.a_pos.ne'
  have hfac := (hasDerivAt_const t (a * ω)).fun_div ((hu.cos.const_mul e).const_sub 1) hD
  have hvec := (hu.sin.fun_neg.smul_const P).fun_add
    ((hu.cos.const_mul (√(1 - e ^ 2))).smul_const Q)
  refine (hfac.fun_smul hvec).congr_deriv ?_
  rw [h.norm_ellipsePosition, ellipsePosition]
  set u := eccentricAnomaly e (ω * (t - t₀)) with hu'
  have hs : sin u ^ 2 = 1 - cos u ^ 2 := sin_sq u
  match_scalars
  · field_simp
    linear_combination (a * ω ^ 2 * e) * hs
  · field_simp
    ring

end IsEllipseData

variable [CompleteSpace E] {m k : ℝ} {hm : 0 < m}

/-- **The elliptic motion**: for `ω² a³ = k/m` this is a motion of the Kepler system. -/
noncomputable def ellipticMotion (m k : ℝ) (hm : 0 < m) (h : IsEllipseData a e ω P Q) (t₀ : ℝ)
    (h3 : ω ^ 2 * a ^ 3 = k / m) : Motion (kepler E m k hm) where
  position := ellipsePosition a e ω t₀ P Q
  velocity := ellipseVelocity a e ω t₀ P Q
  acceleration t :=
    -(ω ^ 2 * a ^ 3 / ‖ellipsePosition a e ω t₀ P Q t‖ ^ 3) • ellipsePosition a e ω t₀ P Q t
  mem_domain := h.ellipsePosition_ne_zero
  hasDerivAt_position := h.hasDerivAt_ellipsePosition
  hasDerivAt_velocity := h.hasDerivAt_ellipseVelocity
  second_law t := by
    rw [force_kepler (h.ellipsePosition_ne_zero t), smul_smul]
    change (m * _) • _ = _
    congr 1
    have hm' := hm.ne'
    rw [h3]
    field_simp

/-- The elliptic motion makes the action stationary. -/
theorem isStationary_ellipsePosition (h : IsEllipseData a e ω P Q) (t₀ : ℝ)
    (h3 : ω ^ 2 * a ^ 3 = k / m) :
    IsStationary (keplerLagrangian E m k hm) (ellipsePosition a e ω t₀ P Q) :=
  isStationary_position contDiffOn_potential_kepler (ellipticMotion m k hm h t₀ h3)

omit [CompleteSpace E]

/-- The elliptic motion has the period `2π/ω`. -/
theorem periodic_ellipsePosition (h : IsEllipseData a e ω P Q) (t₀ : ℝ) :
    Function.Periodic (ellipsePosition a e ω t₀ P Q) (2 * π / ω) := by
  intro t
  have hω := h.ω_pos.ne'
  have harg : ω * (t + 2 * π / ω - t₀) = ω * (t - t₀) + ((1 : ℤ) : ℝ) * (2 * π) := by
    push_cast
    field_simp
    ring
  simp only [ellipsePosition, harg, eccentricAnomaly_add_int_mul_two_pi h.abs_e_lt_one,
    cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- **`2π/ω` is the smallest period**: the particle is at the periapsis at the times
`t₀ + n · 2π/ω` with an integer `n`, and at no other times. -/
theorem ellipsePosition_eq_iff (h : IsEllipseData a e ω P Q) (t₀ τ : ℝ) :
    ellipsePosition a e ω t₀ P Q (t₀ + τ) = ellipsePosition a e ω t₀ P Q t₀
      ↔ ∃ n : ℤ, τ = n * (2 * π / ω) := by
  have hω := h.ω_pos.ne'
  constructor
  · intro heq
    have h0 : eccentricAnomaly e (ω * (t₀ - t₀)) = 0 :=
      eccentricAnomaly_eq h.abs_e_lt_one (by simp)
    set u := eccentricAnomaly e (ω * (t₀ + τ - t₀)) with hu
    have hP := congrArg (fun y => ⟪y, (1 : ℝ) • P + (0 : ℝ) • Q⟫_ℝ) heq
    simp only [ellipsePosition, h.inner_comb, h0, ← hu, cos_zero, sin_zero, mul_one,
      mul_zero, add_zero] at hP
    have hcos : cos u = 1 := by
      have := mul_left_cancel₀ h.a_pos.ne' hP
      linarith
    obtain ⟨n, hn⟩ := (cos_eq_one_iff u).1 hcos
    refine ⟨n, ?_⟩
    have hk := eccentricAnomaly_kepler h.abs_e_lt_one (ω * (t₀ + τ - t₀))
    have hsin : sin (n * (2 * π)) = 0 := by
      rw [← zero_add (n * (2 * π)), sin_add_int_mul_two_pi, sin_zero]
    rw [← hu, ← hn, hsin, mul_zero, sub_zero, add_sub_cancel_left] at hk
    field_simp
    linear_combination -hk
  · rintro ⟨n, rfl⟩
    exact ((periodic_ellipsePosition h t₀).int_mul n) t₀

/-- A mass for which the frequency of an ellipse satisfies Kepler's relation is not zero. -/
theorem IsEllipseData.mass_ne_zero (h : IsEllipseData a e ω P Q) (h3 : ω ^ 2 * a ^ 3 = k / m) :
    m ≠ 0 := by
  rintro rfl
  rw [div_zero] at h3
  exact (mul_pos (pow_pos h.ω_pos 2) (pow_pos h.a_pos 3)).ne' h3

/-- **Kepler's third law**: the square of the period `T = 2π/ω` is proportional to the cube of the
semi-major axis, `T² = 4π² m a³/k`. -/
theorem third_law (h : IsEllipseData a e ω P Q) (h3 : ω ^ 2 * a ^ 3 = k / m) :
    (2 * π / ω) ^ 2 = 4 * π ^ 2 * m * a ^ 3 / k := by
  have hω := h.ω_pos.ne'
  have hm' := h.mass_ne_zero h3
  have ha' := h.a_pos.ne'
  have hk' : k = ω ^ 2 * a ^ 3 * m := by
    rw [h3]
    field_simp
  rw [hk']
  field_simp
  ring

/-- The energy of the elliptic motion is `-k/(2a)`. -/
theorem energy_ellipticMotion (h : IsEllipseData a e ω P Q)
    (h3 : ω ^ 2 * a ^ 3 = k / m) (t₀ t : ℝ) :
    energy m k (ellipsePosition a e ω t₀ P Q t) (ellipseVelocity a e ω t₀ P Q t)
      = -k / (2 * a) := by
  have hm' := h.mass_ne_zero h3
  have hk : k = m * (ω ^ 2 * a ^ 3) := by
    rw [h3]
    field_simp
  have hD := (one_sub_mul_cos_pos h.abs_e_lt_one (eccentricAnomaly e (ω * (t - t₀)))).ne'
  have ha := h.a_pos.ne'
  rw [energy, h.norm_ellipsePosition, ellipseVelocity, ← real_inner_self_eq_norm_sq,
    real_inner_smul_left, real_inner_smul_right, h.inner_comb, hk]
  set u := eccentricAnomaly e (ω * (t - t₀))
  have hs : sin u ^ 2 = 1 - cos u ^ 2 := sin_sq u
  field_simp
  linear_combination ω ^ 2 * hs + ω ^ 2 * cos u ^ 2 * h.sq_sqrt_one_sub

/-- The eccentricity vector of the elliptic motion is `e P`, so it points to the periapsis. -/
theorem eccentricityVector_ellipticMotion (h : IsEllipseData a e ω P Q)
    (h3 : ω ^ 2 * a ^ 3 = k / m) (t₀ t : ℝ) :
    eccentricityVector m k (ellipsePosition a e ω t₀ P Q t) (ellipseVelocity a e ω t₀ P Q t)
      = e • P := by
  have hm' := h.mass_ne_zero h3
  have hk : k = m * (ω ^ 2 * a ^ 3) := by
    rw [h3]
    field_simp
  have hD := (one_sub_mul_cos_pos h.abs_e_lt_one (eccentricAnomaly e (ω * (t - t₀)))).ne'
  have ha := h.a_pos.ne'
  have hω := h.ω_pos.ne'
  rw [eccentricityVector, ← real_inner_self_eq_norm_sq, h.norm_ellipsePosition, ellipsePosition,
    ellipseVelocity]
  simp only [real_inner_smul_left, real_inner_smul_right, h.inner_comb]
  rw [hk]
  set u := eccentricAnomaly e (ω * (t - t₀))
  have hs : sin u ^ 2 = 1 - cos u ^ 2 := sin_sq u
  have hb := h.sq_sqrt_one_sub
  match_scalars
  · field_simp
    linear_combination (cos u * (1 - e ^ 2)) * hs
      + (cos u * sin u ^ 2 - cos u ^ 2 * e + cos u ^ 3) * hb
  · field_simp
    linear_combination (sin u * √(1 - e ^ 2)) * hs

end PhysicsMath.ClassicalMechanics.Kepler
