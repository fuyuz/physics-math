module

public import PhysicsMath.ClassicalMechanics.Kepler.Period
public import PhysicsMath.ClassicalMechanics.Scattering.HyperbolicAnomaly

/-!
# Hyperbolic motion

A particle of mass `m` in the potential `-k/‖x‖` with `k ≠ 0` of either sign: the potential energy
is `κ/‖x‖` with `κ = -k`. Attraction is `k > 0`, repulsion `k < 0`; `σ = sign κ = -sign k` is `1`
for repulsion and `-1` for attraction. The explicit unbound motions are
`x(t) = a (e + σ cosh u) P + a √(e² - 1) (sinh u) Q`, where `P` and `Q` are orthonormal vectors,
`e > 1` and `u` solves `e sinh u + σ u = ω (t - t₀)`. The distance from the centre is
`r = a (e cosh u + σ)`. This is a motion for all times if `ω² a³ = -σ k/m`, that is,
`ω = √(|κ|/(m a³))`. The point of the orbit nearest to the centre lies in the direction `P`.

The energy is `|k|/(2a)`, so that `a = |κ|/(2E)`, and the angular momentum is `m a² ω √(e² - 1)`.
`Scattering/Unbound.lean` shows that there are no other motions of positive energy and nonzero
angular momentum.

## Physical assumptions
- The principle of stationary action (through `Newtonian.Motion`, see `Lagrangian/Newton.lean`).

The system itself is an input: a particle of mass `m` in the potential `-k/‖x‖`, with a fixed
centre. No screening, no radiation, no relativity.

## Main results
- `hyperbolicMotion`: the solution, a motion of the system
- `energy_hyperbolicMotion`, `eccentricityVector_hyperbolicMotion`,
  `angularMomentumNorm_hyperbolicMotion`: its constants of motion

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §15
-/

@[expose] public section

open Real
open scoped InnerProductSpace

namespace PhysicsMath.ClassicalMechanics.Scattering

open Newtonian Lagrangian Kepler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a e σ ω t₀ : ℝ} {P Q : E}

/-- The data of a hyperbola traversed with one focus at the centre: the semi-axis `a`, the
eccentricity `e > 1`, the sign `σ` of the potential, the rate `ω`, and the orthonormal directions
`P` (to the point nearest to the centre) and `Q` (of the velocity there). -/
structure IsHyperbolaData (a e σ ω : ℝ) (P Q : E) : Prop where
  a_pos : 0 < a
  one_lt_e : 1 < e
  /-- `1` for repulsion, `-1` for attraction. -/
  sign : σ = 1 ∨ σ = -1
  ω_pos : 0 < ω
  norm_P : ‖P‖ = 1
  norm_Q : ‖Q‖ = 1
  inner_PQ : ⟪P, Q⟫_ℝ = 0

/-- The position `a (e + σ cosh u) P + a √(e² - 1) (sinh u) Q` with
`e sinh u + σ u = ω (t - t₀)`. -/
noncomputable def hyperbolicPosition (a e σ ω t₀ : ℝ) (P Q : E) (t : ℝ) : E :=
  (a * (e + σ * cosh (hyperbolicAnomaly e σ (ω * (t - t₀))))) • P
    + (a * √(e ^ 2 - 1) * sinh (hyperbolicAnomaly e σ (ω * (t - t₀)))) • Q

/-- The velocity of the hyperbolic motion. -/
noncomputable def hyperbolicVelocity (a e σ ω t₀ : ℝ) (P Q : E) (t : ℝ) : E :=
  (a * ω / (e * cosh (hyperbolicAnomaly e σ (ω * (t - t₀))) + σ)) •
    ((σ * sinh (hyperbolicAnomaly e σ (ω * (t - t₀)))) • P
      + (√(e ^ 2 - 1) * cosh (hyperbolicAnomaly e σ (ω * (t - t₀)))) • Q)

namespace IsHyperbolaData

variable (h : IsHyperbolaData a e σ ω P Q)
include h

theorem abs_sigma : |σ| = 1 := by
  rcases h.sign with rfl | rfl <;> simp

theorem abs_sigma_le : |σ| ≤ 1 := h.abs_sigma.le

theorem sigma_sq : σ ^ 2 = 1 := by
  rcases h.sign with rfl | rfl <;> norm_num

theorem sq_sub_one_pos : 0 < e ^ 2 - 1 :=
  sub_pos.2 (one_lt_pow₀ h.one_lt_e two_ne_zero)

theorem sq_sqrt_sq_sub_one : √(e ^ 2 - 1) ^ 2 = e ^ 2 - 1 :=
  sq_sqrt h.sq_sub_one_pos.le

theorem sqrt_sq_sub_one_pos : 0 < √(e ^ 2 - 1) := sqrt_pos.2 h.sq_sub_one_pos

/-- The inner product of two vectors of the plane of the orbit. -/
theorem inner_comb (α β γ δ : ℝ) :
    ⟪α • P + β • Q, γ • P + δ • Q⟫_ℝ = α * γ + β * δ :=
  Mathematics.inner_add_smul_add_smul h.norm_P h.norm_Q h.inner_PQ α β γ δ

/-- `e cosh u + σ` is positive. -/
theorem denom_pos (u : ℝ) : 0 < e * cosh u + σ :=
  mul_cosh_add_pos h.one_lt_e h.abs_sigma_le u

/-- The distance from the centre is `a (e cosh u + σ)`. -/
theorem norm_hyperbolicPosition (t : ℝ) :
    ‖hyperbolicPosition a e σ ω t₀ P Q t‖
      = a * (e * cosh (hyperbolicAnomaly e σ (ω * (t - t₀))) + σ) := by
  have hpos := mul_pos h.a_pos (h.denom_pos (hyperbolicAnomaly e σ (ω * (t - t₀))))
  rw [← sq_eq_sq₀ (norm_nonneg _) hpos.le, ← real_inner_self_eq_norm_sq, hyperbolicPosition,
    h.inner_comb]
  set u := hyperbolicAnomaly e σ (ω * (t - t₀))
  linear_combination a ^ 2 * sinh u ^ 2 * h.sq_sqrt_sq_sub_one
    + a ^ 2 * (1 - e ^ 2) * cosh_sq u + a ^ 2 * (cosh u ^ 2 - 1) * h.sigma_sq

/-- The particle never reaches the centre. -/
theorem hyperbolicPosition_ne_zero (t : ℝ) : hyperbolicPosition a e σ ω t₀ P Q t ≠ 0 := by
  rw [← norm_ne_zero_iff, h.norm_hyperbolicPosition]
  exact (mul_pos h.a_pos (h.denom_pos _)).ne'

/-- The rate of change of the hyperbolic anomaly. -/
theorem hasDerivAt_anomaly (t : ℝ) :
    HasDerivAt (fun r => hyperbolicAnomaly e σ (ω * (r - t₀)))
      (ω / (e * cosh (hyperbolicAnomaly e σ (ω * (t - t₀))) + σ)) t := by
  have hθ : HasDerivAt (fun r => ω * (r - t₀)) ω t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).const_mul ω
  exact ((hasDerivAt_hyperbolicAnomaly h.one_lt_e h.abs_sigma_le _).comp t hθ).congr_deriv
    (by rw [inv_mul_eq_div])

theorem hasDerivAt_hyperbolicPosition (t : ℝ) :
    HasDerivAt (hyperbolicPosition a e σ ω t₀ P Q) (hyperbolicVelocity a e σ ω t₀ P Q t) t := by
  have hu := h.hasDerivAt_anomaly (t₀ := t₀) t
  refine ((((hu.cosh.const_mul σ).const_add e).const_mul a |>.smul_const P).fun_add
    ((hu.sinh.const_mul (a * √(e ^ 2 - 1))).smul_const Q)).congr_deriv ?_
  rw [hyperbolicVelocity, smul_add, smul_smul, smul_smul]
  congr 2 <;> ring

/-- The acceleration is `σ ω² a³ x/‖x‖³`. -/
theorem hasDerivAt_hyperbolicVelocity (t : ℝ) :
    HasDerivAt (hyperbolicVelocity a e σ ω t₀ P Q)
      ((σ * ω ^ 2 * a ^ 3 / ‖hyperbolicPosition a e σ ω t₀ P Q t‖ ^ 3)
        • hyperbolicPosition a e σ ω t₀ P Q t) t := by
  have hu := h.hasDerivAt_anomaly (t₀ := t₀) t
  have hD := (h.denom_pos (hyperbolicAnomaly e σ (ω * (t - t₀)))).ne'
  have ha := h.a_pos.ne'
  have hfac := (hasDerivAt_const t (a * ω)).fun_div ((hu.cosh.const_mul e).add_const σ) hD
  have hvec := ((hu.sinh.const_mul σ).smul_const P).fun_add
    ((hu.cosh.const_mul (√(e ^ 2 - 1))).smul_const Q)
  refine (hfac.fun_smul hvec).congr_deriv ?_
  rw [h.norm_hyperbolicPosition, hyperbolicPosition]
  set u := hyperbolicAnomaly e σ (ω * (t - t₀)) with hu'
  have hs : cosh u ^ 2 = sinh u ^ 2 + 1 := cosh_sq u
  match_scalars
  · field_simp
    linear_combination (a * ω ^ 2 * σ * e) * hs
  · field_simp
    ring

end IsHyperbolaData

variable [CompleteSpace E] {m k : ℝ} {hm : 0 < m}

/-- **The hyperbolic motion**: for `ω² a³ = -σ k/m` this is a motion of the Kepler system. -/
noncomputable def hyperbolicMotion (m k : ℝ) (hm : 0 < m) (h : IsHyperbolaData a e σ ω P Q)
    (t₀ : ℝ) (h3 : ω ^ 2 * a ^ 3 = -σ * k / m) : Motion (kepler E m k hm) where
  position := hyperbolicPosition a e σ ω t₀ P Q
  velocity := hyperbolicVelocity a e σ ω t₀ P Q
  acceleration t := (σ * ω ^ 2 * a ^ 3 / ‖hyperbolicPosition a e σ ω t₀ P Q t‖ ^ 3)
    • hyperbolicPosition a e σ ω t₀ P Q t
  mem_domain := h.hyperbolicPosition_ne_zero
  hasDerivAt_position := h.hasDerivAt_hyperbolicPosition
  hasDerivAt_velocity := h.hasDerivAt_hyperbolicVelocity
  second_law t := by
    rw [force_kepler (h.hyperbolicPosition_ne_zero t), smul_smul]
    change (m * _) • _ = _
    congr 1
    have hm' := hm.ne'
    have hk : σ * ω ^ 2 * a ^ 3 = -k / m := by
      rw [mul_assoc, h3]
      linear_combination (-k / m) * h.sigma_sq
    rw [hk]
    field_simp

/-- The hyperbolic motion makes the action stationary. -/
theorem isStationary_hyperbolicPosition (h : IsHyperbolaData a e σ ω P Q) (t₀ : ℝ)
    (h3 : ω ^ 2 * a ^ 3 = -σ * k / m) :
    IsStationary (keplerLagrangian E m k hm) (hyperbolicPosition a e σ ω t₀ P Q) :=
  isStationary_position contDiffOn_potential_kepler (hyperbolicMotion m k hm h t₀ h3)

omit [CompleteSpace E]

/-- A mass for which the rate of a hyperbolic motion satisfies Kepler's relation is not zero. -/
theorem IsHyperbolaData.mass_ne_zero (h : IsHyperbolaData a e σ ω P Q)
    (h3 : ω ^ 2 * a ^ 3 = -σ * k / m) : m ≠ 0 := by
  rintro rfl
  rw [div_zero] at h3
  exact (mul_pos (pow_pos h.ω_pos 2) (pow_pos h.a_pos 3)).ne' h3

/-- `k = -σ m ω² a³`: the sign of `k` is `-σ`. -/
theorem k_eq (h : IsHyperbolaData a e σ ω P Q) (h3 : ω ^ 2 * a ^ 3 = -σ * k / m) :
    k = -σ * m * (ω ^ 2 * a ^ 3) := by
  have hm' := h.mass_ne_zero h3
  rw [h3]
  field_simp
  linear_combination (-k) * h.sigma_sq

theorem k_ne_zero (h : IsHyperbolaData a e σ ω P Q)
    (h3 : ω ^ 2 * a ^ 3 = -σ * k / m) : k ≠ 0 := by
  rw [k_eq h h3]
  have hσ : σ ≠ 0 := by
    rcases h.sign with rfl | rfl <;> norm_num
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hσ) (h.mass_ne_zero h3))
    (mul_pos (pow_pos h.ω_pos 2) (pow_pos h.a_pos 3)).ne'

/-- The energy of the hyperbolic motion is `m ω² a²/2 > 0`, which is `|k|/(2a)`. -/
theorem energy_hyperbolicMotion (h : IsHyperbolaData a e σ ω P Q)
    (h3 : ω ^ 2 * a ^ 3 = -σ * k / m) (t₀ t : ℝ) :
    energy m k (hyperbolicPosition a e σ ω t₀ P Q t) (hyperbolicVelocity a e σ ω t₀ P Q t)
      = m * (a * ω) ^ 2 / 2 := by
  have hD := (h.denom_pos (hyperbolicAnomaly e σ (ω * (t - t₀)))).ne'
  have ha := h.a_pos.ne'
  have hm' := h.mass_ne_zero h3
  rw [energy, h.norm_hyperbolicPosition, hyperbolicVelocity, ← real_inner_self_eq_norm_sq,
    real_inner_smul_left, real_inner_smul_right, h.inner_comb]
  conv_lhs => rw [k_eq h h3]
  set u := hyperbolicAnomaly e σ (ω * (t - t₀))
  have hs : cosh u ^ 2 = sinh u ^ 2 + 1 := cosh_sq u
  field_simp
  linear_combination (ω ^ 2 * cosh u ^ 2) * h.sq_sqrt_sq_sub_one + ω ^ 2 * sinh u ^ 2 * h.sigma_sq
    - (ω ^ 2) * hs + ω ^ 2 * h.sigma_sq

/-- The eccentricity vector of the hyperbolic motion is `-σ e P`: it points to the periapsis for
attraction and away from it for repulsion. -/
theorem eccentricityVector_hyperbolicMotion (h : IsHyperbolaData a e σ ω P Q)
    (h3 : ω ^ 2 * a ^ 3 = -σ * k / m) (t₀ t : ℝ) :
    eccentricityVector m k (hyperbolicPosition a e σ ω t₀ P Q t)
      (hyperbolicVelocity a e σ ω t₀ P Q t) = (-σ * e) • P := by
  have hD := (h.denom_pos (hyperbolicAnomaly e σ (ω * (t - t₀)))).ne'
  have ha := h.a_pos.ne'
  have hω := h.ω_pos.ne'
  have hm' := h.mass_ne_zero h3
  have hσ : σ ≠ 0 := by
    rcases h.sign with rfl | rfl <;> norm_num
  rw [eccentricityVector, ← real_inner_self_eq_norm_sq, h.norm_hyperbolicPosition,
    hyperbolicPosition, hyperbolicVelocity]
  simp only [real_inner_smul_left, real_inner_smul_right, h.inner_comb]
  have hk : m / k = -σ / (ω ^ 2 * a ^ 3) := by
    conv_lhs => rw [k_eq h h3]
    field_simp
    linear_combination h.sigma_sq
  rw [hk]
  set u := hyperbolicAnomaly e σ (ω * (t - t₀))
  have hs : cosh u ^ 2 = sinh u ^ 2 + 1 := cosh_sq u
  have hb := h.sq_sqrt_sq_sub_one
  have hσ2 := h.sigma_sq
  set b := √(e ^ 2 - 1)
  obtain rfl | rfl : σ = 1 ∨ σ = -1 := h.sign
  · match_scalars
    · field_simp
      linear_combination (cosh u * (1 - e ^ 2)) * hs
        + (cosh u * sinh u ^ 2 - cosh u ^ 3 - e * cosh u ^ 2) * hb
    · field_simp
      linear_combination (b * sinh u) * hs
  · match_scalars
    · field_simp
      linear_combination (-(cosh u * (e ^ 2 - 1))) * hs
        - (cosh u ^ 3 - cosh u * sinh u ^ 2 - e * cosh u ^ 2) * hb
    · field_simp
      linear_combination (-(b * sinh u)) * hs

/-- The angular momentum of the hyperbolic motion is `m (a ω) (a √(e² - 1))`. -/
theorem angularMomentumNorm_hyperbolicMotion (h : IsHyperbolaData a e σ ω P Q) (t₀ t : ℝ) :
    angularMomentumNorm m (hyperbolicPosition a e σ ω t₀ P Q t)
      (hyperbolicVelocity a e σ ω t₀ P Q t) = m * ((a * ω) * (a * √(e ^ 2 - 1))) := by
  have hD := (h.denom_pos (hyperbolicAnomaly e σ (ω * (t - t₀)))).ne'
  have ha := h.a_pos
  have hω := h.ω_pos
  have hb := h.sqrt_sq_sub_one_pos
  have key : arealSq (hyperbolicPosition a e σ ω t₀ P Q t) (hyperbolicVelocity a e σ ω t₀ P Q t)
      = ((a * ω) * (a * √(e ^ 2 - 1))) ^ 2 := by
    rw [arealSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hyperbolicPosition,
      hyperbolicVelocity]
    simp only [real_inner_smul_left, real_inner_smul_right, h.inner_comb]
    set u := hyperbolicAnomaly e σ (ω * (t - t₀))
    have hs : cosh u ^ 2 = sinh u ^ 2 + 1 := cosh_sq u
    have hb2 := h.sq_sqrt_sq_sub_one
    set b := √(e ^ 2 - 1)
    have h1 : (a * (e + σ * cosh u) * (σ * sinh u) + a * b * sinh u * (b * cosh u)) ^ 2
        = a ^ 2 * sinh u ^ 2 * ((e * cosh u + σ) * e) ^ 2 := by
      have : a * (e + σ * cosh u) * (σ * sinh u) + a * b * sinh u * (b * cosh u)
          = a * sinh u * ((e * cosh u + σ) * e) := by
        linear_combination (a * sinh u * cosh u) * hb2 + (a * sinh u * cosh u) * h.sigma_sq
      rw [this]
      ring
    have h2 : (a * b * cosh u - 0) = a * b * cosh u := sub_zero _
    have h3 : (a * (e + σ * cosh u)) * (a * (e + σ * cosh u)) + a * b * sinh u * (a * b * sinh u)
        = (a * (e * cosh u + σ)) ^ 2 := by
      linear_combination (a ^ 2 * sinh u ^ 2) * hb2
        + a ^ 2 * (1 - e ^ 2) * hs + a ^ 2 * (cosh u ^ 2 - 1) * h.sigma_sq
    have h4 : (σ * sinh u) * (σ * sinh u) + b * cosh u * (b * cosh u)
        = sinh u ^ 2 + (e ^ 2 - 1) * cosh u ^ 2 := by
      linear_combination cosh u ^ 2 * hb2 + sinh u ^ 2 * h.sigma_sq
    have h5 : sinh u ^ 2 + (e ^ 2 - 1) * cosh u ^ 2 = e ^ 2 * cosh u ^ 2 - 1 := by
      linear_combination -hs
    have h6 : (e * cosh u + σ) ^ 2 * (e ^ 2 * cosh u ^ 2 - 1)
        - sinh u ^ 2 * ((e * cosh u + σ) * e) ^ 2
        = (e ^ 2 - 1) * (e * cosh u + σ) ^ 2 := by
      linear_combination (e * cosh u + σ) ^ 2 * e ^ 2 * hs
    have h7 : (a * ω / (e * cosh u + σ)
          * (a * (e + σ * cosh u) * (σ * sinh u) + a * b * sinh u * (b * cosh u))) ^ 2
        = (a * ω / (e * cosh u + σ)) ^ 2
          * (a ^ 2 * sinh u ^ 2 * ((e * cosh u + σ) * e) ^ 2) := by
      rw [mul_pow, h1]
    have h8 : a * ω / (e * cosh u + σ) * (a * ω / (e * cosh u + σ)
        * ((σ * sinh u) * (σ * sinh u) + b * cosh u * (b * cosh u)))
        = (a * ω / (e * cosh u + σ)) ^ 2 * (e ^ 2 * cosh u ^ 2 - 1) := by
      rw [h4, h5]
      ring
    rw [h3, h7, h8]
    calc _ = (a ^ 2 * ω / (e * cosh u + σ)) ^ 2
          * ((e * cosh u + σ) ^ 2 * (e ^ 2 * cosh u ^ 2 - 1)
            - sinh u ^ 2 * ((e * cosh u + σ) * e) ^ 2) := by ring
      _ = (a ^ 2 * ω) ^ 2 * (e ^ 2 - 1) := by
          rw [h6]
          field_simp
      _ = (a * ω * (a * b)) ^ 2 := by
          rw [← hb2]
          ring
  rw [angularMomentumNorm, key, sqrt_sq (by positivity)]

end PhysicsMath.ClassicalMechanics.Scattering
