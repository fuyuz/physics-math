module

public import PhysicsMath.StatisticalMechanics.SelfOrganization.Synchronization.Noise

/-!
# Alignment against noise: the mean-field version of Vicsek's model

Swimmers or birds move with the fixed speed `v` in the plane; each turns its direction `θ` towards
the mean direction of all the others, with the strength `K r`, where `r` is the length of the mean
of the unit vectors, and is disturbed by noise of the strength `D`. The equation for `θ` is that of
noisy identical oscillators, so the stationary states of
`SelfOrganization/Synchronization/Noise.lean` apply: the flock moves with the velocity `(v r, 0)`
in the frame of its mean direction, and a moving flock exists exactly for noise below `D = K/2`.

## Physical assumptions
As in `Noise.lean`: the Fokker–Planck equation with a mean field, with everybody seeing everybody.
In Vicsek's model each sees only its neighbours and the time is discrete; neither is treated here.
Only stationary states are treated, not their stability.

## Main definitions
- `flockVelocity v p`: the mean velocity for the density `p` of the directions

## Main results
- `flockVelocity_of_isNoisyStationaryState`
- `exists_moving_flock_iff`: **the critical noise is `K/2`**

## References
- T. Vicsek, A. Czirók, E. Ben-Jacob, I. Cohen, O. Shochet, *Novel type of phase transition in a
  system of self-driven particles*, Phys. Rev. Lett. **75**, 1226 (1995)
-/

@[expose] public section

open Real MeasureTheory
open PhysicsMath.StatisticalMechanics.SelfOrganization

namespace PhysicsMath.StatisticalMechanics.Flocking

variable {K D r v : ℝ} {p : ℝ → ℝ}

/-- The mean velocity of movers with the speed `v` whose directions have the density `p`. -/
noncomputable def flockVelocity (v : ℝ) (p : ℝ → ℝ) : ℝ × ℝ :=
  (v * ∫ θ in -π..π, cos θ * p θ, v * ∫ θ in -π..π, sin θ * p θ)

/-- **The velocity of the flock** in a stationary state is `v r` along the mean direction. -/
theorem flockVelocity_of_isNoisyStationaryState
    (h : IsNoisyStationaryState K D r p) (hD : D ≠ 0) : flockVelocity v p = (v * r, 0) := by
  have hp := ((isNoisyStationaryState_iff hD).1 h).1
  have hsin : ∫ θ in -π..π, sin θ * p θ = 0 := by
    -- the integrand is odd
    have hodd : ∀ θ, sin (-θ) * p (-θ) = -(sin θ * p θ) := fun θ => by
      rw [hp]
      simp only [vonMisesDensity, sin_neg, cos_neg, neg_mul]
    have hflip := intervalIntegral.integral_comp_neg (a := -π) (b := π) fun θ => sin θ * p θ
    simp only [hodd, neg_neg, intervalIntegral.integral_neg] at hflip
    linarith
  rw [flockVelocity, h.selfConsistent, hsin, mul_zero]

/-- **The critical noise**: a stationary state in which the flock moves exists exactly if
`D < K/2`. -/
theorem exists_moving_flock_iff (hD : 0 < D) (hv : v ≠ 0) :
    (∃ r p, IsNoisyStationaryState K D r p ∧ flockVelocity v p ≠ 0) ↔ D < K / 2 := by
  constructor
  · rintro ⟨r, p, h, hne⟩
    have hr : r ≠ 0 := fun h0 => hne (by
      rw [flockVelocity_of_isNoisyStationaryState h hD.ne', h0, mul_zero, Prod.mk_zero_zero])
    have h1 := ((isNoisyStationaryState_iff hD.ne').1 h).2
    set κ := K * r / D with hκ
    have hκ0 : κ ≠ 0 := fun h0 => hr (by rw [h1, h0, zero_mul])
    have hlt := sineSquareMean_lt_half hκ0
    have hq : 0 ≤ sineSquareMean κ := div_nonneg (intervalIntegral.integral_nonneg
      (by linarith [pi_pos]) fun θ _ => mul_nonneg (sq_nonneg _) (exp_pos _).le)
      (vonMisesNorm_pos κ).le
    have h2 : D = K * sineSquareMean κ := by
      refine mul_left_cancel₀ hr ?_
      conv_lhs => rw [h1, hκ]
      rw [← hκ, div_mul_eq_mul_div, div_mul_cancel₀ _ hD.ne']
      ring
    have hK : 0 < K := pos_of_mul_pos_left (h2 ▸ hD) hq
    rw [h2, div_eq_mul_one_div]
    exact mul_lt_mul_of_pos_left hlt hK
  · intro h
    obtain ⟨r, p, hr, hs⟩ := (exists_ordered_iff hD).2 (show 2 * D < K by linarith)
    refine ⟨r, p, hs, fun h0 => ?_⟩
    rw [flockVelocity_of_isNoisyStationaryState hs hD.ne', Prod.mk_eq_zero] at h0
    exact mul_ne_zero hv hr.ne' h0.1

end PhysicsMath.StatisticalMechanics.Flocking
