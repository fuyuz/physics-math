module

public import PhysicsMath.QuantumMechanics.PotentialScattering.BoundStates

/-!
# Bargmann's condition for bound states

If `∫₀^a r U₋(r) dr ≤ 1`, where `U₋` is the attracting part of the reduced potential, there is no
bound s-state: by the Cauchy–Schwarz inequality `u(r)² ≤ r ∫₀^r u'²`, so that the attraction
cannot outweigh the kinetic energy.

## Physical assumptions
Those of `RegularSolution.lean`.

## Main results
- `not_isBoundState_of_bargmann`

## Not covered
Bargmann's condition in higher angular momenta, and the number of bound states.

## References
- V. Bargmann, *On the Number of Bound States in a Central Field of Force*, Proc. Natl. Acad.
  Sci. USA **38**, 961 (1952)
-/

@[expose] public section

open Set Real MeasureTheory Filter

namespace PhysicsMath.QuantumMechanics.PotentialScattering

open Mathematics

namespace ShortRangePotential

variable {P : ShortRangePotential}

/-! ### Bargmann's condition -/

/-- **Bargmann's condition**: if `∫₀^a r U₋(r) dr ≤ 1`, there is no bound s-state. -/
theorem not_isBoundState_of_bargmann
    (h : ∫ r in (0 : ℝ)..P.range, r * max (-P.U r) 0 ≤ 1) (κ : ℝ) : ¬P.IsBoundState κ := by
  intro hb
  have hκ := hb.1
  have ha := P.range_pos
  have hmem : P.range ∈ Icc 0 P.range := ⟨ha.le, le_rfl⟩
  obtain ⟨hs, h0, h1⟩ := P.inside_spec (-κ ^ 2)
  set v := P.inside (-κ ^ 2)
  set w := P.dinside (-κ ^ 2)
  have hW := P.continuous_extension
  have hv := hs.continuous
  have hw := hs.continuous_deriv
  have hbd : w P.range = -κ * v P.range := by
    have := hb.2
    rwa [(P.u_eq_inside _ hmem).1, (P.u_eq_inside _ hmem).2] at this
  set D := ∫ r in (0 : ℝ)..P.range, w r ^ 2 with hD
  have hD0 : 0 ≤ D := intervalIntegral.integral_nonneg ha.le fun r _ => sq_nonneg _
  -- the energy identity
  have energy : v P.range * w P.range
      = D + (∫ r in (0 : ℝ)..P.range, P.extension r * v r ^ 2)
        + κ ^ 2 * ∫ r in (0 : ℝ)..P.range, v r ^ 2 := by
    have c1 : Continuous fun r => w r ^ 2 + P.extension r * v r ^ 2 + κ ^ 2 * v r ^ 2 := by
      fun_prop
    have d : ∀ r, HasDerivAt (fun r => v r * w r)
        (w r ^ 2 + P.extension r * v r ^ 2 + κ ^ 2 * v r ^ 2) r := fun r => by
      have h2 := hs.hasDerivAt_deriv (hW.sub continuous_const) r
      rw [smul_eq_mul] at h2
      exact ((hs.hasDerivAt r).mul h2).congr_deriv (by ring)
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := P.range)
      (fun r _ => d r) (c1.intervalIntegrable _ _)
    have c2 : Continuous fun r => w r ^ 2 := by fun_prop
    have c3 : Continuous fun r => P.extension r * v r ^ 2 := by fun_prop
    have c4 : Continuous fun r => κ ^ 2 * v r ^ 2 := by fun_prop
    rw [h0, zero_mul, sub_zero,
      intervalIntegral.integral_add (f := fun r => w r ^ 2 + P.extension r * v r ^ 2)
        ((c2.add c3).intervalIntegrable _ _) (c4.intervalIntegrable _ _),
      intervalIntegral.integral_add (c2.intervalIntegrable _ _) (c3.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul] at hi
    exact hi.symm
  -- the Cauchy–Schwarz inequality
  have cs : ∀ r ∈ Icc 0 P.range, v r ^ 2 ≤ r * D := by
    intro r hr
    rcases hr.1.eq_or_lt with hr0 | hr0
    · rw [← hr0, h0, zero_pow two_ne_zero, zero_mul]
    have c2 : Continuous fun t => w t ^ 2 := by fun_prop
    have hle : ∫ t in (0 : ℝ)..r, w t ^ 2 ≤ D :=
      intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
        (Eventually.of_forall fun _ => sq_nonneg _) (c2.intervalIntegrable _ _)
    have hsq : 0 ≤ ∫ t in (0 : ℝ)..r, (w t - v r / r) ^ 2 :=
      intervalIntegral.integral_nonneg hr.1 fun _ _ => sq_nonneg _
    have e : ∫ t in (0 : ℝ)..r, (w t - v r / r) ^ 2
        = (∫ t in (0 : ℝ)..r, w t ^ 2) - v r ^ 2 / r := by
      have c3 : Continuous fun t => 2 * (v r / r) * w t := by fun_prop
      have hw1 : ∫ t in (0 : ℝ)..r, w t = v r := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hs.hasDerivAt t)
          (hw.intervalIntegrable _ _), h0, sub_zero]
      have : ∀ t, (w t - v r / r) ^ 2 = w t ^ 2 - 2 * (v r / r) * w t + (v r / r) ^ 2 :=
        fun t => by ring
      simp only [this]
      rw [intervalIntegral.integral_add (f := fun t => w t ^ 2 - 2 * (v r / r) * w t)
          (g := fun _ => (v r / r) ^ 2) ((c2.sub c3).intervalIntegrable _ _)
          intervalIntegrable_const,
        intervalIntegral.integral_sub (c2.intervalIntegrable _ _) (c3.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, hw1, intervalIntegral.integral_const, smul_eq_mul]
      field_simp
      ring
    rw [e, sub_nonneg, div_le_iff₀ hr0] at hsq
    exact hsq.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hle hr.1)
  -- the negative part of the potential
  have neg : -D ≤ ∫ r in (0 : ℝ)..P.range, P.extension r * v r ^ 2 := by
    have c3 : Continuous fun r => P.extension r * v r ^ 2 := by fun_prop
    have c4 : Continuous fun r => r * max (-P.extension r) 0 := by fun_prop
    have hmono : ∫ r in (0 : ℝ)..P.range, -(D * (r * max (-P.extension r) 0))
        ≤ ∫ r in (0 : ℝ)..P.range, P.extension r * v r ^ 2 := by
      refine intervalIntegral.integral_mono_on ha.le
        ((continuous_const.mul c4).neg.intervalIntegrable _ _) (c3.intervalIntegrable _ _)
        fun r hr => ?_
      have h2 : -max (-P.extension r) 0 ≤ P.extension r := by
        have := le_max_left (-P.extension r) 0
        linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (v r))
      have h4 := mul_le_mul_of_nonneg_left (cs r hr) (le_max_right (-P.extension r) 0)
      have e : D * (r * max (-P.extension r) 0) = max (-P.extension r) 0 * (r * D) := by ring
      linarith
    have eI : ∫ r in (0 : ℝ)..P.range, r * max (-P.extension r) 0
        = ∫ r in (0 : ℝ)..P.range, r * max (-P.U r) 0 := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le ha.le] at hr
      simp only [P.extension_of_le hr.2]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, eI] at hmono
    exact le_trans (neg_le_neg (mul_le_of_le_one_right hD0 h)) hmono
  -- the solution is not zero
  have pos : 0 < ∫ r in (0 : ℝ)..P.range, v r ^ 2 := by
    have c5 : Continuous fun r => v r ^ 2 := by fun_prop
    obtain ⟨t, ht, hvt⟩ : ∃ t ∈ Icc 0 P.range, v t ≠ 0 := by
      by_contra hz
      push Not at hz
      have h2 : HasDerivWithinAt v 0 (Icc 0 P.range) 0 :=
        (hasDerivWithinAt_const (0 : ℝ) (Icc 0 P.range) (0 : ℝ)).congr (fun t ht => hz t ht)
          h0
      have := (uniqueDiffOn_Icc ha 0 ⟨le_rfl, ha.le⟩).eq_deriv _
        (hs.hasDerivAt 0).hasDerivWithinAt h2
      rw [h1] at this
      exact one_ne_zero this
    exact intervalIntegral.integral_pos ha c5.continuousOn (fun _ _ => sq_nonneg _)
      ⟨t, ht, pow_two_pos_of_ne_zero hvt⟩
  rw [hbd] at energy
  have h2 : 0 < κ ^ 2 * ∫ r in (0 : ℝ)..P.range, v r ^ 2 := mul_pos (pow_pos hκ 2) pos
  have h3 : v P.range * (-κ * v P.range) = -(κ * v P.range ^ 2) := by ring
  have h4 : 0 ≤ κ * v P.range ^ 2 := mul_nonneg hκ.le (sq_nonneg _)
  linarith

end ShortRangePotential

end PhysicsMath.QuantumMechanics.PotentialScattering
