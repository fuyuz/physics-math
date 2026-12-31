module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import PhysicsMath.ClassicalMechanics.Pendulum.Motion
public import PhysicsMath.Mathematics.PotentialWell

/-!
# Phase stability: the bucket

If the changes per turn are small, the phase obeys `φ'' = -A (sin φ - sin φ_s)` with `A = -kκ`
in the notation of `PhaseStability.lean`, the time being the number of turns. The energy
`φ'²/2 - A (cos φ + φ sin φ_s)` is conserved. For `A > 0` and `|φ_s| < π/2` the synchronous phase
lies in a potential well: motions below the lower of its two barriers stay in it (the **bucket**).
For `sin φ_s = 0` this is the pendulum, and all motions above the separatrix run away.

The case `A < 0` is the same after the shift `φ → φ + π` (`IsPhaseMotion.add_pi`).

## Physical assumptions
- The continuous approximation of the map of one turn (an input).

## Main definitions
- `IsPhaseMotion A φs φ v`, `phasePotential`, `phaseEnergy`

## Main results
- `IsPhaseMotion.energy_eq`
- `IsPhaseMotion.mem_bucket`, `synchronous_lt_barrier`: the bucket and that it is not empty
- `IsPhaseMotion.tendsto_abs_of_rotation`: outside the separatrix for `φ_s = 0`

## Not covered
The exact boundary of the bucket for `sin φ_s ≠ 0`, motions above the barriers there.

## References
- E. M. McMillan, *The Synchrotron—A Proposed High Energy Particle Accelerator*, Phys. Rev.
  **68**, 143 (1945), doi 10.1103/PhysRev.68.143
-/

@[expose] public section

open Real Set Filter

namespace PhysicsMath.Electromagnetism.ParticleBeams

open PhysicsMath.Mathematics PhysicsMath.ClassicalMechanics.Pendulum

/-- A motion of the phase `φ` with `φ' = v` and `φ'' = -A (sin φ - sin φ_s)`. -/
structure IsPhaseMotion (A φs : ℝ) (φ v : ℝ → ℝ) : Prop where
  /-- `v` is the rate of the phase. -/
  hasDerivAt_phase : ∀ t, HasDerivAt φ (v t) t
  /-- The equation of phase oscillations. -/
  hasDerivAt_rate : ∀ t, HasDerivAt v (-(A * (sin (φ t) - sin φs))) t

/-- The potential `-A (cos φ + φ sin φ_s)`. -/
noncomputable def phasePotential (A φs φ : ℝ) : ℝ := -(A * (cos φ + φ * sin φs))

/-- The energy `φ'²/2` plus the potential. -/
noncomputable def phaseEnergy (A φs φ v : ℝ) : ℝ := v ^ 2 / 2 + phasePotential A φs φ

variable {A φs : ℝ} {φ v : ℝ → ℝ}

/-- The synchronous particle is a motion. -/
theorem isPhaseMotion_synchronous (A φs : ℝ) : IsPhaseMotion A φs (fun _ => φs) fun _ => 0 :=
  ⟨fun t => hasDerivAt_const t φs, fun t => (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp)⟩

namespace IsPhaseMotion

/-- The shift by `π` changes the sign of `A`. -/
theorem add_pi (h : IsPhaseMotion A φs φ v) :
    IsPhaseMotion (-A) (φs + π) (fun t => φ t + π) v := by
  refine ⟨fun t => (h.hasDerivAt_phase t).add_const π,
    fun t => (h.hasDerivAt_rate t).congr_deriv ?_⟩
  rw [sin_add_pi, sin_add_pi]
  ring

/-- **Conservation of energy.** -/
theorem energy_eq (h : IsPhaseMotion A φs φ v) (t s : ℝ) :
    phaseEnergy A φs (φ t) (v t) = phaseEnergy A φs (φ s) (v s) := by
  have hd : ∀ t, HasDerivAt (fun t => phaseEnergy A φs (φ t) (v t)) 0 t := fun t => by
    refine ((((h.hasDerivAt_rate t).pow 2).div_const 2).add
      ((((h.hasDerivAt_phase t).cos.add ((h.hasDerivAt_phase t).mul_const (sin φs))).const_mul
        A).neg)).congr_deriv ?_
    push_cast
    ring
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t s

/-- **The bucket**: a motion that starts between the two barriers at `π - φ_s` and `-π - φ_s`
with less energy than either stays there, with a bounded rate. -/
theorem mem_bucket (h : IsPhaseMotion A φs φ v) (h0 : φ 0 ∈ Ioo (-π - φs) (π - φs))
    (h1 : phaseEnergy A φs (φ 0) (v 0) < phasePotential A φs (π - φs))
    (h2 : phaseEnergy A φs (φ 0) (v 0) < phasePotential A φs (-π - φs)) (t : ℝ) :
    φ t ∈ Ioo (-π - φs) (π - φs) ∧ v t ^ 2 / 2
      ≤ phaseEnergy A φs (φ 0) (v 0) + |A| * (1 + (π + |φs|) * |sin φs|) := by
  have hc : Continuous φ :=
    continuous_iff_continuousAt.2 fun t => (h.hasDerivAt_phase t).continuousAt
  have hmem := mem_Ioo_of_potential_le (U := phasePotential A φs) hc h0 (fun t => by
    rw [← h.energy_eq t 0]
    exact le_add_of_nonneg_left (by positivity)) h2 h1
  refine ⟨hmem t, ?_⟩
  have e := h.energy_eq t 0
  have hφ : |φ t| ≤ π + |φs| := by
    obtain ⟨a, b⟩ := hmem t
    rw [abs_le]
    constructor <;> linarith [le_abs_self φs, neg_abs_le φs]
  have hpot : -phasePotential A φs (φ t) ≤ |A| * (1 + (π + |φs|) * |sin φs|) := by
    refine (neg_le_abs _).trans ?_
    rw [phasePotential, abs_neg, abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
    rw [abs_mul]
    exact add_le_add (abs_cos_le_one _) (mul_le_mul_of_nonneg_right hφ (abs_nonneg _))
  rw [← e, phaseEnergy]
  linarith

end IsPhaseMotion

private theorem sin_sub_mul_cos_pos {y : ℝ} (h0 : 0 < y) (h1 : y < π) : 0 < sin y - y * cos y := by
  rcases lt_or_ge y (π / 2) with h | h
  · have hc : 0 < cos y := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h⟩
    have := lt_tan h0 h
    rw [tan_eq_sin_div_cos, lt_div_iff₀ hc] at this
    linarith
  · have hc : cos y ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h (by linarith [pi_pos])
    have := mul_nonpos_of_nonneg_of_nonpos h0.le hc
    linarith [sin_pos_of_pos_of_lt_pi h0 h1]

/-- **The bucket is not empty**: for `A > 0` and `|φ_s| < π/2` the synchronous particle lies
strictly below both barriers. -/
theorem synchronous_lt_barrier (hA : 0 < A) (hφ : |φs| < π / 2) :
    phasePotential A φs φs < phasePotential A φs (π - φs) ∧
      phasePotential A φs φs < phasePotential A φs (-π - φs) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hφ
  have key : ∀ y x : ℝ, 0 < sin y - y * cos y →
      phasePotential A φs x - phasePotential A φs φs = 2 * A * (sin y - y * cos y) →
      phasePotential A φs φs < phasePotential A φs x := by
    intro y x hy e
    have := mul_pos (mul_pos two_pos hA) hy
    linarith
  constructor
  · refine key (π / 2 - φs) _ (sin_sub_mul_cos_pos (by linarith) (by linarith)) ?_
    rw [phasePotential, phasePotential, cos_pi_sub, sin_pi_div_two_sub, cos_pi_div_two_sub]
    ring
  · refine key (π / 2 + φs) _ (sin_sub_mul_cos_pos (by linarith) (by linarith)) ?_
    have e : cos (-π - φs) = -cos φs := by
      rw [show -π - φs = -(φs + π) by ring, cos_neg, cos_add_pi]
    rw [phasePotential, phasePotential, e, add_comm (π / 2), sin_add_pi_div_two,
      cos_add_pi_div_two]
    ring

/-- **Outside the separatrix** of the stationary bucket (`φ_s = 0`) the phase runs away. -/
theorem IsPhaseMotion.tendsto_abs_of_rotation (h : IsPhaseMotion A 0 φ v) (hA : 0 < A)
    (hE : phasePotential A 0 π < phaseEnergy A 0 (φ 0) (v 0)) :
    Tendsto (fun t => |φ t|) atTop atTop := by
  have hs : √A ^ 2 = A := sq_sqrt hA.le
  have hp : IsPendulumMotion (√A) φ v := by
    refine ⟨h.hasDerivAt_phase, fun t => (h.hasDerivAt_rate t).congr_deriv ?_⟩
    rw [sin_zero, sub_zero, hs]
  have hE' : 2 * √A ^ 2 < pendulumEnergy (√A) (φ 0) (v 0) := by
    simp only [phasePotential, phaseEnergy, cos_pi, sin_zero, mul_zero, add_zero] at hE
    rw [pendulumEnergy, hs]
    linarith
  have hv : v 0 ≠ 0 := fun h0 => by
    rw [pendulumEnergy, h0] at hE'
    have := mul_le_mul_of_nonneg_left (neg_one_le_cos (φ 0)) (sq_nonneg (√A))
    rw [zero_pow two_ne_zero, zero_div, zero_add] at hE'
    linarith
  rcases hv.lt_or_gt with h0 | h0
  · have hn : IsPendulumMotion (√A) (fun t => -φ t) (fun t => -v t) :=
      ⟨fun t => (hp.hasDerivAt_angle t).neg, fun t => (hp.hasDerivAt_velocity t).neg.congr_deriv
        (by rw [sin_neg]; ring)⟩
    have hEn : 2 * √A ^ 2 < pendulumEnergy (√A) (-φ 0) (-v 0) := by
      rwa [pendulumEnergy, cos_neg, neg_sq]
    exact tendsto_atTop_mono (fun t => neg_le_abs (φ t))
      (hn.tendsto_atTop_of_rotation hEn (neg_pos.2 h0)).2
  · exact tendsto_atTop_mono (fun t => le_abs_self (φ t)) (hp.tendsto_atTop_of_rotation hE' h0).2

end PhysicsMath.Electromagnetism.ParticleBeams
