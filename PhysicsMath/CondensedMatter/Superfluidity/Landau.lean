module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import PhysicsMath.CondensedMatter.Superfluidity.Spectrum

/-!
# Landau's criterion for superfluidity

A body of mass `M` moves with velocity `V` through a fluid at rest. It can be slowed down by
creating an excitation of the fluid with momentum `p` and energy `E(|p|)`. Conservation of energy
and momentum requires `E(|p|) + |p|²/(2M) = p·V`, which is impossible if `|V|` is below the
*critical velocity* `inf E(p)/p`: then the body moves without friction. For Bogoliubov's spectrum
the critical velocity is the speed of sound, and a body creates excitations exactly if it is faster
than sound. For free particles the critical velocity is zero: an ideal Bose gas is not superfluid
in this sense.

Momenta and velocities are vectors of a real inner product space.

## Physical assumptions
- Conservation of energy and momentum, with Newtonian energy and momentum of the body.
- The fluid can take up energy and momentum only by creating excitations with a given spectrum, an
  input. The processes are those with one excitation.

## Not covered
Rates of the processes; excitations already present at positive temperature; vortices, which lower
the critical velocity in experiments; several excitations at once.

## Main results
- `createsExcitation_iff`
- `CreatesExcitation.energy_div_le`: Landau's criterion, `E(|p|)/|p| ≤ |V|`
- `not_createsExcitation_of_lt_criticalVelocity`
- `exists_createsExcitation_bogoliubov_iff`: excitations exist exactly if `|V| > c`
- `exists_createsExcitation_free_iff`: for free particles exactly if `V ≠ 0`

## References
- L. Landau, *Theory of the superfluidity of helium II*, Phys. Rev. **60**, 356 (1941)
-/

@[expose] public section

open Real Set
open scoped RealInnerProductSpace

namespace PhysicsMath.CondensedMatter.Superfluidity

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {M m G : ℝ} {E : ℝ → ℝ}
  {V p : F}

/-- The body of mass `M` and velocity `V` can create an excitation of momentum `p ≠ 0` in a fluid
with the spectrum `E`: with the velocity `V - p/M` afterwards, energy is conserved. -/
def CreatesExcitation (E : ℝ → ℝ) (M : ℝ) (V p : F) : Prop :=
  p ≠ 0 ∧ M * ‖V‖ ^ 2 / 2 = M * ‖V - M⁻¹ • p‖ ^ 2 / 2 + E ‖p‖

/-- The **critical velocity** `inf E(p)/p` of a spectrum. -/
noncomputable def criticalVelocity (E : ℝ → ℝ) : ℝ := sInf ((fun p => E p / p) '' Ioi 0)

/-- Conservation of energy and momentum: `E(|p|) + |p|²/(2M) = p·V`. -/
theorem createsExcitation_iff (hM : M ≠ 0) :
    CreatesExcitation E M V p ↔ p ≠ 0 ∧ E ‖p‖ + ‖p‖ ^ 2 / (2 * M) = ⟪p, V⟫ := by
  have h : M * ‖V - M⁻¹ • p‖ ^ 2 / 2 = M * ‖V‖ ^ 2 / 2 - ⟪p, V⟫ + ‖p‖ ^ 2 / (2 * M) := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, norm_eq_abs, sq_abs,
      real_inner_comm]
    field_simp
  rw [CreatesExcitation, h]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩ <;> linarith

/-- **Landau's criterion**: a body that can create an excitation of momentum `p` is at least as fast
as `E(|p|)/|p|`. -/
theorem CreatesExcitation.energy_div_le (h : CreatesExcitation E M V p) (hM : 0 < M) :
    E ‖p‖ / ‖p‖ ≤ ‖V‖ := by
  obtain ⟨hp, he⟩ := (createsExcitation_iff hM.ne').mp h
  rw [div_le_iff₀ (norm_pos_iff.mpr hp), mul_comm]
  have h1 : 0 ≤ ‖p‖ ^ 2 / (2 * M) := by positivity
  linarith [real_inner_le_norm p V]

/-- **Below the critical velocity there is no friction**: no excitation can be created. -/
theorem not_createsExcitation_of_lt_criticalVelocity (hM : 0 < M) (hE : ∀ q, 0 < q → 0 ≤ E q)
    (hV : ‖V‖ < criticalVelocity E) (p : F) : ¬CreatesExcitation E M V p := by
  intro h
  have hbdd : BddBelow ((fun q => E q / q) '' Ioi 0) :=
    ⟨0, by
      rintro _ ⟨q, hq, rfl⟩
      exact div_nonneg (hE q hq) (le_of_lt hq)⟩
  have h1 : criticalVelocity E ≤ E ‖p‖ / ‖p‖ :=
    csInf_le hbdd (mem_image_of_mem _ (norm_pos_iff.mpr h.1))
  exact (hV.trans_le (h1.trans (h.energy_div_le hM))).false

/-- The critical velocity of Bogoliubov's spectrum is the speed of sound. -/
theorem criticalVelocity_bogoliubov (hm : 0 < m) :
    criticalVelocity (bogoliubovEnergy m G) = soundSpeed m G :=
  (isGLB_bogoliubovEnergy_div hm).sInf_eq

/-- The critical velocity of free particles vanishes. -/
theorem criticalVelocity_free (hm : 0 < m) : criticalVelocity (freeParticleEnergy m) = 0 := by
  have h : freeParticleEnergy m = bogoliubovEnergy m 0 := by
    funext q
    have h0 : 0 ≤ freeParticleEnergy m q := div_nonneg (sq_nonneg _) (mul_pos two_pos hm).le
    rw [bogoliubovEnergy, excitationEnergy, mul_zero, add_zero, sqrt_mul_self h0]
  rw [h, criticalVelocity_bogoliubov hm, soundSpeed, zero_div, sqrt_zero]

/-- **A body faster than sound creates excitations**, and only such a body does. -/
theorem exists_createsExcitation_bogoliubov_iff (hM : 0 < M) (hm : 0 < m) (hG : 0 ≤ G)
    (V : F) :
    (∃ p, CreatesExcitation (bogoliubovEnergy m G) M V p) ↔ soundSpeed m G < ‖V‖ := by
  constructor
  · rintro ⟨p, h⟩
    obtain ⟨hp, he⟩ := (createsExcitation_iff hM.ne').mp h
    have hp0 : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have h1 : 0 < ‖p‖ ^ 2 / (2 * M) := by positivity
    refine lt_of_mul_lt_mul_right ?_ hp0.le
    rw [mul_comm ‖V‖]
    linarith [real_inner_le_norm p V,
      soundSpeed_mul_le_bogoliubovEnergy (G := G) hm hp0]
  · intro hV
    have hV0 : 0 < ‖V‖ := (sqrt_nonneg _).trans_lt hV
    -- the momentum `t V/|V|`, with `t` a zero of `f`
    set f : ℝ → ℝ := fun t => √((t / (2 * m)) ^ 2 + G / m) + t / (2 * M) - ‖V‖ with hf
    have hT : 0 ≤ 2 * m * ‖V‖ := by positivity
    have h0 : f 0 < 0 := by
      have : f 0 = soundSpeed m G - ‖V‖ := by
        simp [hf, soundSpeed]
      rw [this]
      exact sub_neg.mpr hV
    have h1 : 0 ≤ f (2 * m * ‖V‖) := by
      have e : 2 * m * ‖V‖ / (2 * m) = ‖V‖ := mul_div_cancel_left₀ _ (mul_pos two_pos hm).ne'
      have h2 : ‖V‖ ≤ √(‖V‖ ^ 2 + G / m) :=
        (le_sqrt hV0.le (by positivity)).mpr (le_add_of_nonneg_right (div_nonneg hG hm.le))
      have h3 : 0 ≤ 2 * m * ‖V‖ / (2 * M) := by positivity
      simp only [hf, e]
      linarith
    have hc : Continuous f := by
      rw [hf]
      fun_prop
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hT hc.continuousOn ⟨h0.le, h1⟩
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h => by
      rw [← h] at hft
      exact h0.ne hft
    have hnorm : ‖(t / ‖V‖) • V‖ = t := by
      rw [norm_smul, norm_of_nonneg (div_nonneg ht0.le hV0.le), div_mul_cancel₀ _ hV0.ne']
    refine ⟨(t / ‖V‖) • V, (createsExcitation_iff hM.ne').mpr ⟨?_, ?_⟩⟩
    · rw [← norm_pos_iff, hnorm]
      exact ht0
    have hE : bogoliubovEnergy m G t = t * √((t / (2 * m)) ^ 2 + G / m) := by
      rw [← bogoliubovEnergy_div hm ht0, mul_div_cancel₀ _ ht0.ne']
    have hft' : √((t / (2 * m)) ^ 2 + G / m) = ‖V‖ - t / (2 * M) := by
      simp only [hf] at hft
      linarith
    rw [hnorm, hE, hft', real_inner_smul_left, real_inner_self_eq_norm_sq]
    have := hV0.ne'
    field_simp
    ring

/-- **Free particles**: a body with any velocity `V ≠ 0` can lose energy to them. -/
theorem exists_createsExcitation_free_iff (hM : 0 < M) (hm : 0 < m) (V : F) :
    (∃ p, CreatesExcitation (freeParticleEnergy m) M V p) ↔ V ≠ 0 := by
  have h : freeParticleEnergy m = bogoliubovEnergy m 0 := by
    funext q
    have h0 : 0 ≤ freeParticleEnergy m q := div_nonneg (sq_nonneg _) (mul_pos two_pos hm).le
    rw [bogoliubovEnergy, excitationEnergy, mul_zero, add_zero, sqrt_mul_self h0]
  rw [h, exists_createsExcitation_bogoliubov_iff hM hm le_rfl, soundSpeed, zero_div, sqrt_zero,
    norm_pos_iff]

end PhysicsMath.CondensedMatter.Superfluidity
