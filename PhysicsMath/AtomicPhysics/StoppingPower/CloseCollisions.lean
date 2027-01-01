module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhysicsMath.ClassicalMechanics.Scattering.Asymptotics

/-!
# Close collisions with free electrons

A heavy particle of speed `v` passes a free electron at rest, with impact parameter `b`, and the
Coulomb force `κ/r²` between them is taken into account exactly. The electron is much lighter, so
in the rest frame of the heavy particle it is scattered by a fixed centre (Rutherford); its
velocity changes from `w` to `w₊` with `‖w₊‖ = ‖w‖ = v`, and in the laboratory, where it was at
rest, it ends with the velocity `w₊ - w`. The energy transferred is

`E(b) = 2 m v²/(1 + (m v² b/κ)²)`.

So no lower cut-off is needed: at most `2mv²` is transferred,
`∫₀^B 2πb E(b) db = (2πκ²/(mv²)) log(1 + (mv²B/κ)²)`, and `∫₀^∞ 2πb E(b)² db = 4πκ²`. With `N`
electrons per unit volume the latter gives **Bohr's energy straggling**: the mean square
fluctuation of the energy loss per unit length is `4πNκ²`, independent of the speed.

## Physical input
Newtonian mechanics with the principle of stationary action (through
`Scattering/Asymptotics.lean`); the heavy particle is infinitely heavy, the electron is free and
initially at rest. The Poisson statistics of independent collisions, which turns the integral of
`E²` into the variance of the loss, is an input of the interpretation. No postulate is added.

## Main definitions
- `closeEnergy m κ v b`

## Main results
- `tendsto_kineticEnergy_closeEnergy`, `exists_motion_closeEnergy`
- `closeEnergy_le`, `integral_closeEnergy`, `integral_Ioi_sq_closeEnergy`

## Not covered
The binding of the electron (see `Bohr.lean` for distant collisions), the recoil of the heavy
particle, relativity, quantum mechanics.

## References
- N. Bohr, *On the decrease of velocity of swiftly moving electrified particles in passing through
  matter*, Philos. Mag. **30**, 581 (1915)
-/

@[expose] public section

open MeasureTheory Filter Real Set
open scoped Topology InnerProductSpace

namespace PhysicsMath.AtomicPhysics.StoppingPower

open ClassicalMechanics.Scattering ClassicalMechanics.Lagrangian ClassicalMechanics.Kepler

/-- The energy `2mv²/(1 + (mv²b/κ)²)` received by a free electron of mass `m` from a heavy
particle of speed `v` that passes with impact parameter `b`, for the Coulomb force `κ/r²`. -/
noncomputable def closeEnergy (m κ v b : ℝ) : ℝ := 2 * m * v ^ 2 / (1 + (m * v ^ 2 * b / κ) ^ 2)

variable {m κ v : ℝ}

section Motion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {k : ℝ} {w b : E} {x : ℝ → E}

/-- **The energy transferred in a Coulomb collision**: for every motion of the electron relative
to the heavy particle with incoming velocity `w` and impact vector `b`, the kinetic energy in the
laboratory, `m‖x' - w‖²/2`, tends to `closeEnergy`. The potential is `-k/‖x‖`, of either sign. -/
theorem tendsto_kineticEnergy_closeEnergy (hm : 0 < m) (hk : k ≠ 0) (hw : w ≠ 0) (hb : b ≠ 0)
    (hwb : ⟪w, b⟫_ℝ = 0) (hx : IsStationary (keplerLagrangian E m k hm) x)
    (h : HasIncomingData x w b) :
    Tendsto (fun t => m / 2 * ‖deriv x t - w‖ ^ 2) atTop
      (𝓝 (closeEnergy m |k| ‖w‖ ‖b‖)) := by
  have hv : 0 < ‖w‖ := norm_pos_iff.2 hw
  set n := ‖w‖⁻¹ • w with hn
  set c := halfAxis m k w with hc
  have hc0 : 0 < c := div_pos (abs_pos.2 hk) (mul_pos hm (pow_pos hv 2))
  have hn1 : ‖n‖ = 1 := by
    rw [hn, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv.ne']
  have hnb : ⟪n, b⟫_ℝ = 0 := by rw [hn, real_inner_smul_left, hwb, mul_zero]
  have hwn : w = ‖w‖ • n := by rw [hn, smul_smul, mul_inv_cancel₀ hv.ne', one_smul]
  have hσ : potentialSign k ^ 2 = 1 := by
    rcases lt_or_ge k 0 with h | h
    · rw [potentialSign, ite_eq_left h, one_pow]
    · rw [potentialSign, ite_eq_right (not_lt.2 h), neg_one_sq]
  have hlim := (((tendsto_deriv_atTop_of_incoming hk hw hb hwb hx h).sub_const w).norm.pow
    2).const_mul (m / 2)
  have e : m / 2 * ‖‖w‖ • outDirection n c (potentialSign k) b - w‖ ^ 2
      = closeEnergy m |k| ‖w‖ ‖b‖ := by
    have e1 : ‖‖w‖ • outDirection n c (potentialSign k) b - w‖
        = ‖w‖ * ‖outDirection n c (potentialSign k) b - n‖ := by
      conv_lhs => arg 1; arg 2; rw [hwn]
      rw [← smul_sub, norm_smul, norm_norm]
    have e2 : ‖outDirection n c (potentialSign k) b - n‖ ^ 2
        = 2 - 2 * ((‖b‖ ^ 2 - c ^ 2) / (‖b‖ ^ 2 + c ^ 2)) := by
      rw [norm_sub_sq_real, norm_outDirection hn1 hnb hc0.ne' hσ, hn1, real_inner_comm,
        inner_outDirection hn1 hnb]
      ring
    rw [e1, mul_pow, e2, closeEnergy, hc, halfAxis]
    have hk0 : |k| ≠ 0 := (abs_pos.2 hk).ne'
    have hd : ‖b‖ ^ 2 + (|k| / (m * ‖w‖ ^ 2)) ^ 2 ≠ 0 := by
      have := pow_pos (norm_pos_iff.2 hb) 2
      positivity
    have hd2 : 1 + (m * ‖w‖ ^ 2 * ‖b‖ / |k|) ^ 2 ≠ 0 := by positivity
    have := hm.ne'
    have := hv.ne'
    field_simp
    ring
  rwa [← hn, ← hc, e] at hlim

/-- Such motions exist, for every incoming velocity `w ≠ 0` and impact vector `b ≠ 0`
perpendicular to it. -/
theorem exists_motion_closeEnergy (hm : 0 < m) (hk : k ≠ 0) (hw : w ≠ 0) (hb : b ≠ 0)
    (hwb : ⟪w, b⟫_ℝ = 0) :
    ∃ x : ℝ → E, IsStationary (keplerLagrangian E m k hm) x ∧ HasIncomingData x w b ∧
      Tendsto (fun t => m / 2 * ‖deriv x t - w‖ ^ 2) atTop
        (𝓝 (closeEnergy m |k| ‖w‖ ‖b‖)) := by
  obtain ⟨hx, h⟩ := exists_isStationary_incoming (hm := hm) hk hw hb hwb
  exact ⟨_, hx, h, tendsto_kineticEnergy_closeEnergy hm hk hw hb hwb hx h⟩

end Motion

/-- At most `2mv²` is transferred (a head-on collision). -/
theorem closeEnergy_le (hm : 0 ≤ m) (κ v b : ℝ) : closeEnergy m κ v b ≤ 2 * m * v ^ 2 :=
  div_le_self (mul_nonneg (mul_nonneg zero_le_two hm) (sq_nonneg v))
    (le_add_of_nonneg_right (sq_nonneg _))

/-- **The loss to close collisions** needs no lower cut-off:
`∫₀^B 2πb E(b) db = (2πκ²/(mv²)) log(1 + (mv²B/κ)²)`. -/
theorem integral_closeEnergy (hm : m ≠ 0) (hκ : κ ≠ 0) (hv : v ≠ 0) (B : ℝ) :
    ∫ b in (0 : ℝ)..B, 2 * π * b * closeEnergy m κ v b
      = 2 * π * κ ^ 2 / (m * v ^ 2) * log (1 + (m * v ^ 2 * B / κ) ^ 2) := by
  have hpos : ∀ b : ℝ, 0 < 1 + (m * v ^ 2 * b / κ) ^ 2 := fun b => by positivity
  have hd : ∀ b : ℝ, HasDerivAt
      (fun b => 2 * π * κ ^ 2 / (m * v ^ 2) * log (1 + (m * v ^ 2 * b / κ) ^ 2))
      (2 * π * b * closeEnergy m κ v b) b := by
    intro b
    have h := ((((hasDerivAt_id' b).const_mul (m * v ^ 2)).div_const κ).pow 2).const_add 1
    refine ((h.log (hpos b).ne').const_mul _).congr_deriv ?_
    have := (hpos b).ne'
    simp only [Pi.pow_apply, closeEnergy, Nat.cast_ofNat]
    field_simp
    rw [pow_one]
    field_simp
  have hc : Continuous fun b => 2 * π * b * closeEnergy m κ v b := by
    unfold closeEnergy
    exact (continuous_const.mul continuous_id).mul
      (continuous_const.div (by fun_prop) fun b => (hpos b).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun b _ => hd b) (hc.intervalIntegrable _ _),
    mul_zero, zero_div, zero_pow two_ne_zero, add_zero, log_one, mul_zero, sub_zero]

/-- **Bohr's straggling**: `∫₀^∞ 2πb E(b)² db = 4πκ²`, independent of the speed and of the mass
of the electron. -/
theorem integral_Ioi_sq_closeEnergy (hm : m ≠ 0) (hκ : κ ≠ 0) (hv : v ≠ 0) :
    IntegrableOn (fun b => 2 * π * b * closeEnergy m κ v b ^ 2) (Ioi 0) ∧
      ∫ b in Ioi (0 : ℝ), 2 * π * b * closeEnergy m κ v b ^ 2 = 4 * π * κ ^ 2 := by
  have hpos : ∀ b : ℝ, 0 < 1 + (m * v ^ 2 * b / κ) ^ 2 := fun b => by positivity
  set F : ℝ → ℝ := fun b => -(4 * π * κ ^ 2) * (1 + (m * v ^ 2 * b / κ) ^ 2)⁻¹ with hF
  have hd : ∀ b : ℝ, HasDerivAt F (2 * π * b * closeEnergy m κ v b ^ 2) b := by
    intro b
    have h := ((((hasDerivAt_id' b).const_mul (m * v ^ 2)).div_const κ).pow 2).const_add 1
    refine ((h.inv (hpos b).ne').const_mul _).congr_deriv ?_
    have := (hpos b).ne'
    simp only [Pi.pow_apply, closeEnergy, Nat.cast_ofNat]
    field_simp
    rw [pow_one]
    field_simp
    ring
  have hnn : ∀ b ∈ Ioi (0 : ℝ), 0 ≤ 2 * π * b * closeEnergy m κ v b ^ 2 := fun b (hb : 0 < b) =>
    mul_nonneg (mul_nonneg two_pi_pos.le hb.le) (sq_nonneg _)
  have hlim : Tendsto F atTop (𝓝 0) := by
    have ha : m * v ^ 2 / κ ≠ 0 := div_ne_zero (mul_ne_zero hm (pow_ne_zero 2 hv)) hκ
    have h1 : Tendsto (fun b : ℝ => (m * v ^ 2 / κ) ^ 2 * b ^ 2 + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 ((tendsto_pow_atTop two_ne_zero).const_mul_atTop
        (pow_two_pos_of_ne_zero ha))
    have h2 := h1.inv_tendsto_atTop.const_mul (-(4 * π * κ ^ 2))
    rw [mul_zero] at h2
    refine h2.congr fun b => ?_
    simp only [hF, Pi.inv_apply]
    rw [show (m * v ^ 2 / κ) ^ 2 * b ^ 2 + 1 = 1 + (m * v ^ 2 * b / κ) ^ 2 by ring]
  have hcont : ContinuousWithinAt F (Ici 0) 0 := (hd 0).continuousAt.continuousWithinAt
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont (fun b _ => hd b) hnn hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont (fun b _ => hd b) hnn hlim]
  simp [hF]

end PhysicsMath.AtomicPhysics.StoppingPower
