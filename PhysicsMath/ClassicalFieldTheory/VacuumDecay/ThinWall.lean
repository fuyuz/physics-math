module

public import PhysicsMath.ClassicalFieldTheory.Solitons.Quartic
public import PhysicsMath.StatisticalMechanics.Nucleation.Avrami
public import PhysicsMath.StatisticalMechanics.Nucleation.Barrier

/-!
# Bubbles with a thin wall

If the two vacua differ little in energy, by `ε` per volume, the bounce is approximately a ball of
true vacuum of the radius `R` with a thin wall of the tension `σ`. Its action in `d` dimensions is
`ω_d (d σ R^(d-1) - ε R^d)`, where `ω_d` is the volume of the unit ball: for `d = 4`
`2π² R³ σ - π² R⁴ ε/2`. It has its maximum at `R₀ = (d - 1) σ/ε`, with the value
`ω_d σ^d (d - 1)^(d-1)/ε^(d-1)`, for `d = 4` `27 π² σ⁴/(2 ε³)`. In three dimensions this is the
barrier of the classical theory of nucleation, which describes the decay at high temperature.

The tension is `σ = ∫ √(2U) dφ` over the values between the two vacua: no wall has less energy.

## Physical assumptions
The action of the field is an input (see `Bounce.lean`). The **thin-wall approximation** is an
approximation and is not derived here: that the bounce is a ball with a wall whose tension is that
of a planar wall, and that its action is the function above.

## Main definitions
- `thinWallAction d σ ε R`, `thinWallRadius d σ ε`
- `wallTension U a b = ∫_a^b √(2U)`

## Main results
- `thinWallAction_lt_radius`: the maximum at `R₀`
- `thinWallAction_radius`, `thinWallAction_four`, `thinWallAction_radius_four`
- `thinWallAction_three`, `thinWallAction_radius_three`: the drop of nucleation theory
- `wallTension_le_fieldEnergy`: no wall has less energy than `σ`
- `wallTension_quartic`: `σ = (2√2/3) √λ v³`

## Not covered
That the thin wall is a limit of bounces.

## References
- S. Coleman, *Fate of the false vacuum: Semiclassical theory*, Phys. Rev. D **15**, 2929 (1977),
  doi 10.1103/PhysRevD.15.2929
- A. D. Linde, *Fate of the false vacuum at finite temperature: Theory and applications*,
  Phys. Lett. B **100**, 37 (1981), doi 10.1016/0370-2693(81)90281-1
- E. B. Bogomolny, *The stability of classical solutions*, Sov. J. Nucl. Phys. **24**, 449 (1976)
-/

@[expose] public section

open Set Real MeasureTheory PhysicsMath.ClassicalFieldTheory.Solitons
  PhysicsMath.StatisticalMechanics.Nucleation
open scoped Topology

namespace PhysicsMath.ClassicalFieldTheory.VacuumDecay

variable {d : ℕ} {σ ε R : ℝ}

/-- The action `ω_d (d σ R^(d-1) - ε R^d)` of a bubble of the radius `R` in the thin-wall
approximation: the area times the tension minus the volume times the gain. -/
noncomputable def thinWallAction (d : ℕ) (σ ε R : ℝ) : ℝ :=
  unitBallVolume d * (d * σ * R ^ (d - 1) - ε * R ^ d)

/-- The radius `(d - 1) σ/ε` of the critical bubble. -/
noncomputable def thinWallRadius (d : ℕ) (σ ε : ℝ) : ℝ := (d - 1) * σ / ε

private theorem hasDerivAt_thinWallAction (hd : 2 ≤ d) (σ ε R : ℝ) :
    HasDerivAt (thinWallAction d σ ε)
      (unitBallVolume d * d * R ^ (d - 2) * ((d - 1) * σ - ε * R)) R := by
  refine ((((hasDerivAt_pow (d - 1) R).const_mul (d * σ)).sub
    ((hasDerivAt_pow d R).const_mul ε)).const_mul (unitBallVolume d)).congr_deriv ?_
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  rw [show n + 2 - 1 - 1 = n by omega, show n + 2 - 1 = n + 1 by omega,
    show n + 2 - 2 = n by omega]
  push_cast
  ring

/-- **The critical bubble**: the action of a bubble is largest at the radius `(d - 1) σ/ε`. -/
theorem thinWallAction_lt_radius (hd : 2 ≤ d) (hσ : 0 < σ) (hε : 0 < ε) (hR : 0 ≤ R)
    (hne : R ≠ thinWallRadius d σ ε) :
    thinWallAction d σ ε R < thinWallAction d σ ε (thinWallRadius d σ ε) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hR0 : 0 < thinWallRadius d σ ε := div_pos (mul_pos (by linarith) hσ) hε
  have hc : Continuous (thinWallAction d σ ε) :=
    continuous_iff_continuousAt.2 fun r => (hasDerivAt_thinWallAction hd σ ε r).continuousAt
  have hpos : ∀ r : ℝ, 0 < r → 0 < unitBallVolume d * d * r ^ (d - 2) := fun r hr =>
    mul_pos (mul_pos (unitBallVolume_pos d) (by linarith)) (pow_pos hr _)
  have hsign : ∀ r, (d - 1) * σ - ε * r = ε * (thinWallRadius d σ ε - r) := fun r => by
    rw [thinWallRadius]
    field_simp
  rcases lt_or_gt_of_ne hne with h | h
  · refine strictMonoOn_of_deriv_pos (convex_Icc 0 (thinWallRadius d σ ε)) hc.continuousOn
      (fun r hr => ?_) ⟨hR, h.le⟩ ⟨hR0.le, le_rfl⟩ h
    rw [interior_Icc] at hr
    rw [(hasDerivAt_thinWallAction hd σ ε r).deriv, hsign]
    exact mul_pos (hpos r hr.1) (mul_pos hε (sub_pos.2 hr.2))
  · refine strictAntiOn_of_deriv_neg (convex_Ici (thinWallRadius d σ ε)) hc.continuousOn
      (fun r hr => ?_) self_mem_Ici h.le h
    rw [interior_Ici] at hr
    rw [(hasDerivAt_thinWallAction hd σ ε r).deriv, hsign]
    exact mul_neg_of_pos_of_neg (hpos r (hR0.trans hr))
      (mul_neg_of_pos_of_neg hε (sub_neg.2 hr))

/-- **The action of the critical bubble** `ω_d σ^d (d - 1)^(d-1)/ε^(d-1)`. -/
theorem thinWallAction_radius (hd : 1 ≤ d) (hε : ε ≠ 0) :
    thinWallAction d σ ε (thinWallRadius d σ ε)
      = unitBallVolume d * σ ^ d * (d - 1) ^ (d - 1) / ε ^ (d - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rw [thinWallAction, thinWallRadius, Nat.add_sub_cancel, pow_succ _ n, pow_succ σ n, div_pow,
    mul_pow]
  push_cast
  rw [add_sub_cancel_right]
  field_simp
  ring

private theorem unitBallVolume_four : unitBallVolume 4 = π ^ 2 / 2 := by
  rw [unitBallVolume, measureReal_def, InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp),
    finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity)]
  norm_num [Nat.factorial]

/-- In four dimensions the action is `2π² R³ σ - π² R⁴ ε/2`. -/
theorem thinWallAction_four (σ ε R : ℝ) :
    thinWallAction 4 σ ε R = 2 * π ^ 2 * R ^ 3 * σ - π ^ 2 / 2 * R ^ 4 * ε := by
  rw [thinWallAction, unitBallVolume_four, show 4 - 1 = 3 from rfl, Nat.cast_ofNat]
  ring

/-- **The action of Coleman's bubble** `27 π² σ⁴/(2 ε³)`, at `R₀ = 3σ/ε`. -/
theorem thinWallAction_radius_four (hε : ε ≠ 0) :
    thinWallAction 4 σ ε (3 * σ / ε) = 27 * π ^ 2 * σ ^ 4 / (2 * ε ^ 3) := by
  have h : thinWallRadius 4 σ ε = 3 * σ / ε := by
    rw [thinWallRadius]
    push_cast
    ring
  rw [← h, thinWallAction_radius (by norm_num) hε, unitBallVolume_four,
    show 4 - 1 = 3 from rfl, Nat.cast_ofNat]
  field_simp
  ring

/-- In three dimensions the action is the work of forming a drop. -/
theorem thinWallAction_three (σ ε R : ℝ) : thinWallAction 3 σ ε R = dropWork σ ε R := by
  rw [thinWallAction, unitBallVolume_three, dropWork, show 3 - 1 = 2 from rfl, Nat.cast_ofNat]
  ring

/-- **At high temperature** the action of the critical bubble, per inverse temperature, is the
barrier `16 π σ³/(3 ε²)` of the classical theory of nucleation. -/
theorem thinWallAction_radius_three (hε : ε ≠ 0) :
    thinWallAction 3 σ ε (criticalDropRadius σ ε) = nucleationBarrier σ ε := by
  rw [thinWallAction_three, dropWork_criticalDropRadius hε]

/-! ### The tension of the wall -/

/-- The **tension** `∫_a^b √(2U(φ)) dφ` of a wall between the vacua `a` and `b`. -/
noncomputable def wallTension (U : ℝ → ℝ) (a b : ℝ) : ℝ := ∫ y in a..b, √(2 * U y)

/-- **No wall has less energy per area than `∫ √(2U) dφ`.** -/
theorem wallTension_le_fieldEnergy {U φ π' : ℝ → ℝ} {a b : ℝ} (hU : Continuous U)
    (hU0 : ∀ y, 0 ≤ U y) (h : IsFieldConfiguration U φ π' a b) :
    |wallTension U a b| ≤ fieldEnergy U φ π' := by
  set W : ℝ → ℝ := fun y => ∫ s in a..y, √(2 * U s) with hW
  have hc : Continuous fun y => √(2 * U y) := (continuous_const.mul hU).sqrt
  have hd : ∀ y, HasDerivAt W (√(2 * U y)) y := fun y => hc.integral_hasStrictDerivAt a y
    |>.hasDerivAt
  have hderiv : deriv W = fun y => √(2 * U y) := funext fun y => (hd y).deriv
  have hW1 : ContDiff ℝ 1 W :=
    contDiff_one_iff_deriv.2 ⟨fun y => (hd y).differentiableAt, hderiv ▸ hc⟩
  have hUW : (fun y => deriv W y ^ 2 / 2) = U := by
    funext y
    rw [hderiv, sq_sqrt (mul_nonneg two_pos.le (hU0 y))]
    ring
  have key := abs_sub_le_fieldEnergy hW1 (φ := φ) (π' := π') (a := a) (b := b) (hUW ▸ h)
  rw [hUW] at key
  simpa [hW, wallTension] using key

/-- **The tension of the quartic potential** is `(2√2/3) √λ v³`, the energy of the kink. -/
theorem wallTension_quartic {lam v : ℝ} (hlam : 0 ≤ lam) (hv : 0 ≤ v) :
    wallTension (quarticPotential lam v) (-v) v = quarticKinkMass lam v := by
  have hcont : Continuous (deriv (quarticSuperpotential lam v)) := by
    rw [deriv_quarticSuperpotential]
    fun_prop
  have e : EqOn (fun y => √(2 * quarticPotential lam v y))
      (deriv (quarticSuperpotential lam v)) (uIcc (-v) v) := by
    intro y hy
    rw [uIcc_of_le (neg_le_self hv)] at hy
    have h0 : 0 ≤ deriv (quarticSuperpotential lam v) y := by
      rw [deriv_quarticSuperpotential]
      exact mul_nonneg (sqrt_nonneg _) (sub_nonneg.2 (sq_le_sq' hy.1 hy.2))
    dsimp only
    rw [quarticPotential_eq hlam, mul_div_cancel₀ _ (two_ne_zero' ℝ), sqrt_sq h0]
  rw [wallTension, intervalIntegral.integral_congr e,
    intervalIntegral.integral_deriv_eq_sub (fun y _ =>
      (hasDerivAt_quarticSuperpotential lam v y).differentiableAt)
      (hcont.intervalIntegrable _ _), quarticSuperpotential_sub]

end PhysicsMath.ClassicalFieldTheory.VacuumDecay
