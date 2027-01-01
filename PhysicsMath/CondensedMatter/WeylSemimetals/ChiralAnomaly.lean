module

public import PhysicsMath.CondensedMatter.WeylSemimetals.LandauLevels
public import PhysicsMath.CondensedMatter.WeylSemimetals.NielsenNinomiya
public import PhysicsMath.Mathematics.ShiftedThresholdCount

/-!
# The chiral anomaly of Weyl electrons (Nielsen–Ninomiya)

A sample of length `L` along the magnetic field, with periodic ends, and an electric field `E`
along `B`. The wave numbers start at `kⱼ = 2πj/L` and obey `ħ k̇ = qE`. The levels `±` with
`n ≥ 1` of `LandauLevels.lean` never cross zero energy; the level `0`, with the energy `χvħk`,
does. In a time `T` the net number of its wave numbers that cross upwards is `⌈a⌉` for `χ = 1`
and `-⌊a⌋` for `χ = -1`, with `a = qETL/(2πħ)`, each with one state per flux quantum of `B`.
Hence, per volume and time and for a long sample, a node of chirality `χ` gains
`χ q² E B/(4π²ħ²)` states above zero energy. **Electrons move from the nodes of chirality `-1`
to those of chirality `+1`.** In a crystal the chiralities add up to zero, so the total charge is
conserved: there is no anomaly of the sum.

When the flux through the ring formed by the periodic sample changes by `m` flux quanta
(`a = m`), the spectrum returns to itself and exactly `χm` states per flux quantum of `B` have
crossed: the spectral flow.

## Physical assumptions
Non-interacting electrons near a node with the isotropic linear Hamiltonian of
`LandauLevels.lean`; given static magnetic and electric fields; the electric field changes the wave
numbers by `ħ k̇ = qE`, and the levels keep their occupation while they follow this slow change
(both are inputs). No scattering between states. The crossings are counted at zero energy, the
energy of the node.

## Main definitions
- `waveNumber p L E j t`
- `zeroLevelEnergy p χ v L E j t`
- `netCrossings p χ v L E T`

## Main results
- `eq_waveNumber`: the solution of `ħ k̇ = qE`
- `landauEnergy_pos` (in `LandauLevels.lean`): the levels `n ≥ 1` do not cross
- `netCrossings_one`, `netCrossings_neg_one`
- `tendsto_anomaly`: **`χ q² E B/(4π²ħ²)`**
- `netCrossings_of_flux_quanta`, `zeroLevelEnergy_of_flux_quanta`: spectral flow
- `sum_netCrossings_eq_zero`: the total vanishes for the nodes of a crystal

## Not covered
Anisotropic and tilted cones, scattering (see `Magnetoconductance.lean`), the triangle diagram of
the relativistic anomaly.

## References
- H. B. Nielsen, M. Ninomiya, *The Adler–Bell–Jackiw anomaly and Weyl fermions in a crystal*,
  Phys. Lett. B **130**, 389 (1983)
- S. L. Adler, *Axial-Vector Vertex in Spinor Electrodynamics*, Phys. Rev. **177**, 2426 (1969); J.
  S. Bell, R. Jackiw, *A PCAC puzzle: π⁰→γγ in the σ-model*, Nuovo Cimento A **60**, 47 (1969)
  (origin of the name)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.WeylSemimetals

open PhysicsMath.CondensedMatter.QuantumHall PhysicsMath.Mathematics Filter Topology
open scoped Real

variable (p : ChargedParticle) (χ v L E : ℝ)

/-- The wave number `2πj/L + qEt/ħ` of the `j`-th state along the field at the time `t`. -/
noncomputable def waveNumber (j : ℤ) (t : ℝ) : ℝ :=
  2 * π * j / L + p.charge * E * t / p.hbar

/-- The energy `χvħk` of the level `0` of the `j`-th state at the time `t`. -/
noncomputable def zeroLevelEnergy (j : ℤ) (t : ℝ) : ℝ := χ * v * p.hbar * waveNumber p L E j t

/-- The number of wave numbers whose level `0` crosses zero energy upwards between the times `0`
and `T`, minus the number of those that cross downwards. -/
noncomputable def netCrossings (T : ℝ) : ℤ :=
  ∑ᶠ j : ℤ, ((if 0 < zeroLevelEnergy p χ v L E j T then (1 : ℤ) else 0)
    - (if 0 < zeroLevelEnergy p χ v L E j 0 then 1 else 0))

variable {p χ v L E}

theorem hasDerivAt_waveNumber (j : ℤ) (t : ℝ) :
    HasDerivAt (fun t => p.hbar * waveNumber p L E j t) (p.charge * E) t := by
  have h := (((hasDerivAt_id t).const_mul (p.charge * E)).div_const p.hbar).const_add
    (2 * π * j / L) |>.const_mul p.hbar
  rw [mul_one, mul_div_cancel₀ _ p.hbar_pos.ne'] at h
  exact h

/-- The only solution of `ħ k̇ = qE` with `k(0) = 2πj/L`. -/
theorem eq_waveNumber {κ : ℝ → ℝ} {j : ℤ}
    (h : ∀ t, HasDerivAt (fun t => p.hbar * κ t) (p.charge * E) t) (h0 : κ 0 = 2 * π * j / L) :
    κ = waveNumber p L E j := by
  funext t
  have hd : ∀ s, HasDerivAt (fun t => p.hbar * κ t - p.hbar * waveNumber p L E j t) 0 s := by
    intro s
    have := (h s).sub (hasDerivAt_waveNumber (p := p) (L := L) (E := E) j s)
    rwa [sub_self] at this
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
    t 0
  have h00 : waveNumber p L E j 0 = κ 0 := by
    rw [h0, waveNumber, mul_zero, zero_div, add_zero]
  rw [h00, sub_self, sub_eq_zero] at hc
  exact mul_left_cancel₀ p.hbar_pos.ne' hc

private theorem zeroLevelEnergy_eq (hL : L ≠ 0) (j : ℤ) (t : ℝ) :
    zeroLevelEnergy p χ v L E j t = χ * (v * p.hbar * (2 * π / L))
      * (j + p.charge * E * t * L / (2 * π * p.hbar)) := by
  have := p.hbar_pos.ne'
  rw [zeroLevelEnergy, waveNumber]
  field_simp

private theorem speed_pos (hv : 0 < v) (hL : 0 < L) : 0 < v * p.hbar * (2 * π / L) :=
  mul_pos (mul_pos hv p.hbar_pos) (div_pos Real.two_pi_pos hL)

/-- A node of chirality `+1`: `⌈qETL/(2πħ)⌉` wave numbers cross upwards. -/
theorem netCrossings_one (hv : 0 < v) (hL : 0 < L) (T : ℝ) :
    netCrossings p 1 v L E T = ⌈p.charge * E * T * L / (2 * π * p.hbar)⌉ := by
  rw [← finsum_indicator_pos_add_sub]
  refine finsum_congr fun j => ?_
  rw [zeroLevelEnergy_eq hL.ne', zeroLevelEnergy_eq hL.ne']
  simp only [one_mul, mul_pos_iff_of_pos_left (speed_pos hv hL), mul_zero, zero_mul, zero_div,
    add_zero]

/-- A node of chirality `-1`: `⌊qETL/(2πħ)⌋` wave numbers cross downwards. -/
theorem netCrossings_neg_one (hv : 0 < v) (hL : 0 < L) (T : ℝ) :
    netCrossings p (-1) v L E T = -⌊p.charge * E * T * L / (2 * π * p.hbar)⌋ := by
  have h : ∀ x : ℝ, v * p.hbar * (2 * π / L) * x < 0 ↔ x < 0 := fun x => by
    conv_lhs => rw [← mul_zero (v * p.hbar * (2 * π / L))]
    exact mul_lt_mul_iff_right₀ (speed_pos hv hL)
  rw [← finsum_indicator_neg_add_sub]
  refine finsum_congr fun j => ?_
  rw [zeroLevelEnergy_eq hL.ne', zeroLevelEnergy_eq hL.ne']
  simp only [neg_mul, one_mul, neg_pos, h, mul_zero, zero_mul, zero_div, add_zero]

private theorem abs_netCrossings_sub_le (hχ : χ = 1 ∨ χ = -1) (hv : 0 < v) (hL : 0 < L) (T : ℝ) :
    |(netCrossings p χ v L E T : ℝ) - χ * (p.charge * E * T * L / (2 * π * p.hbar))| ≤ 1 := by
  set a := p.charge * E * T * L / (2 * π * p.hbar) with ha
  rcases hχ with rfl | rfl
  · rw [netCrossings_one hv hL, one_mul, ← ha, abs_le]
    constructor <;> linarith [Int.le_ceil a, Int.ceil_lt_add_one a]
  · rw [netCrossings_neg_one hv hL, ← ha, abs_le]
    push_cast
    constructor <;> linarith [Int.floor_le a, Int.lt_floor_add_one a]

/-- **The chiral anomaly.** The transverse torus has `N` states per wave number, where
`L₁ L₂ = 2πNℓ²`. Per volume `L₁L₂L` and time `T`, the number of states of a node of chirality `χ`
that cross zero energy upwards tends to `χ q² E B/(4π²ħ²)` for a long sample. -/
theorem tendsto_anomaly (hχ : χ = 1 ∨ χ = -1) (hv : 0 < v) {N : ℕ} {L₁ L₂ T : ℝ} (h₁ : 0 < L₁)
    (h₂ : 0 < L₂) (hflux : L₁ * L₂ = 2 * π * N * p.magneticLength ^ 2) (hT : T ≠ 0) :
    Tendsto (fun L => N * (netCrossings p χ v L E T : ℝ) / (L₁ * L₂ * L * T)) atTop
      (𝓝 (χ * p.charge ^ 2 * E * p.field / (4 * π ^ 2 * p.hbar ^ 2))) := by
  have hħ := p.hbar_pos.ne'
  have hN : (N : ℝ) / (L₁ * L₂) = p.charge * p.field / (2 * π * p.hbar) := by
    have hq := left_ne_zero_of_mul p.charge_field_pos.ne'
    have hB := right_ne_zero_of_mul p.charge_field_pos.ne'
    rw [div_eq_div_iff (mul_pos h₁ h₂).ne' (mul_ne_zero Real.two_pi_pos.ne' hħ), hflux,
      p.magneticLength_sq]
    field_simp
  have hmain : Tendsto (fun L => (netCrossings p χ v L E T : ℝ) / (L * T)) atTop
      (𝓝 (χ * p.charge * E / (2 * π * p.hbar))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (show Tendsto (fun L : ℝ => |T|⁻¹ * L⁻¹) atTop (𝓝 0) by
        simpa using tendsto_inv_atTop_zero.const_mul |T|⁻¹)
    filter_upwards [eventually_gt_atTop 0] with L hL
    have hLT : 0 < L * |T| := mul_pos hL (abs_pos.2 hT)
    have e : (netCrossings p χ v L E T : ℝ) / (L * T) - χ * p.charge * E / (2 * π * p.hbar)
        = ((netCrossings p χ v L E T : ℝ)
          - χ * (p.charge * E * T * L / (2 * π * p.hbar))) / (L * T) := by
      have := hL.ne'
      field_simp
    rw [Real.norm_eq_abs, e, abs_div, abs_mul L, abs_of_pos hL, div_le_iff₀ hLT]
    refine (abs_netCrossings_sub_le hχ hv hL T).trans (le_of_eq ?_)
    have := hL.ne'
    have := (abs_pos.2 hT).ne'
    field_simp
  have h := hmain.const_mul ((N : ℝ) / (L₁ * L₂))
  have e1 : (N : ℝ) / (L₁ * L₂) * (χ * p.charge * E / (2 * π * p.hbar))
      = χ * p.charge ^ 2 * E * p.field / (4 * π ^ 2 * p.hbar ^ 2) := by
    rw [hN]
    field_simp
    ring
  rw [e1] at h
  refine h.congr fun L => ?_
  rw [div_mul_div_comm, mul_assoc (L₁ * L₂)]

/-! ### Spectral flow -/

/-- When the flux through the ring changes by `m` flux quanta, `qELT = mh`, the `j`-th energy
moves to the place of the `(j + m)`-th: the spectrum returns to itself. -/
theorem zeroLevelEnergy_of_flux_quanta (hL : L ≠ 0) {T : ℝ} {m : ℤ}
    (hm : p.charge * E * T * L = 2 * π * p.hbar * m) (j : ℤ) :
    zeroLevelEnergy p χ v L E j T = zeroLevelEnergy p χ v L E (j + m) 0 := by
  have h : p.charge * E * T * L / (2 * π * p.hbar) = m := by
    rw [hm, mul_div_cancel_left₀ _ (mul_ne_zero Real.two_pi_pos.ne' p.hbar_pos.ne')]
  rw [zeroLevelEnergy_eq hL, zeroLevelEnergy_eq hL, h, mul_zero, zero_mul, zero_div, add_zero,
    Int.cast_add]

/-- **Spectral flow**: when the flux through the ring changes by `m` flux quanta, exactly `χm`
wave numbers cross zero energy upwards. -/
theorem netCrossings_of_flux_quanta (hχ : χ = 1 ∨ χ = -1) (hv : 0 < v) (hL : 0 < L) {T : ℝ}
    {m : ℤ} (hm : p.charge * E * T * L = 2 * π * p.hbar * m) :
    (netCrossings p χ v L E T : ℝ) = χ * m := by
  have h : p.charge * E * T * L / (2 * π * p.hbar) = m := by
    rw [hm, mul_div_cancel_left₀ _ (mul_ne_zero Real.two_pi_pos.ne' p.hbar_pos.ne')]
  rcases hχ with rfl | rfl
  · rw [netCrossings_one hv hL, h, Int.ceil_intCast, one_mul]
  · rw [netCrossings_neg_one hv hL, h, Int.floor_intCast, Int.cast_neg, neg_one_mul]

/-- **In a crystal the anomaly cancels.** For the nodes of a periodic Bloch Hamiltonian, each
taken with an isotropic cone of its chirality and a velocity of its own, a change of the flux by
whole flux quanta moves as many states down as up. -/
theorem sum_netCrossings_eq_zero {G : Fin 3 → ℝ} (hG : ∀ i, 0 < G i)
    {d : (Fin 3 → ℝ) → Fin 3 → ℝ} (hd : ContDiff ℝ 2 d) (hp : IsBoxPeriodic G d)
    (h : ∀ k, d k = 0 → IsWeylPoint d k) {Z : Finset (Fin 3 → ℝ)}
    (hZ : ∀ z, z ∈ Z ↔ z ∈ periodBox G ∧ d z = 0) {w : (Fin 3 → ℝ) → ℝ} (hw : ∀ z ∈ Z, 0 < w z)
    (hL : 0 < L) {T : ℝ} {m : ℤ} (hm : p.charge * E * T * L = 2 * π * p.hbar * m) :
    ∑ z ∈ Z, netCrossings p (chirality d z) (w z) L E T = 0 := by
  have e : ∑ z ∈ Z, (netCrossings p (chirality d z) (w z) L E T : ℝ)
      = (∑ z ∈ Z, chirality d z) * m := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun z hz =>
      netCrossings_of_flux_quanta (h z ((hZ z).1 hz).2).chirality_eq (hw z hz) hL hm
  rw [sum_chirality_eq_zero hG hd hp h hZ, zero_mul] at e
  exact_mod_cast e

end PhysicsMath.CondensedMatter.WeylSemimetals
