module

public import PhysicsMath.Mathematics.LinearBirthDeath
public import PhysicsMath.Optics.Lasers.PhotonBirthDeath
public import PhysicsMath.Optics.Optomechanics.DynamicalBackaction

/-!
# Cooling by light, and its quantum limit

The light in the cavity pushes the mirror with a force whose spectrum is
`S(ω) = g² κ / (κ²/4 + (ω + δ)²)`. By the golden rule it removes a quantum of the mirror from the
level `n` at the rate `n A₋` and adds one at the rate `(n+1) A₊`, `A∓ = S(±Ω)`. A heat bath with
the damping `Γ` and the mean number of quanta `n̄` adds the rates `Γ (n̄+1) n` and `Γ n̄ (n+1)`.
The stationary distribution is thermal with the mean

`n_f = (Γ_opt n_min + Γ n̄) / (Γ_opt + Γ)`, `Γ_opt = A₋ - A₊`, `n_min = A₊ / Γ_opt`.

For laser light `n_min = (κ²/4 + (δ + Ω)²)/(-4 δ Ω)`, and its smallest value over all detunings is
`(√(1 + κ²/(4Ω²)) - 1)/2`, at `δ = -√(Ω² + κ²/4)`. So **the ground state (`n_min < 1`) can be
reached exactly if `κ < 4√2 Ω`**. No set of laser lines does better.

## Physical assumptions
Inputs: the spectrum `S` of the force of the light (that of the linearized cavity with vacuum
noise), the golden rule for the rates of the jumps, the rates of the heat bath, and the master
equation of the populations with these rates (weak coupling, `g ≪ κ`). Several laser lines are
taken to add their rates (no interference between them).

## Main definitions
- `forceSpectrum`, `ladderRate`, `finalOccupation`, `occupationLimit`, `minOccupation`

## Main results
- `isStationaryPhotons_cooling_iff`, `not_isStationaryPhotons_cooling`: **the stationary state**
- `finalOccupation_eq`, `finalOccupation_lt_one_iff`, `finalOccupation_lt_iff`
- `tendsto_mean_finalOccupation`: **the mean number converges from every start**
- `minOccupation_le`, `occupationLimit_eq_minOccupation_iff`, `minOccupation_lt_one_iff`
- `tendsto_minOccupation_resolved`, `tendsto_minOccupation_unresolved`: `κ²/(16 Ω²)` and `κ/(4Ω)`
- `minOccupation_le_of_lines`, `occupation_eq_bose_effectiveTemperature`

## Not covered
The quantum master equation of cavity and mirror, from which these rates follow for weak coupling;
the coherences of the mirror; squeezed or measured light, which can go below the limit.

## References
- I. Wilson-Rae, N. Nooshi, W. Zwerger, T. J. Kippenberg, *Theory of ground state cooling of a
  mechanical oscillator using dynamical backaction*, Phys. Rev. Lett. 99, 093901 (2007)
- F. Marquardt, J. P. Chen, A. A. Clerk, S. M. Girvin, *Quantum theory of cavity-assisted sideband
  cooling of mechanical motion*, Phys. Rev. Lett. 99, 093902 (2007)
- J. D. Teufel et al., *Sideband cooling of micromechanical motion to the quantum ground state*,
  Nature 475, 359 (2011)
-/

@[expose] public section

open Set Filter Real PhysicsMath.Mathematics
open PhysicsMath.Optics.Lasers PhysicsMath.Optics.QuantumOptics
open scoped Topology

namespace PhysicsMath.Optics.Optomechanics

/-- The spectrum `g² κ / (κ²/4 + (ω + δ)²)` of the force of the light on the mirror. -/
noncomputable def forceSpectrum (g2 κ δ ω : ℝ) : ℝ := g2 * κ / (κ ^ 2 / 4 + (ω + δ) ^ 2)

/-- The difference of the rates of cooling and heating is the optical damping of
`DynamicalBackaction.lean`. -/
theorem forceSpectrum_sub (g2 κ δ Ω : ℝ) :
    forceSpectrum g2 κ δ Ω - forceSpectrum g2 κ δ (-Ω) = opticalDamping g2 κ δ Ω := by
  unfold forceSpectrum opticalDamping
  rw [show (Ω + δ) ^ 2 = (δ + Ω) ^ 2 by ring, show (-Ω + δ) ^ 2 = (δ - Ω) ^ 2 by ring]
  ring

/-! ### The stationary state -/

variable {Am Ap Γ nb : ℝ}

/-- The rate `A (n+1)` of the jump `n → n+1`; for the mirror `A = A₊ + Γ n̄`. -/
def ladderRate (A : ℝ) (n : ℕ) : ℝ := A * (n + 1)

/-- The mean number of quanta `(A₊ + Γ n̄)/(A₋ - A₊ + Γ)` of the stationary state. -/
noncomputable def finalOccupation (Am Ap Γ nb : ℝ) : ℝ := (Ap + Γ * nb) / (Am - Ap + Γ)

/-- **The stationary state of the cooled mirror** is unique and thermal, and its mean number of
quanta is `finalOccupation`. -/
theorem isStationaryPhotons_cooling_iff (hAp : 0 ≤ Ap) (hΓ : 0 ≤ Γ) (hnb : 0 ≤ nb)
    (h : Ap < Am + Γ) {p : ℕ → ℝ} (hp : HasSum p 1) :
    ∃ (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1),
      (IsStationaryPhotons (ladderRate (Ap + Γ * nb)) (cavityLoss (Am + Γ * (nb + 1))) p
        ↔ p = (thermalStatistics h0 h1).prob)
      ∧ meanPhotonNumber (thermalStatistics h0 h1) = finalOccupation Am Ap Γ nb := by
  have hA : 0 ≤ Ap + Γ * nb := add_nonneg hAp (mul_nonneg hΓ hnb)
  have hAC : Ap + Γ * nb < Am + Γ * (nb + 1) := by linear_combination h
  have hC : 0 < Am + Γ * (nb + 1) := hA.trans_lt hAC
  refine ⟨_, div_nonneg hA hC.le, (div_lt_one hC).2 hAC,
    isStationaryPhotons_linear_iff hA hC hAC hp, ?_⟩
  have h2 : Am + Γ * (nb + 1) - (Ap + Γ * nb) = Am - Ap + Γ := by ring
  rw [meanPhotonNumber_thermalStatistics, finalOccupation, one_sub_div hC.ne',
    div_div_div_cancel_right₀ hC.ne', h2]

/-- If the light heats more than the bath damps, there is no stationary state. -/
theorem not_isStationaryPhotons_cooling (hAm : 0 < Am) (hΓ : 0 ≤ Γ) (hnb : 0 ≤ nb)
    (h : Am + Γ ≤ Ap) {p : ℕ → ℝ} (hp : HasSum p 1) :
    ¬IsStationaryPhotons (ladderRate (Ap + Γ * nb)) (cavityLoss (Am + Γ * (nb + 1))) p :=
  not_isStationaryPhotons_linear (add_pos_of_pos_of_nonneg hAm
    (mul_nonneg hΓ (add_nonneg hnb zero_le_one))) (by linear_combination h) hp

/-- `n_f` is the mean of `n_min` and `n̄` with the weights `Γ_opt` and `Γ`. -/
theorem finalOccupation_eq (h : Ap ≠ Am) :
    finalOccupation Am Ap Γ nb
      = ((Am - Ap) * (Ap / (Am - Ap)) + Γ * nb) / ((Am - Ap) + Γ) := by
  rw [finalOccupation, mul_div_cancel₀ _ (sub_ne_zero.2 h.symm)]

/-- **The bath allows the ground state** exactly if `Γ (n̄ - 1) < Γ_opt (1 - n_min)`. -/
theorem finalOccupation_lt_one_iff (h : Ap < Am) (hΓ : 0 ≤ Γ) :
    finalOccupation Am Ap Γ nb < 1
      ↔ Γ * (nb - 1) < (Am - Ap) * (1 - Ap / (Am - Ap)) := by
  have hd : 0 < Am - Ap + Γ := by linarith
  rw [finalOccupation, div_lt_one hd, mul_sub (Am - Ap), mul_one,
    mul_div_cancel₀ _ (sub_pos.2 h).ne']
  constructor <;> intro h' <;> linarith

/-- The light makes the mirror colder than the bath exactly if `n_min < n̄`. -/
theorem finalOccupation_lt_iff (h : Ap < Am) (hΓ : 0 ≤ Γ) :
    finalOccupation Am Ap Γ nb < nb ↔ Ap / (Am - Ap) < nb := by
  have hd : 0 < Am - Ap + Γ := by linarith
  rw [finalOccupation, div_lt_iff₀ hd, div_lt_iff₀ (sub_pos.2 h)]
  constructor <;> intro h' <;> linear_combination h'

/-! ### The approach to the stationary state -/

/-- A distribution that is stationary in the sense of `PhotonBirthDeath.lean` and has a second
moment solves the time dependent master equation, so `IsBirthDeathMotion` describes the mirror;
by `IsBirthDeathMotion.tendsto_mean` its mean number of quanta converges from every start. -/
theorem isBirthDeathMotion_of_isStationaryPhotons {A C : ℝ} {q : ℕ → ℝ}
    (h : IsStationaryPhotons (ladderRate A) (cavityLoss C) q)
    (hq : Summable fun n : ℕ => ((n : ℝ) + 1) ^ 2 * |q n|) :
    IsBirthDeathMotion A C fun _ => q := by
  refine isBirthDeathMotion_const (fun n => ?_) hq
  cases n with
  | zero =>
    have := h.zero
    simp only [ladderRate, cavityLoss, Nat.cast_one, mul_one, Nat.cast_zero, zero_add] at this
    exact sub_eq_zero.2 this
  | succ n =>
    have := h.succ n
    simp only [ladderRate, cavityLoss, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc,
      one_add_one_eq_two] at this
    exact sub_eq_zero.2 this

/-- **From every initial distribution the mean number of quanta tends to `finalOccupation`.** -/
theorem tendsto_mean_finalOccupation (hAp : 0 ≤ Ap) (hΓ : 0 ≤ Γ) (hnb : 0 ≤ nb)
    (h : Ap < Am + Γ) {p : ℝ → ℕ → ℝ}
    (hp : IsBirthDeathMotion (Ap + Γ * nb) (Am + Γ * (nb + 1)) p) (h1 : ∑' n, p 0 n = 1) :
    Tendsto (fun t => ∑' n : ℕ, (n : ℝ) * p t n) atTop (𝓝 (finalOccupation Am Ap Γ nb)) := by
  have e : finalOccupation Am Ap Γ nb
      = (Ap + Γ * nb) / (Am + Γ * (nb + 1) - (Ap + Γ * nb)) := by
    rw [finalOccupation]
    ring
  rw [e]
  exact hp.tendsto_mean (add_nonneg hAp (mul_nonneg hΓ hnb)) (by linear_combination h) h1

/-! ### The quantum limit of laser cooling -/

/-- The occupation `n_min = (κ²/4 + (δ + Ω)²)/(-4 δ Ω)` that laser light leaves without a bath. -/
noncomputable def occupationLimit (κ δ Ω : ℝ) : ℝ := (κ ^ 2 / 4 + (δ + Ω) ^ 2) / (-4 * δ * Ω)

/-- The smallest occupation `(√(1 + κ²/(4Ω²)) - 1)/2` over all detunings. -/
noncomputable def minOccupation (κ Ω : ℝ) : ℝ := (√(1 + κ ^ 2 / (4 * Ω ^ 2)) - 1) / 2

variable {g2 κ δ Ω : ℝ}

/-- `A₊/(A₋ - A₊)` for laser light. -/
theorem heating_div_damping (hg : g2 ≠ 0) (hκ : 0 < κ) (hδ : δ ≠ 0) (hΩ : Ω ≠ 0) :
    forceSpectrum g2 κ δ (-Ω) / opticalDamping g2 κ δ Ω = occupationLimit κ δ Ω := by
  have h1 : 0 < κ ^ 2 / 4 + (δ + Ω) ^ 2 := by positivity
  have h2 : 0 < κ ^ 2 / 4 + (δ - Ω) ^ 2 := by positivity
  rw [opticalDamping_eq_div hκ, forceSpectrum, occupationLimit,
    show (-Ω + δ) ^ 2 = (δ - Ω) ^ 2 by ring]
  have hκ' := hκ.ne'
  field_simp

private theorem sqrt_one_add (hΩ : 0 < Ω) (κ : ℝ) :
    √(1 + κ ^ 2 / (4 * Ω ^ 2)) = √(Ω ^ 2 + κ ^ 2 / 4) / Ω := by
  have e : 1 + κ ^ 2 / (4 * Ω ^ 2) = (Ω ^ 2 + κ ^ 2 / 4) / Ω ^ 2 := by field_simp
  rw [e, Real.sqrt_div (by positivity), Real.sqrt_sq hΩ.le]

private theorem occupationLimit_sub (hδ : δ < 0) (hΩ : 0 < Ω) (κ : ℝ) :
    occupationLimit κ δ Ω - minOccupation κ Ω
      = (√(Ω ^ 2 + κ ^ 2 / 4) + δ) ^ 2 / (-4 * δ * Ω) := by
  have ha : √(Ω ^ 2 + κ ^ 2 / 4) ^ 2 = Ω ^ 2 + κ ^ 2 / 4 := Real.sq_sqrt (by positivity)
  rw [occupationLimit, minOccupation, sqrt_one_add hΩ]
  have := hδ.ne
  have := hΩ.ne'
  generalize √(Ω ^ 2 + κ ^ 2 / 4) = a at ha ⊢
  field_simp
  linear_combination 8 * ha

/-- **The quantum limit**: no red detuning leaves fewer quanta than `minOccupation`. -/
theorem minOccupation_le (hδ : δ < 0) (hΩ : 0 < Ω) (κ : ℝ) :
    minOccupation κ Ω ≤ occupationLimit κ δ Ω := by
  rw [← sub_nonneg, occupationLimit_sub hδ hΩ]
  have : 0 < -4 * δ * Ω := mul_pos (by linarith) hΩ
  positivity

/-- The limit is reached exactly at `δ = -√(Ω² + κ²/4)`. -/
theorem occupationLimit_eq_minOccupation_iff (hδ : δ < 0) (hΩ : 0 < Ω) (κ : ℝ) :
    occupationLimit κ δ Ω = minOccupation κ Ω ↔ δ = -√(Ω ^ 2 + κ ^ 2 / 4) := by
  have : 0 < -4 * δ * Ω := mul_pos (by linarith) hΩ
  rw [← sub_eq_zero, occupationLimit_sub hδ hΩ, div_eq_zero_iff, or_iff_left this.ne',
    sq_eq_zero_iff, add_comm, add_eq_zero_iff_eq_neg]

/-- **Ground state cooling is possible exactly if `κ < 4√2 Ω`.** -/
theorem minOccupation_lt_one_iff (hκ : 0 ≤ κ) (hΩ : 0 < Ω) :
    minOccupation κ Ω < 1 ↔ κ < 4 * √2 * Ω := by
  have h2 : (4 * √2 * Ω) ^ 2 = 32 * Ω ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
    ring
  have h3 : minOccupation κ Ω < 1 ↔ √(1 + κ ^ 2 / (4 * Ω ^ 2)) < 3 := by
    unfold minOccupation
    constructor <;> intro <;> linarith
  rw [h3, Real.sqrt_lt' three_pos, ← pow_lt_pow_iff_left₀ hκ (by positivity) two_ne_zero, h2,
    ← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linear_combination h

private theorem minOccupation_eq_div (hΩ : Ω ≠ 0) (κ : ℝ) :
    minOccupation κ Ω = κ ^ 2 / (8 * Ω ^ 2 * (√(1 + κ ^ 2 / (4 * Ω ^ 2)) + 1)) := by
  have h : √(1 + κ ^ 2 / (4 * Ω ^ 2)) ^ 2 = 1 + κ ^ 2 / (4 * Ω ^ 2) :=
    Real.sq_sqrt (by positivity)
  have h0 : 0 < √(1 + κ ^ 2 / (4 * Ω ^ 2)) + 1 := by positivity
  rw [minOccupation, eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩ))
    h0.ne')]
  have e : κ ^ 2 = 4 * Ω ^ 2 * (√(1 + κ ^ 2 / (4 * Ω ^ 2)) ^ 2 - 1) := by
    rw [h]
    field_simp
    ring
  conv_rhs => rw [e]
  ring

/-- **A good cavity** (resolved sidebands): `n_min ≈ κ²/(16 Ω²)`. -/
theorem tendsto_minOccupation_resolved (hΩ : Ω ≠ 0) :
    Tendsto (fun κ => minOccupation κ Ω / κ ^ 2) (𝓝[≠] 0) (𝓝 (1 / (16 * Ω ^ 2))) := by
  have h : Tendsto (fun κ : ℝ => 1 / (8 * Ω ^ 2 * (√(1 + κ ^ 2 / (4 * Ω ^ 2)) + 1))) (𝓝[≠] 0)
      (𝓝 (1 / (16 * Ω ^ 2))) := by
    have h0 : 8 * Ω ^ 2 * (√(1 + (0 : ℝ) ^ 2 / (4 * Ω ^ 2)) + 1) = 16 * Ω ^ 2 := by
      rw [zero_pow two_ne_zero, zero_div, add_zero, Real.sqrt_one]
      ring
    rw [← h0]
    refine (ContinuousAt.tendsto ?_).mono_left nhdsWithin_le_nhds
    refine continuousAt_const.div (by fun_prop) ?_
    rw [h0]
    positivity
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  rw [minOccupation_eq_div hΩ, div_right_comm, div_self (pow_ne_zero 2 hκ)]

/-- **A bad cavity** (unresolved sidebands): `n_min ≈ κ/(4 Ω)`. -/
theorem tendsto_minOccupation_unresolved (hΩ : 0 < Ω) :
    Tendsto (fun κ => minOccupation κ Ω / κ) atTop (𝓝 (1 / (4 * Ω))) := by
  have h : Tendsto (fun κ : ℝ => (√(κ⁻¹ ^ 2 + 1 / (4 * Ω ^ 2)) - κ⁻¹) / 2) atTop
      (𝓝 ((√((0 : ℝ) ^ 2 + 1 / (4 * Ω ^ 2)) - 0) / 2)) := by
    have hc : Continuous fun u : ℝ => (√(u ^ 2 + 1 / (4 * Ω ^ 2)) - u) / 2 := by fun_prop
    exact (hc.tendsto 0).comp tendsto_inv_atTop_zero
  have e : (√((0 : ℝ) ^ 2 + 1 / (4 * Ω ^ 2)) - 0) / 2 = 1 / (4 * Ω) := by
    have : 1 / (4 * Ω ^ 2) = (1 / (2 * Ω)) ^ 2 := by
      field_simp
      ring
    rw [zero_pow two_ne_zero, zero_add, sub_zero, this, Real.sqrt_sq (by positivity)]
    ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with κ hκ
  have h1 : √(κ⁻¹ ^ 2 + 1 / (4 * Ω ^ 2)) = √(1 + κ ^ 2 / (4 * Ω ^ 2)) / κ := by
    have e : κ⁻¹ ^ 2 + 1 / (4 * Ω ^ 2) = (1 + κ ^ 2 / (4 * Ω ^ 2)) / κ ^ 2 := by
      field_simp
    rw [e, Real.sqrt_div (by positivity), Real.sqrt_sq hκ.le]
  rw [h1, minOccupation]
  field_simp

/-- **No set of laser lines does better**: with lines of any strengths and detunings the
occupation without a bath is at least `minOccupation`. -/
theorem minOccupation_le_of_lines {ι : Type*} (s : Finset ι) {g δ : ι → ℝ}
    (hg : ∀ i ∈ s, 0 ≤ g i) (hκ : 0 < κ) (hΩ : 0 < Ω)
    (h : ∑ i ∈ s, forceSpectrum (g i) κ (δ i) (-Ω) < ∑ i ∈ s, forceSpectrum (g i) κ (δ i) Ω) :
    minOccupation κ Ω ≤ (∑ i ∈ s, forceSpectrum (g i) κ (δ i) (-Ω))
      / (∑ i ∈ s, forceSpectrum (g i) κ (δ i) Ω
        - ∑ i ∈ s, forceSpectrum (g i) κ (δ i) (-Ω)) := by
  set n := minOccupation κ Ω with hn
  have hn0 : 0 ≤ n := by
    have : (1 : ℝ) ≤ √(1 + κ ^ 2 / (4 * Ω ^ 2)) :=
      Real.one_le_sqrt.2 (le_add_of_nonneg_right (by positivity))
    rw [hn, minOccupation]
    linarith
  have line : ∀ i ∈ s, n * forceSpectrum (g i) κ (δ i) Ω
      ≤ (n + 1) * forceSpectrum (g i) κ (δ i) (-Ω) := fun i hi => by
    have h1 : 0 < κ ^ 2 / 4 + (Ω + δ i) ^ 2 := by positivity
    have h2 : 0 < κ ^ 2 / 4 + (-Ω + δ i) ^ 2 := by positivity
    have key : n * (-4 * δ i * Ω) ≤ κ ^ 2 / 4 + (Ω + δ i) ^ 2 := by
      rcases lt_or_ge (δ i) 0 with hd | hd
      · have h3 := minOccupation_le hd hΩ κ
        rw [occupationLimit, le_div_iff₀ (mul_pos (by linarith) hΩ), ← hn,
          add_comm (δ i)] at h3
        exact h3
      · refine le_trans (mul_nonpos_of_nonneg_of_nonpos hn0 ?_) h1.le
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hΩ.le
    unfold forceSpectrum
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ h1 h2]
    have e : (n + 1) * (g i * κ) * (κ ^ 2 / 4 + (Ω + δ i) ^ 2)
        - n * (g i * κ) * (κ ^ 2 / 4 + (-Ω + δ i) ^ 2)
        = g i * κ * (κ ^ 2 / 4 + (Ω + δ i) ^ 2 - n * (-4 * δ i * Ω)) := by ring
    have := mul_nonneg (mul_nonneg (hg i hi) hκ.le) (sub_nonneg.2 key)
    linarith
  have sum := Finset.sum_le_sum line
  rw [← Finset.mul_sum, ← Finset.mul_sum] at sum
  rw [le_div_iff₀ (sub_pos.2 h)]
  linear_combination sum

/-- The temperature `ħΩ/(k log (A₋/A₊))` of detailed balance between the two rates. -/
noncomputable def effectiveTemperature (hbar kB Ω Am Ap : ℝ) : ℝ :=
  hbar * Ω / kB / log (Am / Ap)

/-- **Detailed balance**: `A₊/A₋` is the Boltzmann factor of the effective temperature, and the
occupation without a bath is that of Bose and Einstein. -/
theorem occupation_eq_bose_effectiveTemperature {hbar kB : ℝ} (hh : hbar ≠ 0) (hk : kB ≠ 0)
    (hΩ : Ω ≠ 0) (hAp : 0 < Ap) (h : Ap < Am) :
    rexp (-(hbar * Ω / (kB * effectiveTemperature hbar kB Ω Am Ap))) = Ap / Am
      ∧ Ap / (Am - Ap)
        = 1 / (rexp (hbar * Ω / (kB * effectiveTemperature hbar kB Ω Am Ap)) - 1) := by
  have hAm : 0 < Am := hAp.trans h
  have e : hbar * Ω / (kB * effectiveTemperature hbar kB Ω Am Ap)
      = hbar * Ω / kB / (hbar * Ω / kB / log (Am / Ap)) := by
    rw [effectiveTemperature, div_mul_eq_div_div]
  have h1 : rexp (-(hbar * Ω / (kB * effectiveTemperature hbar kB Ω Am Ap))) = Ap / Am := by
    rw [e]
    exact exp_neg_quantum_div_effectiveTemperature hAp hAm (div_ne_zero (mul_ne_zero hh hΩ) hk)
  refine ⟨h1, ?_⟩
  have h2 : rexp (hbar * Ω / (kB * effectiveTemperature hbar kB Ω Am Ap)) = Am / Ap := by
    rw [← inv_inj, ← Real.exp_neg, h1, inv_div]
  rw [h2, div_sub_one hAp.ne', one_div_div]

end PhysicsMath.Optics.Optomechanics
