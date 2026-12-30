module

public import PhysicsMath.Mathematics.AiryZeros
public import PhysicsMath.QuantumMechanics.OneDimension.Stationary

/-!
# A particle that bounces on a mirror in a homogeneous field of gravity

A particle of mass `m` above a horizontal mirror at `x = 0`, in the potential `mgx`, has the
stationary states

`-(ħ²/2m) ψ'' + mgxψ = Eψ` on `x > 0`, `ψ(0) = 0`, `ψ → 0` at infinity.

The energies are exactly `E_n = a_n (mg²ħ²/2)^{1/3}`, where `-a_n` are the zeros of the function
of Airy, and the states are the multiples of `Ai (x/ℓ - a_n)` with `ℓ = (ħ²/(2m²g))^{1/3}`. The
classical action obeys `∫ p dx = π ħ (n - ¼) + o(1)` for `n → ∞`: the wall gives a phase `½` and
the soft turning point a phase `¼`. For neutrons the height `E₁/(mg)` of the ground state is about
`13.7 μm`; Nesvizhevsky and others observed that their states above a mirror are discrete.

## Physical assumptions
- The time-independent Schrödinger equation.
- The potential `mgx` of a homogeneous field of gravity and an impenetrable mirror, `ψ(0) = 0`,
  are inputs that describe the system. (The mirror is an idealization.)
- `ψ` is taken as a solution on the whole line; the values for `x < 0` have no meaning, and every
  solution on `x > 0` has exactly one such continuation.

## Main definitions
- `Bouncer`, `Bouncer.IsBoundState`
- `Bouncer.length`: `ℓ`; `Bouncer.action E`: `∫₀^{E/mg} √(2m(E - mgx)) dx`

## Main results
- `Bouncer.IsBoundState.eq_airy`: the form of a bound state
- `Bouncer.exists_isBoundState_iff`: **the spectrum**
- `Bouncer.action_energy`: `∫ p dx = ħ ζ(a_n)` at the energy `E_n`
- `Bouncer.tendsto_action_sub`, `Bouncer.abs_action_sub_lt`: **the rule with the phase `¼`**
- `Bouncer.neutron_height`: between `13.3` and `13.95` micrometres

## Not covered
The completeness of the states in `L²(0, ∞)`; a mirror of finite height; the time evolution.

## References
- V. V. Nesvizhevsky et al., *Quantum states of neutrons in the Earth's gravitational field*,
  Nature **415**, 297 (2002)
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real

namespace PhysicsMath.QuantumMechanics.Semiclassics

open Mathematics OneDimension

/-- A particle above a mirror in a homogeneous field of gravity. -/
structure Bouncer where
  /-- The mass of the particle. -/
  mass : ℝ
  /-- The acceleration of gravity. -/
  gravity : ℝ
  /-- Planck's constant divided by `2π`. -/
  hbar : ℝ
  /-- The mass is positive. -/
  mass_pos : 0 < mass
  /-- Gravity points towards the mirror. -/
  gravity_pos : 0 < gravity
  /-- Planck's constant is positive. -/
  hbar_pos : 0 < hbar

namespace Bouncer

/-- A neutron near the surface of the Earth, in SI units: an example. -/
noncomputable def neutron : Bouncer where
  mass := 1.6749e-27
  gravity := 9.81
  hbar := 1.0546e-34
  mass_pos := by norm_num
  gravity_pos := by norm_num
  hbar_pos := by norm_num

variable (B : Bouncer)

/-- The potential `mgx` of the field of gravity. -/
def potential (x : ℝ) : ℝ := B.mass * B.gravity * x

/-- The **length** `ℓ = (ħ²/(2m²g))^{1/3}` of the problem. -/
noncomputable def length : ℝ := (B.hbar ^ 2 / (2 * B.mass ^ 2 * B.gravity)) ^ (1 / 3 : ℝ)

/-- A **bound state** of energy `E`: a stationary state that vanishes at the mirror and tends to
zero far above it. -/
structure IsBoundState (E : ℝ) (ψ φ : ℝ → ℂ) : Prop where
  /-- Schrödinger's equation. -/
  state : IsStationaryState B.mass B.hbar B.potential E ψ φ
  /-- The mirror is impenetrable. -/
  mirror : ψ 0 = 0
  /-- The wave function vanishes far above the mirror. -/
  decays : Tendsto ψ atTop (𝓝 0)

theorem length_pos : 0 < B.length := by
  have := B.mass_pos
  have := B.gravity_pos
  have := B.hbar_pos
  exact Real.rpow_pos_of_pos (by positivity) _

theorem length_pow_three : B.length ^ 3 = B.hbar ^ 2 / (2 * B.mass ^ 2 * B.gravity) := by
  have := B.mass_pos
  have := B.gravity_pos
  rw [length, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

/-- The unit of energy `mgℓ` is `(mg²ħ²/2)^{1/3}`. -/
theorem energyScale_eq :
    B.mass * B.gravity * B.length = (B.mass * B.gravity ^ 2 * B.hbar ^ 2 / 2) ^ (1 / 3 : ℝ) := by
  have hm := B.mass_pos
  have hg := B.gravity_pos
  have h0 : 0 ≤ B.mass * B.gravity * B.length :=
    (mul_pos (mul_pos hm hg) B.length_pos).le
  have e : (B.mass * B.gravity * B.length) ^ 3
      = B.mass * B.gravity ^ 2 * B.hbar ^ 2 / 2 := by
    rw [mul_pow, B.length_pow_three]
    field_simp
  rw [← e, ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

private theorem coefficient_eq (E x : ℝ) :
    waveCoefficient B.mass B.hbar B.potential E x
      = (x / B.length - E / (B.mass * B.gravity * B.length)) / B.length ^ 2 := by
  have hm := B.mass_pos.ne'
  have hg := B.gravity_pos.ne'
  have hħ := B.hbar_pos.ne'
  have hl := B.length_pos.ne'
  have e : (x / B.length - E / (B.mass * B.gravity * B.length)) / B.length ^ 2
      = (B.mass * B.gravity * x - E) / (B.mass * B.gravity * B.length ^ 3) := by
    field_simp
  rw [e, B.length_pow_three, waveCoefficient, potential]
  field_simp

/-- The function `Ai (x/ℓ - a)` is a stationary state of energy `a mgℓ`. -/
theorem isStationaryState_airy (a : ℝ) :
    IsStationaryState B.mass B.hbar B.potential (a * (B.mass * B.gravity * B.length))
      (fun x => (airy (x / B.length - a) : ℂ))
      fun x => ((airy' (x / B.length - a) / B.length : ℝ) : ℂ) := by
  have hl := B.length_pos.ne'
  have d : ∀ x : ℝ, HasDerivAt (fun x => x / B.length - a) (B.length)⁻¹ x := fun x => by
    simpa using ((hasDerivAt_id x).div_const B.length).sub_const a
  have d1 : ∀ x : ℝ, HasDerivAt (fun x => airy (x / B.length - a))
      (airy' (x / B.length - a) / B.length) x := fun x => by
    rw [div_eq_mul_inv]
    exact (hasDerivAt_airy _).comp x (d x)
  have d2 : ∀ x : ℝ, HasDerivAt (fun x => airy' (x / B.length - a) / B.length)
      ((x / B.length - a) / B.length ^ 2 * airy (x / B.length - a)) x := fun x => by
    refine (((hasDerivAt_airy' _).comp x (d x)).div_const B.length).congr_deriv ?_
    field_simp
  refine ⟨fun x => (d1 x).ofReal_comp, continuous_iff_continuousAt.2 fun x =>
    (d2 x).ofReal_comp.continuousAt, ∅, countable_empty, fun x _ => ?_⟩
  have h0 := (mul_pos (mul_pos B.mass_pos B.gravity_pos) B.length_pos).ne'
  rw [B.coefficient_eq, mul_div_cancel_right₀ _ h0, Complex.real_smul, ← Complex.ofReal_mul]
  exact (d2 x).ofReal_comp

variable {B}

/-- **The form of the bound states**: `ψ(x) = c Ai (x/ℓ - E/(mgℓ))`. -/
theorem IsBoundState.eq_airy {E : ℝ} {ψ φ : ℝ → ℂ} (h : B.IsBoundState E ψ φ) :
    ∃ c : ℂ, ψ = fun x => c * airy (x / B.length - E / (B.mass * B.gravity * B.length)) := by
  set ℓ := B.length with hℓ
  have hl : 0 < ℓ := B.length_pos
  set e := E / (B.mass * B.gravity * ℓ) with he
  set χ : ℝ → ℂ := fun t => ψ (ℓ * (t + e)) with hχ
  set ξ : ℝ → ℂ := fun t => ℓ • φ (ℓ * (t + e))
  have di : ∀ t : ℝ, HasDerivAt (fun t => ℓ * (t + e)) ℓ t := fun t => by
    simpa using ((hasDerivAt_id t).add_const e).const_mul ℓ
  have d2 : ∀ t : ℝ, HasDerivAt ξ (t • χ t) t := fun t => by
    have dφ := IsSecondOrderSolution.hasDerivAt_deriv h.state (continuous_waveCoefficient
      (continuous_const.mul continuous_id) B.mass B.hbar E) (ℓ * (t + e))
    refine ((dφ.scomp t (di t)).const_smul ℓ).congr_deriv ?_
    have c : waveCoefficient B.mass B.hbar B.potential E (ℓ * (t + e)) = t / ℓ ^ 2 := by
      rw [B.coefficient_eq, ← hℓ, ← he]
      congr 1
      field_simp
      ring
    have s : ℓ * (ℓ * (t / ℓ ^ 2)) = t := by
      field_simp
    rw [c, smul_smul, smul_smul, mul_assoc, s]
  have sol : IsSecondOrderSolution (fun t => t) χ ξ :=
    ⟨fun t => (h.state.hasDerivAt _).scomp t (di t),
      continuous_iff_continuousAt.2 fun t => (d2 t).continuousAt, ∅, countable_empty,
      fun t _ => d2 t⟩
  have lim : Tendsto χ atTop (𝓝 0) :=
    h.decays.comp (Tendsto.const_mul_atTop hl (tendsto_atTop_add_const_right _ e tendsto_id))
  refine ⟨((airy 0)⁻¹ : ℝ) * χ 0, funext fun x => ?_⟩
  have := congrFun (eq_airy_of_tendsto_zero sol lim).1 (x / ℓ - e)
  have ex : ℓ * (x / ℓ - e + e) = x := by
    rw [sub_add_cancel, mul_div_cancel₀ _ hl.ne']
  have e1 : χ (x / ℓ - e) = ψ x := by simp only [hχ, ex]
  rw [e1] at this
  rw [this, Complex.real_smul, Complex.real_smul]
  ring

variable (B)

/-- The energy `E_n = a_n (mg²ħ²/2)^{1/3}`. -/
noncomputable def energy (n : ℕ) : ℝ := airyZero n * (B.mass * B.gravity * B.length)

theorem energy_eq (n : ℕ) :
    B.energy n = airyZero n * (B.mass * B.gravity ^ 2 * B.hbar ^ 2 / 2) ^ (1 / 3 : ℝ) := by
  rw [energy, energyScale_eq]

/-- **The state of energy `E_n`** is `Ai (x/ℓ - a_n)`; it does not vanish. -/
theorem isBoundState_energy {n : ℕ} (hn : 1 ≤ n) :
    ∃ ψ φ, B.IsBoundState (B.energy n) ψ φ ∧ ψ ≠ 0 ∧
      ψ = fun x => (airy (x / B.length - airyZero n) : ℂ) := by
  have hl := B.length_pos
  refine ⟨_, _, ⟨B.isStationaryState_airy (airyZero n), ?_, ?_⟩, ?_, rfl⟩
  · rw [zero_div, zero_sub, airy_neg_airyZero hn, Complex.ofReal_zero]
  · have t : Tendsto (fun x => x / B.length - airyZero n) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_div_const hl)
    have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_airy_atTop.comp t)
    rwa [Complex.ofReal_zero] at this
  · intro h
    have := congrFun h (B.length * airyZero n)
    rw [mul_div_cancel_left₀ _ hl.ne', sub_self, Pi.zero_apply, Complex.ofReal_eq_zero] at this
    exact (airy_pos le_rfl).ne' this

/-- **The spectrum**: there is a bound state that does not vanish exactly for the energies
`E_n`, `n ≥ 1`. -/
theorem exists_isBoundState_iff (E : ℝ) :
    (∃ ψ φ, B.IsBoundState E ψ φ ∧ ψ ≠ 0) ↔ ∃ n : ℕ, 1 ≤ n ∧ E = B.energy n := by
  constructor
  · rintro ⟨ψ, φ, h, h0⟩
    obtain ⟨c, hc⟩ := h.eq_airy
    have u := (mul_pos (mul_pos B.mass_pos B.gravity_pos) B.length_pos).ne'
    have c0 : c ≠ 0 := fun e => h0 (by
      rw [hc, e]
      funext x
      rw [zero_mul, Pi.zero_apply])
    have m := h.mirror
    rw [hc] at m
    simp only [zero_div, zero_sub] at m
    have z := Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 m).resolve_left c0)
    obtain ⟨n, hn, e⟩ := (airy_eq_zero_iff _).1 z
    refine ⟨n, hn, ?_⟩
    rw [energy, ← neg_inj.1 e, div_mul_cancel₀ _ u]
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨ψ, φ, h, h0, -⟩ := B.isBoundState_energy hn
    exact ⟨ψ, φ, h, h0⟩

/-- The action `∫ p dx` between the mirror and the turning point `E/(mg)`. -/
noncomputable def action (E : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..E / (B.mass * B.gravity), √(2 * B.mass * (E - B.potential x))

/-- `∫ p dx = (2/3) √(2m) E^{3/2} / (mg)`. -/
theorem action_eq (E : ℝ) :
    B.action E = 2 / 3 * √(2 * B.mass) * E ^ (3 / 2 : ℝ) / (B.mass * B.gravity) := by
  have hm := B.mass_pos
  have hmg : 0 < B.mass * B.gravity := mul_pos hm B.gravity_pos
  have e : ∀ x : ℝ, √(2 * B.mass * (E - B.potential x))
      = √(2 * B.mass) * (E - B.mass * B.gravity * x) ^ (1 / 2 : ℝ) := fun x => by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (E - _)]
    rfl
  simp only [action, e]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_mul (fun u => u ^ (1 / 2 : ℝ)) hmg.ne',
    mul_div_cancel₀ _ hmg.ne', sub_self, mul_zero, sub_zero, integral_rpow (Or.inl (by norm_num))]
  norm_num
  ring

/-- **At the energy `E_n` the action is exactly `ħ ζ_n`**, `ζ_n = (2/3) a_n^{3/2}`. -/
theorem action_energy {n : ℕ} (hn : 1 ≤ n) :
    B.action (B.energy n) = B.hbar * airyZeta (airyZero n) := by
  have hm := B.mass_pos
  have hg := B.gravity_pos
  have hħ := B.hbar_pos
  have hl := B.length_pos
  have a0 := airyZero_pos hn
  have u : 0 < B.mass * B.gravity * B.length := mul_pos (mul_pos hm hg) hl
  have key : √(2 * B.mass) * (B.mass * B.gravity * B.length) ^ (3 / 2 : ℝ)
      = B.hbar * (B.mass * B.gravity) := by
    have e : (B.mass * B.gravity * B.length) ^ (3 / 2 : ℝ)
        = √((B.mass * B.gravity * B.length) ^ 3) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul u.le]
      norm_num
    have e2 : 2 * B.mass * (B.mass * B.gravity * B.length) ^ 3
        = (B.hbar * (B.mass * B.gravity)) ^ 2 := by
      rw [mul_pow, B.length_pow_three]
      field_simp
    rw [e, ← Real.sqrt_mul (by positivity), e2, Real.sqrt_sq (by positivity)]
  rw [energy, B.action_eq, Real.mul_rpow a0.le u.le, airyZeta,
    div_eq_iff (mul_pos hm hg).ne']
  linear_combination 2 / 3 * airyZero n ^ (3 / 2 : ℝ) * key

/-- **The quantization rule** `∫ p dx = π ħ (n - ¼) + o(1)`. -/
theorem tendsto_action_sub :
    Tendsto (fun n : ℕ => B.action (B.energy n) - π * B.hbar * (n - 1 / 4)) atTop (𝓝 0) := by
  have h := tendsto_airyZeta_airyZero.const_mul B.hbar
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [B.action_energy hn]
  ring

/-- The rule holds for every level with an error less than `πħ/4`. -/
theorem abs_action_sub_lt {n : ℕ} (hn : 1 ≤ n) :
    |B.action (B.energy n) - π * B.hbar * (n - 1 / 4)| < π * B.hbar / 4 := by
  have h := mul_lt_mul_of_pos_left (airyZero_spec hn).2.2 B.hbar_pos
  have e : B.action (B.energy n) - π * B.hbar * (n - 1 / 4)
      = B.hbar * (airyZeta (airyZero n) - (n - 1 / 4) * π) := by
    rw [B.action_energy hn]
    ring
  rw [e, abs_mul, abs_of_pos B.hbar_pos]
  exact h.trans_eq (by ring)

/-- **A neutron bouncing on a mirror**: the classical height `E₁/(mg)` of the ground state lies
between `13.3` and `13.95` micrometres. -/
theorem neutron_height :
    neutron.energy 1 / (neutron.mass * neutron.gravity) ∈ Ioo (13.3e-6 : ℝ) 13.95e-6 := by
  have hm := neutron.mass_pos
  have hg := neutron.gravity_pos
  have e : neutron.energy 1 / (neutron.mass * neutron.gravity)
      = airyZero 1 * neutron.length := by
    rw [energy]
    field_simp
  have l3 := neutron.length_pow_three
  have l1 : (5.86e-6 : ℝ) < neutron.length := by
    refine (pow_lt_pow_iff_left₀ (by norm_num) neutron.length_pos.le three_ne_zero).1 ?_
    rw [l3]
    norm_num [neutron]
  have l2 : neutron.length < 5.88e-6 := by
    refine (pow_lt_pow_iff_left₀ neutron.length_pos.le (by norm_num) three_ne_zero).1 ?_
    rw [l3]
    norm_num [neutron]
  obtain ⟨a1, a2⟩ := airyZero_one_mem
  rw [e]
  constructor
  · exact lt_trans (by norm_num) (mul_lt_mul'' a1 l1 (by norm_num) (by norm_num))
  · exact lt_trans (mul_lt_mul'' a2 l2 (by linarith) neutron.length_pos.le) (by norm_num)

end Bouncer

end PhysicsMath.QuantumMechanics.Semiclassics
