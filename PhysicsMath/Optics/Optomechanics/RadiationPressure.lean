module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Light that pushes a mirror

A closed cavity of length `L` holds `N` photons of one mode, with the energy `N ħ ω(L)`,
`ω(L) = π c n / L`. If `N` stays the same while the mirror moves slowly, the light pushes with the
force `-dE/dL = E/L`, and one photon with `ħ G`, `G = ω/L`. In a cavity that is driven by a laser
and loses light, the amplitude `α` of the mode (with `|α|²` photons) and the position `x` of the
mirror (positive if it makes the cavity longer) obey

`α' = (i (Δ + G x) - κ/2) α + E₀`, `m x'' = -m Ω² x - m Γ x' + ħ G |α|²`,

where `Δ` is the frequency of the laser minus that of the cavity, `κ` the rate at which the energy
of the cavity is lost and `E₀` the drive. The stationary states are given by one real equation for
the number of photons.

## Physical assumptions
Inputs: the energy `N ħ ω` of the mode and the constancy of `N` under slow changes of the length
(adiabatic invariance); the equations of motion above, which follow from the Hamiltonian
`ħ ω(x) a†a` to first order in `x`, with a drive and a loss of the cavity, for the mean fields
(no quantum noise), and a mirror that is one damped oscillator.

## Main definitions
- `Setup`: the parameters; `Setup.IsCavityMotion`: the equations of motion
- `Setup.staticField`: the field in a mirror that is at rest

## Main results
- `hasDerivAt_cavityEnergy`: **the force of the light is `E/L`**, that is `ħ G N`
- `Setup.isCavityMotion_const_iff`: the stationary states
- `Setup.stationary_iff_photonNumber`: they correspond to the solutions `I` of
  `I (κ²/4 + (Δ + K I)²) = E₀²` with `K = ħ G² / (m Ω²)`

## Not covered
Motions of the mirror that are not slow compared with the round trip of the light, other modes of
the cavity, noise (see `SidebandCooling.lean`, `QuantumLimit.lean`).

## References
- M. Aspelmeyer, T. J. Kippenberg, F. Marquardt, *Cavity optomechanics*, Rev. Mod. Phys. 86, 1391
  (2014)
-/

@[expose] public section

open Complex Set

namespace PhysicsMath.Optics.Optomechanics

/-- The energy `N ħ π c n / L` of `N` photons in the mode `n` of a cavity of length `L`. -/
noncomputable def cavityEnergy (N hbar c : ℝ) (n : ℕ) (L : ℝ) : ℝ :=
  N * (hbar * (Real.pi * c * n / L))

/-- **The force of the light on the mirror** at a constant number of photons: `-dE/dL = E/L`,
which is `ħ G N` with the change `G = ω/L` of the frequency per length. -/
theorem hasDerivAt_cavityEnergy (N hbar c : ℝ) (n : ℕ) {L : ℝ} (hL : L ≠ 0) :
    HasDerivAt (cavityEnergy N hbar c n) (-(cavityEnergy N hbar c n L / L)) L
      ∧ cavityEnergy N hbar c n L / L = hbar * (Real.pi * c * n / L / L) * N := by
  refine ⟨?_, by unfold cavityEnergy; ring⟩
  have h := (((hasDerivAt_inv hL).const_mul (Real.pi * c * n)).const_mul hbar).const_mul N
  refine h.congr_deriv ?_
  unfold cavityEnergy
  field_simp

/-- A driven cavity with a movable mirror. -/
structure Setup where
  /-- The mass `m` of the mirror. -/
  mass : ℝ
  /-- The frequency `Ω` of the mirror. -/
  freq : ℝ
  /-- The rate `Γ` of the damping of the mirror. -/
  damping : ℝ
  /-- The rate `κ` at which the energy of the cavity is lost. -/
  loss : ℝ
  /-- The frequency `Δ` of the laser minus that of the cavity; negative: red detuning. -/
  detuning : ℝ
  /-- The decrease `G` of the frequency of the cavity per displacement of the mirror. -/
  pull : ℝ
  /-- Planck's constant `ħ`. -/
  hbar : ℝ
  mass_pos : 0 < mass
  freq_pos : 0 < freq
  damping_nonneg : 0 ≤ damping
  loss_pos : 0 < loss
  pull_pos : 0 < pull
  hbar_pos : 0 < hbar

/-- The parameters can be chosen: a red detuned cavity with an undamped mirror, in units in which
the other constants are one. -/
example : Setup :=
  ⟨1, 1, 0, 1, -1, 1, 1, one_pos, one_pos, le_rfl, one_pos, one_pos, one_pos⟩

namespace Setup

variable (S : Setup) (E : ℝ)

/-- The rate of change of the amplitude of the light, `(i (Δ + G x) - κ/2) α + E₀`. -/
noncomputable def fieldRate (α : ℂ) (x : ℝ) : ℂ :=
  (I * (S.detuning + S.pull * x) - S.loss / 2) * α + E

/-- The acceleration of the mirror, `-Ω² x - Γ v + ħ G |α|² / m`. -/
noncomputable def mirrorAccel (α : ℂ) (x v : ℝ) : ℝ :=
  -(S.freq ^ 2 * x) - S.damping * v + S.hbar * S.pull * ‖α‖ ^ 2 / S.mass

/-- The **equations of motion** of light and mirror for times `t ≥ 0`, with the drive `E`. -/
structure IsCavityMotion (α : ℝ → ℂ) (x v : ℝ → ℝ) : Prop where
  /-- The equation of the light. -/
  field : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt α (S.fieldRate E (α t) (x t)) (Ici 0) t
  /-- The velocity of the mirror. -/
  position : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (v t) (Ici 0) t
  /-- Newton's equation of the mirror with the force of the light. -/
  newton : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt v (S.mirrorAccel (α t) (x t) (v t)) (Ici 0) t

/-- The amplitude `E₀ / (κ/2 - i (Δ + G x))` of the light for a mirror at rest at `x`. -/
noncomputable def staticField (x : ℝ) : ℂ :=
  E / (S.loss / 2 - I * (S.detuning + S.pull * x))

theorem staticDenom_ne_zero (y : ℝ) : (S.loss / 2 - I * y : ℂ) ≠ 0 := fun h => by
  have := congrArg re h
  simp only [sub_re, div_ofNat_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
    sub_self, sub_zero, zero_re] at this
  linarith [S.loss_pos]

/-- The function `κ²/4 + y²` of the effective detuning `y`, the inverse height of the resonance. -/
noncomputable def lorentzDenom (y : ℝ) : ℝ := S.loss ^ 2 / 4 + y ^ 2

theorem lorentzDenom_pos (y : ℝ) : 0 < S.lorentzDenom y := by
  have := S.loss_pos
  unfold lorentzDenom
  positivity

/-- The number of photons for a mirror at rest: `E₀² / (κ²/4 + (Δ + G x)²)`. -/
theorem norm_sq_staticField (x : ℝ) :
    ‖S.staticField E x‖ ^ 2 = E ^ 2 / S.lorentzDenom (S.detuning + S.pull * x) := by
  have h : normSq (S.loss / 2 - I * (S.detuning + S.pull * x) : ℂ)
      = S.lorentzDenom (S.detuning + S.pull * x) := by
    have e : (S.loss / 2 - I * (S.detuning + S.pull * x) : ℂ)
        = ((S.loss / 2 : ℝ) : ℂ) + ((-(S.detuning + S.pull * x) : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [e, normSq_add_mul_I, lorentzDenom]
    ring
  rw [← normSq_eq_norm_sq, staticField, normSq_div, h, normSq_ofReal, ← sq]

private theorem eq_zero_of_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c d : E}
    (h : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun _ => c) d (Ici 0) t) : d = 0 :=
  (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ (h 0 self_mem_Ici)
    (hasDerivWithinAt_const _ _ _)

/-- **The stationary states**: the light has the static amplitude and the force of the light holds
the spring. -/
theorem isCavityMotion_const_iff (α : ℂ) (x : ℝ) :
    S.IsCavityMotion E (fun _ => α) (fun _ => x) (fun _ => 0)
      ↔ α = S.staticField E x ∧ x = S.hbar * S.pull * ‖α‖ ^ 2 / (S.mass * S.freq ^ 2) := by
  have hm := S.mass_pos.ne'
  have hΩ := S.freq_pos.ne'
  have hfield : S.fieldRate E α x = 0 ↔ α = S.staticField E x := by
    rw [staticField, eq_div_iff (by simpa using S.staticDenom_ne_zero (S.detuning + S.pull * x))]
    unfold fieldRate
    constructor
    · intro h
      linear_combination -h
    · intro h
      linear_combination -h
  have hmirror : S.mirrorAccel α x 0 = 0
      ↔ x = S.hbar * S.pull * ‖α‖ ^ 2 / (S.mass * S.freq ^ 2) := by
    unfold mirrorAccel
    rw [eq_div_iff (mul_ne_zero hm (pow_ne_zero 2 hΩ)), mul_zero, sub_zero]
    have e : -(S.freq ^ 2 * x) + S.hbar * S.pull * ‖α‖ ^ 2 / S.mass
        = (S.hbar * S.pull * ‖α‖ ^ 2 - x * (S.mass * S.freq ^ 2)) / S.mass := by
      field_simp
      ring
    rw [e, div_eq_zero_iff, or_iff_left hm, sub_eq_zero, eq_comm]
  rw [← hfield, ← hmirror]
  constructor
  · intro h
    exact ⟨eq_zero_of_const h.field, eq_zero_of_const h.newton⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun t _ => (hasDerivWithinAt_const _ _ _).congr_deriv h1.symm,
      fun t _ => hasDerivWithinAt_const _ _ _,
      fun t _ => (hasDerivWithinAt_const _ _ _).congr_deriv h2.symm⟩

/-- The shift `K = ħ G² / (m Ω²)` of the frequency of the cavity per photon. -/
noncomputable def kerrShift : ℝ := S.hbar * S.pull ^ 2 / (S.mass * S.freq ^ 2)

theorem kerrShift_pos : 0 < S.kerrShift := by
  have := S.hbar_pos
  have := S.pull_pos
  have := S.mass_pos
  have := S.freq_pos
  unfold kerrShift
  positivity

/-- **The stationary numbers of photons** are the solutions of the cubic
`I (κ²/4 + (Δ + K I)²) = E₀²`; the mirror is then at `x = K I / G`. -/
theorem stationary_iff_photonNumber (I : ℝ) :
    (∃ α x, S.IsCavityMotion E (fun _ => α) (fun _ => x) (fun _ => 0) ∧ ‖α‖ ^ 2 = I)
      ↔ I * S.lorentzDenom (S.detuning + S.kerrShift * I) = E ^ 2 := by
  have hG := S.pull_pos.ne'
  have hx : ∀ J : ℝ, S.pull * (S.hbar * S.pull * J / (S.mass * S.freq ^ 2))
      = S.kerrShift * J := fun J => by
    unfold kerrShift
    ring
  constructor
  · rintro ⟨α, x, h, rfl⟩
    obtain ⟨h1, h2⟩ := (S.isCavityMotion_const_iff E α x).1 h
    have hn := S.norm_sq_staticField E x
    rw [← h1, h2, hx] at hn
    exact (eq_div_iff (S.lorentzDenom_pos _).ne').1 hn
  · intro h
    set x := S.hbar * S.pull * I / (S.mass * S.freq ^ 2) with hxdef
    have hn : ‖S.staticField E x‖ ^ 2 = I := by
      rw [norm_sq_staticField, hxdef, hx, ← h, mul_div_cancel_right₀ _ (S.lorentzDenom_pos _).ne']
    refine ⟨S.staticField E x, x, (S.isCavityMotion_const_iff E _ _).2 ⟨rfl, ?_⟩, hn⟩
    rw [hn]

end Setup

end PhysicsMath.Optics.Optomechanics
