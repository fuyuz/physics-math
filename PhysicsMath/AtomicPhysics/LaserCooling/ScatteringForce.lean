module

public import PhysicsMath.QuantumMechanics.MagneticResonance.Stationary

/-!
# The force of a light beam on an atom

An atom with two levels in a beam of light: the light has the wave number `k`, its frequency minus
that of the atom is the detuning `Δ` (in the frame of the atom), its strength is the Rabi frequency
`Ω`, and the excited level decays at the rate `Γ` by emitting a photon. Its Bloch vector obeys
Bloch's equations with `1/T₁ = Γ`, `1/T₂ = Γ/2` and the equilibrium value `w₀ = -1`, so it tends to
a stationary state whose excited population is

`(s/2) / (1 + s + 4Δ²/Γ²)`, with the saturation parameter `s = 2Ω²/Γ²`.

The atom emits photons at the rate `Γ` times this population, and in the stationary state it absorbs
as many. Each absorbed photon gives it the momentum `ħk`; the emitted photons give none on average.
So the mean force is `ħkΓ` times the excited population. It is always below `ħkΓ/2` and tends to
this value for a strong beam.

## Physical assumptions
- Spontaneous emission as the only relaxation, in the form of Bloch's equations
  (`MagneticResonance/Bloch.lean`), with the rotating wave approximation.
- Input: each absorption transfers `ħk`, the emissions transfer no momentum on average.
- The velocity of the atom is constant while the internal state relaxes (an approximation: the
  internal state is much faster than the motion).

## Main definitions
- `excitedPopulation`, `saturation`, `scatteringForce`

## Main results
- `excitedPopulation_eq`, `SolvesBloch.tendsto_excitedPopulation`
- `scatteringForce_lt`, `tendsto_scatteringForce`: the largest force is `ħkΓ/2`

## References
- T. W. Hänsch, A. L. Schawlow, *Cooling of gases by laser radiation*, Opt. Commun. **13**, 68
  (1975)
- D. J. Wineland, W. M. Itano, *Laser cooling of atoms*, Phys. Rev. A **20**, 1521 (1979)
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace PhysicsMath.AtomicPhysics.LaserCooling

open QuantumMechanics.MagneticResonance

/-- The **saturation parameter** `s = 2Ω²/Γ²` of a beam on resonance. -/
noncomputable def saturation (Γ Ω : ℝ) : ℝ :=
  2 * Ω ^ 2 / Γ ^ 2

theorem saturation_nonneg (Γ Ω : ℝ) : 0 ≤ saturation Γ Ω := by
  unfold saturation
  positivity

/-- The population `(1 + w)/2` of the excited level in the stationary state of Bloch's equations
with spontaneous emission at the rate `Γ`. -/
noncomputable def excitedPopulation (Γ Δ Ω : ℝ) : ℝ :=
  (1 + (stationaryBloch Δ Ω Γ⁻¹ (2 / Γ) (-1)).w) / 2

variable {ħ k Γ Δ Ω : ℝ}

/-- The stationary excited population is `(s/2)/(1 + s + 4Δ²/Γ²)`. -/
theorem excitedPopulation_eq (hΓ : 0 < Γ) :
    excitedPopulation Γ Δ Ω
      = saturation Γ Ω / 2 / (1 + saturation Γ Ω + 4 * Δ ^ 2 / Γ ^ 2) := by
  have h0 := hΓ.ne'
  have hD : 0 < Γ ^ 2 + Δ ^ 2 * 4 + Ω ^ 2 * 2 := by positivity
  have hD' : 0 < Γ ^ 2 + Ω ^ 2 * 2 + 4 * Δ ^ 2 := by positivity
  have e : saturationDenominator Δ Ω Γ⁻¹ (2 / Γ)
      = (Γ ^ 2 + Δ ^ 2 * 4 + Ω ^ 2 * 2) / Γ ^ 2 := by
    unfold saturationDenominator
    field_simp
    ring
  unfold excitedPopulation saturation
  simp only [stationaryBloch]
  rw [e]
  field_simp
  ring

/-- **Every solution of Bloch's equations** tends to this population of the excited level. -/
theorem _root_.PhysicsMath.QuantumMechanics.MagneticResonance.SolvesBloch.tendsto_excitedPopulation
    {m : ℝ → Magnetization} (h : SolvesBloch Δ Ω Γ⁻¹ (2 / Γ) (-1) m (Ici 0)) (hΓ : 0 < Γ) :
    Tendsto (fun t => (1 + (m t).w) / 2) atTop (𝓝 (excitedPopulation Γ Δ Ω)) :=
  ((h.tendsto_stationaryBloch (inv_pos.2 hΓ) (div_pos two_pos hΓ)).2.2.const_add 1).div_const 2

theorem excitedPopulation_nonneg (hΓ : 0 < Γ) : 0 ≤ excitedPopulation Γ Δ Ω := by
  have := saturation_nonneg Γ Ω
  rw [excitedPopulation_eq hΓ]
  positivity

/-- A beam can never put more than half of the atoms into the excited level. -/
theorem excitedPopulation_lt_half (hΓ : 0 < Γ) : excitedPopulation Γ Δ Ω < 1 / 2 := by
  have h := saturation_nonneg Γ Ω
  have h' : 0 ≤ 4 * Δ ^ 2 / Γ ^ 2 := by positivity
  rw [excitedPopulation_eq hΓ, div_lt_iff₀ (by linarith)]
  linarith

/-- The mean force of the beam: the momentum `ħk` times the rate `Γ ρ_ee` of the scattered
photons. -/
noncomputable def scatteringForce (ħ k Γ Δ Ω : ℝ) : ℝ :=
  ħ * k * Γ * excitedPopulation Γ Δ Ω

/-- The force is always below `ħkΓ/2`. -/
theorem scatteringForce_lt (hħ : 0 < ħ) (hk : 0 < k) (hΓ : 0 < Γ) :
    scatteringForce ħ k Γ Δ Ω < ħ * k * Γ / 2 := by
  have h := mul_lt_mul_of_pos_left (excitedPopulation_lt_half (Δ := Δ) (Ω := Ω) hΓ)
    (mul_pos (mul_pos hħ hk) hΓ)
  unfold scatteringForce
  linarith

/-- For a strong beam the force tends to `ħkΓ/2`. -/
theorem tendsto_scatteringForce (hΓ : 0 < Γ) :
    Tendsto (scatteringForce ħ k Γ Δ) atTop (𝓝 (ħ * k * Γ / 2)) := by
  set c := 1 + 4 * Δ ^ 2 / Γ ^ 2 with hc
  have hc0 : 0 < c := by positivity
  have hs : Tendsto (saturation Γ) atTop atTop := by
    have h := (tendsto_pow_atTop (α := ℝ) two_ne_zero).const_mul_atTop
      (show (0 : ℝ) < 2 / Γ ^ 2 by positivity)
    refine h.congr fun Ω => ?_
    unfold saturation
    ring
  have h0 : Tendsto (fun Ω => c / (c + saturation Γ Ω)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ c hs)
  have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul (ħ * k * Γ / 2)
  rw [sub_zero, mul_one] at h1
  refine h1.congr fun Ω => ?_
  have h2 := saturation_nonneg Γ Ω
  have h3 : c + saturation Γ Ω ≠ 0 := by positivity
  have h4 : 1 + saturation Γ Ω + 4 * Δ ^ 2 / Γ ^ 2 = c + saturation Γ Ω := by
    rw [hc]
    ring
  unfold scatteringForce
  rw [excitedPopulation_eq hΓ, h4]
  field_simp
  ring

end PhysicsMath.AtomicPhysics.LaserCooling
