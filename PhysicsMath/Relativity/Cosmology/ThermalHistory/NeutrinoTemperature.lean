module

public import PhysicsMath.Mathematics.FermiBose
public import PhysicsMath.StatisticalMechanics.IdealGases.BlackBody
public import PhysicsMath.StatisticalMechanics.IdealGases.Fermions

/-!
# The neutrino background is colder than the light

A relativistic gas of fermions has `7/8` of the energy and entropy of a gas of bosons with the same
number of spin states at the same temperature. Before electrons and positrons annihilate, light,
electrons and positrons form a gas with `2 + 4 · 7/8 = 11/2` effective states; afterwards there is
only light. The neutrinos have decoupled before and expand freely, so `T_ν a` stays constant. If the
entropy of the other particles in a comoving volume is conserved, then
`T_ν/T_γ = (4/11)^(1/3) ≈ 0.7138`.

Units with `k_B = 1`. All particles are treated as massless with vanishing chemical potential:
electrons and positrons are so at temperatures far above their rest energy.

## Physical assumptions
- Equilibrium statistical mechanics: the mean occupation of a mode is that of Bose or Fermi.
- The fundamental relation of thermodynamics (`IsFundamentalRelation`).

## Inputs
All particles are massless gases; `hadiabatic` in `neutrino_temperature_ratio`, that light,
electrons and positrons keep their entropy in a comoving volume through the annihilation; and that
the neutrinos have decoupled before, with the temperature of the other particles, and keep `T_ν a`
constant (see `fermiOccupation_redshift`).

`hadiabatic` is what the continuity equation gives if the gas stays in equilibrium during the
annihilation: then `s a³` is constant, `s = P'(T)` (`ThermalHistory/Adiabatic.lean`, which also
derives the continuity equation from the Friedmann equations).

## Main definitions
- `bosonEnergyDensity`, `fermionEnergyDensity`, `relativisticEntropyDensity`
- `plasmaEntropyDensity`, `photonEntropyDensity`

## Main results
- `fermionEnergyDensity_eq`: `7/8` of the bosons
- `entropy_eq_relativisticEntropyDensity`: `s = 4 ρ/(3 T)`
- `neutrino_temperature_ratio`: `T_ν/T_γ = (4/11)^(1/3)`
- `neutrino_temperature_ratio_bounds`

## References
- R. A. Alpher, J. W. Follin, R. C. Herman, *Physical Conditions in the Initial Stages of the
  Expanding Universe*, Phys. Rev. 92, 1347 (1953)
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, §63
-/

@[expose] public section

open Real MeasureTheory Set PhysicsMath.Mathematics PhysicsMath.Thermodynamics.StateFunctions
  PhysicsMath.StatisticalMechanics.IdealGases

namespace PhysicsMath.Relativity.Cosmology

variable {ħ c T : ℝ} {g : ℝ}

/-- The energy density of a gas of massless **bosons** with `g` spin states. There are
`g ω²/(2π² c³)` modes per volume and frequency, half of `photonModeDensity` for each state. -/
noncomputable def bosonEnergyDensity (g ħ c T : ℝ) : ℝ :=
  ∫ ω in Ioi 0, g / 2 * spectralEnergyDensity ħ c T⁻¹ ω

/-- The energy density of a gas of massless **fermions** with `g` spin states and vanishing chemical
potential: each mode of energy `ħω` is occupied with the Fermi–Dirac probability. -/
noncomputable def fermionEnergyDensity (g ħ c T : ℝ) : ℝ :=
  ∫ ω in Ioi 0, g / 2 * (photonModeDensity c ω * (ħ * ω * fermiOccupation (ħ * ·) T⁻¹ 0 ω))

/-- Bosons with two spin states have the energy density of black-body radiation. -/
theorem bosonEnergyDensity_eq (hħ : 0 < ħ) (hT : 0 < T) :
    bosonEnergyDensity g ħ c T = g / 2 * (radiationConstant ħ c * T ^ 4) := by
  rw [bosonEnergyDensity, integral_const_mul, ← radiationEnergyDensity,
    radiationEnergyDensity_eq hħ c (inv_pos.2 hT), inv_inv]

/-- **Fermions have `7/8` of the energy of bosons**. -/
theorem fermionEnergyDensity_eq (hħ : 0 < ħ) (hT : 0 < T) :
    fermionEnergyDensity g ħ c T = 7 / 8 * bosonEnergyDensity g ħ c T := by
  have hb : 0 < T⁻¹ * ħ := mul_pos (inv_pos.2 hT) hħ
  have h : ∀ ω : ℝ, g / 2 * (photonModeDensity c ω * (ħ * ω * fermiOccupation (ħ * ·) T⁻¹ 0 ω))
      = g / 2 * ħ / (π ^ 2 * c ^ 3 * (T⁻¹ * ħ) ^ 3)
        * ((T⁻¹ * ħ * ω) ^ 3 * fermi (T⁻¹ * ħ * ω)) := fun ω => by
    have := hħ.ne'
    have := hT.ne'
    rw [photonModeDensity, fermiOccupation, fermi, sub_zero, one_div, ← mul_assoc T⁻¹]
    field_simp
  rw [fermionEnergyDensity, bosonEnergyDensity_eq hħ hT]
  simp only [h]
  rw [integral_const_mul, integral_comp_mul_left_Ioi (fun x => x ^ 3 * fermi x) 0 hb, mul_zero,
    integral_cube_mul_fermi, radiationConstant, smul_eq_mul]
  have := hħ.ne'
  have := hT.ne'
  field_simp
  ring

/-! ### Entropy -/

/-- The entropy density `4 ρ/(3 T)` of a gas with the energy density `ρ` and the pressure `ρ/3`. -/
noncomputable def relativisticEntropyDensity (ρ T : ℝ) : ℝ := 4 * ρ / (3 * T)

/-- **The entropy of a relativistic gas**: a system with `U = w a T⁴ V` and `p = U/(3V)`, with a
constant `w a`, has the entropy density `4 ρ/(3T)`, up to a constant. -/
theorem entropy_eq_relativisticEntropyDensity {Θ p V S U : ℝ × ℝ → ℝ} {b : ℝ}
    (h : IsFundamentalRelation positiveQuadrant Θ p V S U)
    (hΘ : EqOn Θ Prod.fst positiveQuadrant) (hV : EqOn V Prod.snd positiveQuadrant)
    (hU : EqOn U (fun x => b * x.1 ^ 4 * x.2) positiveQuadrant)
    (hp : EqOn p (fun x => b * x.1 ^ 4 / 3) positiveQuadrant) :
    ∃ s₀ : ℝ, ∀ x ∈ positiveQuadrant,
      S x = relativisticEntropyDensity (b * x.1 ^ 4) x.1 * x.2 + s₀ := by
  obtain ⟨a, s₀, hu, hS⟩ := stefanBoltzmann (u := fun t => b * t ^ 4) h hΘ hV hU hp
  have hab : a = b := by simpa using (hu 1 one_pos).symm
  refine ⟨s₀, fun x hx => ?_⟩
  have h1 : x.1 ≠ 0 := ne_of_gt hx.1
  rw [hS x hx, hab, relativisticEntropyDensity]
  field_simp

/-- The entropy density of light, electrons and positrons: two states of the photon, and two spin
states each of electron and positron. -/
noncomputable def plasmaEntropyDensity (ħ c T : ℝ) : ℝ :=
  relativisticEntropyDensity (bosonEnergyDensity 2 ħ c T + fermionEnergyDensity 4 ħ c T) T

/-- The entropy density of light alone. -/
noncomputable def photonEntropyDensity (ħ c T : ℝ) : ℝ :=
  relativisticEntropyDensity (bosonEnergyDensity 2 ħ c T) T

/-- Freely streaming particles keep a Fermi distribution with a redshifted temperature: the
occupation of the frequency `ω r` at the temperature `T r` is that of `ω` at `T`. -/
theorem fermiOccupation_redshift (ħ T ω : ℝ) {r : ℝ} (hr : r ≠ 0) :
    fermiOccupation (ħ * ·) (T * r)⁻¹ 0 (ω * r) = fermiOccupation (ħ * ·) T⁻¹ 0 ω := by
  have e : (T * r)⁻¹ * (ħ * (ω * r) - 0) = T⁻¹ * (ħ * ω - 0) := by
    rw [sub_zero, sub_zero, mul_inv, show ħ * (ω * r) = r * (ħ * ω) by ring, mul_assoc,
      inv_mul_cancel_left₀ hr]
  rw [fermiOccupation, fermiOccupation, e]

/-- **The temperature of the neutrino background**: let light, electrons and positrons at the
temperature `T₁` and the scale factor `a₁` turn into light at `T₂` and `a₂` with the same entropy in
the comoving volume, and let the neutrinos, which had the temperature `T₁` at `a₁`, keep `T a`
constant. Then `T_ν/T_γ = (4/11)^(1/3)`. -/
theorem neutrino_temperature_ratio {T₁ T₂ a₁ a₂ Tν : ℝ} (hħ : 0 < ħ) (hc : 0 < c) (hT₁ : 0 < T₁)
    (hT₂ : 0 < T₂) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hadiabatic : plasmaEntropyDensity ħ c T₁ * a₁ ^ 3 = photonEntropyDensity ħ c T₂ * a₂ ^ 3)
    (hν : Tν * a₂ = T₁ * a₁) : Tν / T₂ = (4 / 11 : ℝ) ^ (1 / 3 : ℝ) := by
  have ha : 0 < radiationConstant ħ c := by
    unfold radiationConstant
    positivity
  rw [plasmaEntropyDensity, photonEntropyDensity, fermionEnergyDensity_eq hħ hT₁,
    bosonEnergyDensity_eq hħ hT₁, bosonEnergyDensity_eq hħ hT₁, bosonEnergyDensity_eq hħ hT₂,
    relativisticEntropyDensity, relativisticEntropyDensity] at hadiabatic
  have h1 : 11 / 4 * (T₁ * a₁) ^ 3 = (T₂ * a₂) ^ 3 := by
    have := hT₁.ne'
    have := hT₂.ne'
    refine mul_left_cancel₀ (mul_pos (by norm_num : (0 : ℝ) < 4 / 3) ha).ne' ?_
    field_simp at hadiabatic ⊢
    linear_combination (1 / 4 : ℝ) * hadiabatic
  have h2 : (Tν / T₂) ^ 3 = 4 / 11 := by
    rw [← hν, mul_pow, mul_pow] at h1
    have := hT₂.ne'
    rw [div_pow, div_eq_iff (pow_ne_zero 3 hT₂.ne')]
    have h3 := mul_right_cancel₀ (pow_ne_zero 3 ha₂.ne')
      (show (11 / 4 * Tν ^ 3) * a₂ ^ 3 = T₂ ^ 3 * a₂ ^ 3 by rw [← h1]; ring)
    linear_combination (4 / 11 : ℝ) * h3
  have h0 : 0 ≤ Tν / T₂ := by
    have : 0 < Tν := pos_of_mul_pos_left (hν ▸ mul_pos hT₁ ha₁) ha₂.le
    positivity
  rw [← h2, ← rpow_natCast (Tν / T₂) 3, ← rpow_mul h0]
  norm_num

/-- `(4/11)^(1/3) ≈ 0.7138`. -/
theorem neutrino_temperature_ratio_bounds :
    7137 / 10000 < (4 / 11 : ℝ) ^ (1 / 3 : ℝ) ∧ (4 / 11 : ℝ) ^ (1 / 3 : ℝ) < 7138 / 10000 := by
  have h0 : (0 : ℝ) ≤ (4 / 11 : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have h3 : ((4 / 11 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 4 / 11 := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num)]
    norm_num
  constructor
  · refine (pow_lt_pow_iff_left₀ (by norm_num) h0 three_ne_zero).1 ?_
    rw [h3]
    norm_num
  · refine (pow_lt_pow_iff_left₀ h0 (by norm_num) three_ne_zero).1 ?_
    rw [h3]
    norm_num

end PhysicsMath.Relativity.Cosmology
