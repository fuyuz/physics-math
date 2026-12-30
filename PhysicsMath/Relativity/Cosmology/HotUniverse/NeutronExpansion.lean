module

public import PhysicsMath.Relativity.Cosmology.HubbleRate
public import PhysicsMath.Relativity.Cosmology.ThermalHistory.NeutrinoTemperature

/-!
# The expansion while neutrons and protons stop to turn into each other

In a flat universe filled with radiation of `g_*` effective spin states at the temperature `Q/y`,
Friedmann's equation gives `H = H₁/y²` with `H₁ = √(8πG ρ(Q)/3)`. So the parameter of the neutron
fraction (`NeutronFraction.lean`) is `b = 255/(τ_n H₁)`. Units with `c = 1` and `k_B = 1`.

## Physical assumptions
- Einstein's equation, through the Friedmann equations (`Friedmann.lean`).

## Inputs
Flat space without cosmological constant; the energy density of radiation with `g_*` effective spin
states (`bosonEnergyDensity`, fermions counted with `7/8`); the rate
`(255/(τ_n y⁵))(12 + 6y + y²)` of Bernstein, Brown and Feinberg.

## Main definitions
- `hubbleAtThreshold`: `H₁`
- `neutronParameter`: `b = 255/(τ_n H₁)`

## Main results
- `hubbleRate_eq_hubbleAtThreshold_div`: `H = H₁/y²`
- `hubbleAtThreshold_sq`

## References
- J. Bernstein, L. S. Brown, G. Feinberg, *Cosmological helium production simplified*, Rev. Mod.
  Phys. 61, 25 (1989)
-/

@[expose] public section

open Real PhysicsMath.StatisticalMechanics.IdealGases

namespace PhysicsMath.Relativity.Cosmology

variable {G ħ g Q y t : ℝ} {a : ScaleFactor} {ε p : ℝ → ℝ}

/-- The Hubble rate `H₁ = √(8πG ρ/3)` of a flat universe filled with radiation at the temperature
`Q`. -/
noncomputable def hubbleAtThreshold (G ħ g Q : ℝ) : ℝ :=
  √(8 * π * G / 3 * bosonEnergyDensity g ħ 1 Q)

/-- The parameter `b = 255/(τ_n H₁)` of the neutron fraction. -/
noncomputable def neutronParameter (τ H₁ : ℝ) : ℝ := 255 / (τ * H₁)

/-- `H₁² = 8π³ G g Q⁴/(90 ħ³)`. -/
theorem hubbleAtThreshold_sq (hG : 0 ≤ G) (hħ : 0 < ħ) (hg : 0 ≤ g) (hQ : 0 < Q) :
    hubbleAtThreshold G ħ g Q ^ 2 = 8 * π ^ 3 * G * g * Q ^ 4 / (90 * ħ ^ 3) := by
  have e : 8 * π * G / 3 * bosonEnergyDensity g ħ 1 Q
      = 8 * π ^ 3 * G * g * Q ^ 4 / (90 * ħ ^ 3) := by
    rw [bosonEnergyDensity_eq hħ hQ, radiationConstant]
    ring
  rw [hubbleAtThreshold, e, sq_sqrt (by positivity)]

/-- **`H = H₁/y²`**: at the temperature `Q/y` an expanding flat universe filled with radiation has
this Hubble rate. -/
theorem hubbleRate_eq_hubbleAtThreshold_div (h : FriedmannEquations a 0 0 (8 * π * G) ε p t)
    (hħ : 0 < ħ) (hQ : 0 < Q) (hy : 0 < y) (hε : ε t = bosonEnergyDensity g ħ 1 (Q / y))
    (hH : 0 ≤ hubbleRate a t) : hubbleRate a t = hubbleAtThreshold G ħ g Q / y ^ 2 := by
  have h1 := h.first_hubbleRate
  rw [mul_zero, zero_div, add_zero, sub_zero, hε,
    bosonEnergyDensity_eq hħ (div_pos hQ hy)] at h1
  have e : 8 * π * G / 3 * bosonEnergyDensity g ħ 1 Q = (hubbleRate a t * y ^ 2) ^ 2 := by
    have h2 : g / 2 * (radiationConstant ħ 1 * Q ^ 4)
        = g / 2 * (radiationConstant ħ 1 * (Q / y) ^ 4) * y ^ 4 := by
      field_simp
    rw [bosonEnergyDensity_eq hħ hQ, h2]
    linear_combination -(y ^ 4 / 3) * h1
  rw [hubbleAtThreshold, e, sqrt_sq (mul_nonneg hH (sq_nonneg y))]
  field_simp

end PhysicsMath.Relativity.Cosmology
