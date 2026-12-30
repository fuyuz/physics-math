module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The speed of sound in a gas

`c² = P'(ρ₀)` (`Linearization.lean`). In a perfect gas `p = ρT/m` (`T` in units of energy, `m` the
mass of a molecule). If the compressions happen at constant entropy, `p ∝ ρ^γ` and `c² = γT/m`
(Laplace); at constant temperature `c² = T/m` (Newton). Newton's value for air is too small by
about 15 %.

## Physical assumptions
- The equation of state of the gas at constant entropy, `p = p₀ (ρ/ρ₀)^γ`, with a constant ratio
  `γ` of the heat capacities, or at constant temperature, `p = ρT/m`. Which of the two describes a
  sound wave is an input: the constant entropy is right for slow oscillations, where no heat flows
  from the compressed to the expanded parts (`Absorption.lean`).

## Main definitions
- `adiabaticPressure`, `isothermalPressure`, `soundSpeed γ R T M = √(γRT/M)`

## Main results
- `deriv_adiabaticPressure_gas`: `P'(ρ₀) = γT/m`
- `deriv_isothermalPressure`: `P'(ρ₀) = T/m`
- `soundSpeed_eq_sqrt_mul`: the two speeds differ by the factor `√γ`
- `soundSpeed_air`, `soundSpeed_air_isothermal`, `newton_deficit`

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §64
-/

@[expose] public section

namespace PhysicsMath.FluidDynamics.Sound

/-- The pressure of a gas at constant entropy, `p₀ (ρ/ρ₀)^γ`. -/
noncomputable def adiabaticPressure (p₀ ρ₀ γ ρ : ℝ) : ℝ := p₀ * (ρ / ρ₀) ^ γ

/-- The pressure `ρT/m` of a perfect gas at the temperature `T`. -/
noncomputable def isothermalPressure (T m ρ : ℝ) : ℝ := ρ * T / m

/-- The speed `√(γRT/M)` of sound in a gas with the molar mass `M` and the molar gas constant
`R`. With `γ = 1` it is Newton's value. -/
noncomputable def soundSpeed (γ R T M : ℝ) : ℝ := Real.sqrt (γ * R * T / M)

/-- `P'(ρ₀) = γp₀/ρ₀` for the pressure at constant entropy. -/
theorem hasDerivAt_adiabaticPressure {ρ₀ : ℝ} (hρ : ρ₀ ≠ 0) (p₀ γ : ℝ) :
    HasDerivAt (adiabaticPressure p₀ ρ₀ γ) (γ * p₀ / ρ₀) ρ₀ := by
  have h := (((hasDerivAt_id' ρ₀).div_const ρ₀).rpow_const (p := γ)
    (Or.inl (by rw [div_self hρ]; exact one_ne_zero))).const_mul p₀
  refine h.congr_deriv ?_
  rw [div_self hρ, Real.one_rpow]
  ring

/-- **Laplace's speed of sound**: for a perfect gas, `p₀ = ρ₀T/m`, at constant entropy,
`P'(ρ₀) = γT/m`. -/
theorem deriv_adiabaticPressure_gas {ρ₀ : ℝ} (hρ : ρ₀ ≠ 0) (T m γ : ℝ) :
    deriv (adiabaticPressure (isothermalPressure T m ρ₀) ρ₀ γ) ρ₀ = γ * T / m := by
  rw [(hasDerivAt_adiabaticPressure hρ _ _).deriv, isothermalPressure]
  field_simp

/-- **Newton's speed of sound**: at constant temperature `P'(ρ₀) = T/m`. -/
theorem deriv_isothermalPressure (T m ρ₀ : ℝ) : deriv (isothermalPressure T m) ρ₀ = T / m := by
  have h : HasDerivAt (isothermalPressure T m) (1 * T / m) ρ₀ :=
    ((hasDerivAt_id' ρ₀).mul_const T).div_const m
  rw [h.deriv, one_mul]

/-- The speed at constant entropy is `√γ` times Newton's. -/
theorem soundSpeed_eq_sqrt_mul {γ : ℝ} (hγ : 0 ≤ γ) (R T M : ℝ) :
    soundSpeed γ R T M = Real.sqrt γ * soundSpeed 1 R T M := by
  rw [soundSpeed, soundSpeed, ← Real.sqrt_mul hγ, one_mul, ← mul_div_assoc, ← mul_assoc]

/-- **Sound in air** (`γ = 7/5`, `28.96 g/mol`) at `293.15 K`: between 343 and 344 m/s. -/
theorem soundSpeed_air :
    soundSpeed (7 / 5) 8.314462618 293.15 0.02896 ∈ Set.Ioo (343 : ℝ) 344 := by
  rw [soundSpeed]
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- **Newton's value for air** is 290 m/s. -/
theorem soundSpeed_air_isothermal :
    soundSpeed 1 8.314462618 293.15 0.02896 ∈ Set.Ioo (290 : ℝ) 291 := by
  rw [soundSpeed]
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- Newton's value for air is too small by 15 to 16 % of the right one. -/
theorem newton_deficit :
    let c := soundSpeed (7 / 5) 8.314462618 293.15 0.02896
    let cN := soundSpeed 1 8.314462618 293.15 0.02896
    (c - cN) / c ∈ Set.Ioo (0.15 : ℝ) 0.16 := by
  intro c cN
  have h : c = Real.sqrt (7 / 5) * cN := soundSpeed_eq_sqrt_mul (by norm_num) _ _ _
  have h1 : (1.1832 : ℝ) < Real.sqrt (7 / 5) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h2 : Real.sqrt (7 / 5) < 1.1833 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hN : 0 < cN := lt_trans (by norm_num) soundSpeed_air_isothermal.1
  have hs : 0 < Real.sqrt (7 / 5) := lt_trans (by norm_num) h1
  have e : (c - cN) / c = 1 - (Real.sqrt (7 / 5))⁻¹ := by
    rw [h]
    field_simp
  have h3 : (Real.sqrt (7 / 5))⁻¹ < 0.85 :=
    (inv_lt_comm₀ hs (by norm_num)).2 (lt_trans (by norm_num) h1)
  have h4 : (0.84 : ℝ) < (Real.sqrt (7 / 5))⁻¹ :=
    (lt_inv_comm₀ (by norm_num) hs).2 (h2.trans (by norm_num))
  rw [e]
  constructor <;> linarith

end PhysicsMath.FluidDynamics.Sound
