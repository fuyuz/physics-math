module

public import PhysicsMath.Astrophysics.StellarStructure.Basic

/-!
# The virial theorem for a star

Multiplying `P' = -G m ρ/r²` by `4π r³` and integrating by parts gives

`3 ∫₀^R P 4π r² dr = ∫₀^R (G m/r) ρ 4π r² dr`,

that is `3 ∫ P dV = -W` with the gravitational energy `W = -∫ G m dm/r`. If the energy density of
the thermal motion is `u = k P` with a constant `k`, the total energy is `E = (1 - k/3) W`.

- For a monatomic ideal gas, `k = 3/2`: `E = -U = W/2`, with the thermal energy `U`. A star that
  loses energy gains thermal energy: its heat capacity is negative.
- For radiation or ultrarelativistic particles, `k = 3`: `E = 0`, the edge of stability.

## Physical assumptions
- Hydrostatic equilibrium, `Star.IsInEquilibrium` (see `Hydrostatics.lean`).

## Inputs
The relation `u = k P` between the energy density of the thermal motion and the pressure. It is
built into `Star.thermalEnergy`.

## Main results
- `Star.virial`: `3 ∫ P dV = -W`
- `Star.totalEnergy_eq`: `E = (1 - k/3) W`
- `Star.totalEnergy_monatomic`, `Star.totalEnergy_radiation`

## Not covered
Stability, which needs the dynamics of the star.

## References
- S. Chandrasekhar, *An Introduction to the Study of Stellar Structure*, ch. II
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace PhysicsMath.Astrophysics.StellarStructure

namespace Star

variable (s : Star) {G k : ℝ}

/-- The gravitational energy `W = -∫₀^R (G m/r) ρ 4π r² dr`. -/
noncomputable def gravitationalEnergy (G : ℝ) : ℝ :=
  -∫ r in (0 : ℝ)..s.R, G * s.mass r / r * (4 * π * r ^ 2 * s.density r)

/-- The thermal energy `U = ∫ u dV` for the energy density `u = k P`. -/
noncomputable def thermalEnergy (k : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..s.R, k * s.pressure r * (4 * π * r ^ 2)

/-- The total energy `E = U + W`. -/
noncomputable def totalEnergy (G k : ℝ) : ℝ := s.thermalEnergy k + s.gravitationalEnergy G

/-- **The virial theorem**: `3 ∫ P dV = -W`. -/
theorem virial (h : s.IsInEquilibrium G) :
    3 * ∫ r in (0 : ℝ)..s.R, s.pressure r * (4 * π * r ^ 2) = -s.gravitationalEnergy G := by
  have hR := s.R_pos.le
  have hP : IntervalIntegrable (fun r => s.pressure r * (4 * π * r ^ 2)) volume 0 s.R := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hR]
    exact s.continuousOn_pressure.mul (by fun_prop)
  have hW : IntervalIntegrable (fun r => 4 * π * r * (G * s.mass r * s.density r)) volume
      0 s.R := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hR]
    exact (by fun_prop : Continuous fun r : ℝ => 4 * π * r).continuousOn.mul
      ((continuousOn_const.mul s.continuousOn_mass).mul s.continuousOn_density)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
    (f := fun r => 4 * π * r ^ 3 * s.pressure r)
    (f' := fun r => 3 * (s.pressure r * (4 * π * r ^ 2))
      - 4 * π * r * (G * s.mass r * s.density r))
    ((by fun_prop : Continuous fun r : ℝ => 4 * π * r ^ 3).continuousOn.mul
      s.continuousOn_pressure)
    (fun r hr => by
      have hr0 : r ≠ 0 := hr.1.ne'
      refine (((hasDerivAt_pow 3 r).const_mul (4 * π)).mul (h r hr)).congr_deriv ?_
      push_cast
      field_simp
      ring)
    ((hP.const_mul 3).sub hW)
  rw [intervalIntegral.integral_sub (hP.const_mul 3) hW, intervalIntegral.integral_const_mul,
    s.pressure_surface] at hftc
  have e : ∫ r in (0 : ℝ)..s.R, G * s.mass r / r * (4 * π * r ^ 2 * s.density r)
      = ∫ r in (0 : ℝ)..s.R, 4 * π * r * (G * s.mass r * s.density r) := by
    refine intervalIntegral.integral_congr fun r _ => ?_
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · field_simp
  rw [gravitationalEnergy, neg_neg, e]
  linear_combination hftc

theorem thermalEnergy_eq (h : s.IsInEquilibrium G) (k : ℝ) :
    s.thermalEnergy k = -(k / 3) * s.gravitationalEnergy G := by
  have e : s.thermalEnergy k
      = k * ∫ r in (0 : ℝ)..s.R, s.pressure r * (4 * π * r ^ 2) := by
    rw [thermalEnergy, ← intervalIntegral.integral_const_mul]
    simp only [mul_assoc]
  rw [e]
  linear_combination k / 3 * s.virial h

/-- **The energy of a star** in equilibrium with `u = k P`: `E = (1 - k/3) W`. -/
theorem totalEnergy_eq (h : s.IsInEquilibrium G) (k : ℝ) :
    s.totalEnergy G k = (1 - k / 3) * s.gravitationalEnergy G := by
  rw [totalEnergy, s.thermalEnergy_eq h]
  ring

/-- **A star of a monatomic ideal gas** has the total energy `E = -U`: the more energy it has
lost, the more thermal energy it has. -/
theorem totalEnergy_monatomic (h : s.IsInEquilibrium G) :
    s.totalEnergy G (3 / 2) = -s.thermalEnergy (3 / 2) := by
  rw [s.totalEnergy_eq h, s.thermalEnergy_eq h]
  ring

/-- **A star supported by radiation** or by ultrarelativistic particles has the total energy
zero. -/
theorem totalEnergy_radiation (h : s.IsInEquilibrium G) : s.totalEnergy G 3 = 0 := by
  rw [s.totalEnergy_eq h]
  ring

end Star

end PhysicsMath.Astrophysics.StellarStructure
