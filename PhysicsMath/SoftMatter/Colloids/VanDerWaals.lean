module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import PhysicsMath.Mathematics.PlaneRadialIntegrals

/-!
# The van der Waals attraction between bodies (Hamaker)

If two molecules attract each other with the potential `-C/r⁶`, a molecule at the distance `h`
from a half space of molecules of the density `ρ` has the energy `-πCρ/(6h³)`, two half spaces
at the distance `d` have the energy `-A/(12πd²)` per area, `A = π²Cρ²` (the constant of
Hamaker), and two balls of the radius `R ≫ d` have the energy `-AR/(12d)` in the approximation of
Derjaguin.

## Physical assumptions
- **The attraction `-C/r⁶` of two molecules** (London; an input) and its pairwise addition over
  the bodies (an **approximation** that neglects many body forces and retardation).
- The bodies are continua of the density `ρ`.
- For balls, **the approximation of Derjaguin**: `U(d) = πR ∫_d^∞ W(h) dh` with the energy `W`
  per area of plane surfaces (an input, valid for `R ≫ d`).

## Main definitions
- `moleculeHalfSpaceEnergy`, `halfSpaceEnergy`, `hamakerConstant`, `derjaguinSphereEnergy`

## Main results
- `moleculeHalfSpaceEnergy_eq`: `-πCρ/(6h³)`
- `halfSpaceEnergy_eq`: `-A/(12πd²)`
- `derjaguinSphereEnergy_halfSpace`: `-AR/(12d)`

## References
- H. C. Hamaker, *The London–van der Waals attraction between spherical particles*, Physica
  **4**, 1058 (1937)
- B. Derjaguin, *Untersuchungen über die Reibung und Adhäsion, IV*, Kolloid-Z. **69**, 155 (1934)
-/

@[expose] public section

open MeasureTheory Set Real Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.SoftMatter.Colloids

variable {C ρ h d R z : ℝ}

/-- The energy of a molecule at the distance `h` from a half space of molecules: the integral of
`-C/r⁶` times the density over the half space, in layers at the distance `z` with the positions
`w` in the plane, `r² = z² + |w|²`. -/
noncomputable def moleculeHalfSpaceEnergy (C ρ h : ℝ) : ℝ :=
  ∫ z in Ioi h, ∫ w : Fin 2 → ℝ, ρ * (-C / (z ^ 2 + radius w ^ 2) ^ 3)

/-- The energy per area of two half spaces at the distance `d`. -/
noncomputable def halfSpaceEnergy (C ρ d : ℝ) : ℝ :=
  ∫ h in Ioi d, ρ * moleculeHalfSpaceEnergy C ρ h

/-- **The constant of Hamaker**, `A = π²Cρ²`. -/
noncomputable def hamakerConstant (C ρ : ℝ) : ℝ :=
  π ^ 2 * C * ρ ^ 2

/-- The approximation of Derjaguin for two balls of the radius `R` whose surfaces have the
distance `d`, from the energy `W` per area of planes. -/
noncomputable def derjaguinSphereEnergy (R : ℝ) (W : ℝ → ℝ) (d : ℝ) : ℝ :=
  π * R * ∫ h in Ioi d, W h

private theorem integral_Ioi_mul_inv_cube (hz : z ≠ 0) :
    ∫ r in Ioi (0 : ℝ), r * ((z ^ 2 + r ^ 2) ^ 3)⁻¹ = (4 * z ^ 4)⁻¹ := by
  have hz2 : 0 < z ^ 2 := by positivity
  have hd : ∀ r ∈ Ici (0 : ℝ), HasDerivAt (fun r => -(4 * (z ^ 2 + r ^ 2) ^ 2)⁻¹)
      (r * ((z ^ 2 + r ^ 2) ^ 3)⁻¹) r := fun r _ => by
    have h0 : z ^ 2 + r ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg hz2 (sq_nonneg r)).ne'
    refine (((((hasDerivAt_pow 2 r).const_add (z ^ 2)).fun_pow 2).const_mul 4).fun_inv
      (mul_ne_zero four_ne_zero (pow_ne_zero 2 h0))).fun_neg.congr_deriv ?_
    push_cast
    field_simp
    ring
  have hlim : Tendsto (fun r => -(4 * (z ^ 2 + r ^ 2) ^ 2)⁻¹) atTop (𝓝 (-0)) := by
    refine (tendsto_inv_atTop_zero.comp ?_).neg
    exact ((tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_left _ _
      (tendsto_pow_atTop two_ne_zero))).const_mul_atTop four_pos
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd
    (fun r hr => mul_nonneg (le_of_lt hr) (by positivity)) hlim]
  rw [neg_zero, zero_sub, neg_neg]
  ring

private theorem integral_plane (C ρ : ℝ) (hz : z ≠ 0) :
    ∫ w : Fin 2 → ℝ, ρ * (-C / (z ^ 2 + radius w ^ 2) ^ 3) = -(π * C * ρ / 2) * (z ^ 4)⁻¹ := by
  rw [integral_comp_radius_fin_two fun r => ρ * (-C / (z ^ 2 + r ^ 2) ^ 3)]
  have h : ∀ r : ℝ, r • (ρ * (-C / (z ^ 2 + r ^ 2) ^ 3))
      = -(C * ρ) * (r * ((z ^ 2 + r ^ 2) ^ 3)⁻¹) := fun r => by
    rw [smul_eq_mul]
    ring
  simp only [h]
  rw [integral_const_mul, integral_Ioi_mul_inv_cube hz, smul_eq_mul]
  ring

private theorem integral_Ioi_inv_pow (hh : 0 < h) (n : ℕ) :
    ∫ z in Ioi h, (z ^ (n + 2))⁻¹ = (((n : ℝ) + 1) * h ^ (n + 1))⁻¹ := by
  have h1 : (-((n : ℝ) + 2)) < -1 := by
    have := n.cast_nonneg (α := ℝ)
    linarith
  have h2 : ∀ z ∈ Ioi h, (z ^ (n + 2))⁻¹ = z ^ (-((n : ℝ) + 2)) := fun z hz => by
    rw [rpow_neg (hh.trans hz).le, show (n : ℝ) + 2 = ((n + 2 : ℕ) : ℝ) by push_cast; ring,
      rpow_natCast]
  rw [setIntegral_congr_fun measurableSet_Ioi h2, integral_Ioi_rpow_of_lt h1 hh,
    show -((n : ℝ) + 2) + 1 = -((n + 1 : ℕ) : ℝ) by push_cast; ring, rpow_neg hh.le,
    rpow_natCast]
  push_cast
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- **A molecule and a half space**: `-πCρ/(6h³)`. -/
theorem moleculeHalfSpaceEnergy_eq (C ρ : ℝ) (hh : 0 < h) :
    moleculeHalfSpaceEnergy C ρ h = -(π * C * ρ) / (6 * h ^ 3) := by
  unfold moleculeHalfSpaceEnergy
  rw [setIntegral_congr_fun measurableSet_Ioi fun z hz => integral_plane C ρ (hh.trans hz).ne',
    integral_const_mul, integral_Ioi_inv_pow hh 2]
  push_cast
  ring

/-- **Two half spaces**: `-A/(12πd²)` per area. -/
theorem halfSpaceEnergy_eq (C ρ : ℝ) (hd : 0 < d) :
    halfSpaceEnergy C ρ d = -hamakerConstant C ρ / (12 * π * d ^ 2) := by
  have h : ∀ h ∈ Ioi d, ρ * moleculeHalfSpaceEnergy C ρ h
      = -(π * C * ρ ^ 2 / 6) * (h ^ 3)⁻¹ := fun h hh => by
    rw [moleculeHalfSpaceEnergy_eq C ρ (hd.trans hh)]
    ring
  rw [halfSpaceEnergy, setIntegral_congr_fun measurableSet_Ioi h, integral_const_mul,
    integral_Ioi_inv_pow hd 1, hamakerConstant]
  have := pi_ne_zero
  have := hd.ne'
  push_cast
  field_simp
  ring

/-- **Two balls** in the approximation of Derjaguin: `-AR/(12d)`. -/
theorem derjaguinSphereEnergy_halfSpace (C ρ R : ℝ) (hd : 0 < d) :
    derjaguinSphereEnergy R (halfSpaceEnergy C ρ) d
      = -(hamakerConstant C ρ * R) / (12 * d) := by
  have h : ∀ h ∈ Ioi d, halfSpaceEnergy C ρ h
      = -(hamakerConstant C ρ / (12 * π)) * (h ^ 2)⁻¹ := fun h hh => by
    rw [halfSpaceEnergy_eq C ρ (hd.trans hh)]
    ring
  rw [derjaguinSphereEnergy, setIntegral_congr_fun measurableSet_Ioi h, integral_const_mul,
    integral_Ioi_inv_pow hd 0]
  have := pi_ne_zero
  have := hd.ne'
  push_cast
  field_simp
  ring

end PhysicsMath.SoftMatter.Colloids
