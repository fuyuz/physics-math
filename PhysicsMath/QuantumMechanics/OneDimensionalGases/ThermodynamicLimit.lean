module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import PhysicsMath.QuantumMechanics.OneDimensionalGases.Sutherland

/-!
# Sutherland's gas at fixed density, and its Luttinger parameter

For `N → ∞` particles on a ring of length `L = N/n` the energy per length of the state of
`Sutherland.lean` tends to `e(n) = (π²λ²/3) n³`. The velocity of sound follows from the
compressibility, `u² = n e''(n)/m`, and is `u = 2πλn` (`m = 1/2`). With Haldane's relation
`uK = πn/m = 2πn` of a system invariant under Galilei's transformations: **`K = 1/λ`**.

## Physical assumptions
Those of `Sutherland.lean`, for `λ ≥ 1/2`, where the state is the ground state (see
`GroundState.lean` for the sense in which this is shown). Two inputs:
- the velocity of sound of a fluid from its compressibility;
- Haldane's `v_J = uK = 2πn` for particles with `2m = 1`, a consequence of Galilean invariance.

## Main results
- `tendsto_sutherlandEnergy_density`: `E₀/L → (π²λ²/3) n³`
- `soundVelocity_sutherland`: `u = 2πλn`
- `luttingerParameter_sutherland`: `K = 1/λ`

## References
- B. Sutherland, *Exact Results for a Quantum Many-Body Problem in One Dimension*, Phys. Rev. A
  **4**, 2019 (1971)
- F. D. M. Haldane, *Effective Harmonic-Fluid Approach to Low-Energy Properties of
  One-Dimensional Quantum Fluids*, Phys. Rev. Lett. **47**, 1840 (1981)
-/

@[expose] public section

open Real Filter
open scoped Topology

namespace PhysicsMath.QuantumMechanics.OneDimensionalGases

variable {lam n : ℝ}

/-- The energy per length `(π²λ²/3) n³` at the density `n`. -/
noncomputable def sutherlandEnergyDensity (lam n : ℝ) : ℝ := π ^ 2 * lam ^ 2 / 3 * n ^ 3

/-- **The energy per length** of `N` particles on a ring of length `N/n` tends to
`(π²λ²/3) n³`. -/
theorem tendsto_sutherlandEnergy_density (lam : ℝ) (hn : n ≠ 0) :
    Tendsto (fun N : ℕ => sutherlandEnergy lam (N / n) N / (N / n)) atTop
      (𝓝 (sutherlandEnergyDensity lam n)) := by
  have h : Tendsto (fun N : ℕ => sutherlandEnergyDensity lam n * (1 - ((N : ℝ)⁻¹) ^ 2)) atTop
      (𝓝 (sutherlandEnergyDensity lam n * (1 - 0 ^ 2))) :=
    ((tendsto_inv_atTop_nhds_zero_nat.pow 2).const_sub 1).const_mul _
  rw [zero_pow two_ne_zero, sub_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [sutherlandEnergy, sutherlandEnergyDensity, div_div_eq_mul_div]
  field_simp

/-- The velocity of sound `u = √(n e''(n)/m)` of a fluid with the energy `e(n)` per length, for
particles of mass `m = 1/2`. -/
noncomputable def soundVelocity (e : ℝ → ℝ) (n : ℝ) : ℝ := √(n * deriv (deriv e) n / (1 / 2))

/-- `u = 2πλn`. -/
theorem soundVelocity_sutherland (hlam : 0 ≤ lam) (hn : 0 ≤ n) :
    soundVelocity (sutherlandEnergyDensity lam) n = 2 * π * lam * n := by
  have h1 : deriv (sutherlandEnergyDensity lam) = fun n => π ^ 2 * lam ^ 2 * n ^ 2 := by
    funext x
    unfold sutherlandEnergyDensity
    rw [deriv_const_mul_field, deriv_pow_field]
    push_cast
    ring
  have h2 : deriv (deriv (sutherlandEnergyDensity lam)) n = 2 * π ^ 2 * lam ^ 2 * n := by
    rw [h1, deriv_const_mul_field, deriv_pow_field]
    push_cast
    ring
  have e : n * (2 * π ^ 2 * lam ^ 2 * n) / (1 / 2) = (2 * π * lam * n) ^ 2 := by ring
  rw [soundVelocity, h2, e, sqrt_sq (by positivity)]

/-- **`K = 1/λ`**: the Luttinger parameter from `uK = 2πn`. -/
theorem luttingerParameter_sutherland (hlam : 0 < lam) (hn : 0 < n) {K : ℝ}
    (hK : soundVelocity (sutherlandEnergyDensity lam) n * K = 2 * π * n) : K = 1 / lam := by
  rw [soundVelocity_sutherland hlam.le hn.le] at hK
  have h : 2 * π * n * (lam * K - 1) = 0 := by linear_combination hK
  have h0 : 2 * π * n ≠ 0 := by positivity
  rw [eq_div_iff hlam.ne', mul_comm]
  exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left h0)

end PhysicsMath.QuantumMechanics.OneDimensionalGases
