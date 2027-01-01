module

public import PhysicsMath.StatisticalMechanics.IdealGases.BlackBody
public import PhysicsMath.Mathematics.LatticePointsBall

/-!
# Counting the modes of light

The running waves in a cube of side `L` with periodic boundary conditions have the wave vectors
`2πn/L`, `n ∈ ℤ³`, the frequencies `ω = c |2πn/L|`, and two polarizations each. The number of
modes with frequency at most `ω`, divided by the volume `L³`, tends to `ω³/(3π²c³)` as `L → ∞`.
Its derivative is the density of modes `ω²/(π²c³)` that
`StatisticalMechanics/IdealGases/BlackBody.lean` takes as an input.

## Physical assumptions
The wave vectors allowed by the boundary conditions, the relation `ω = c|k|` and the two
polarizations are inputs, properties of the plane wave solutions of the vacuum Maxwell equations.
They are not derived here.

## Not covered
Standing waves in a cavity with reflecting walls, and cavities of other shapes (Weyl's law).

## Main results
- `tendsto_photonNumber_div_volume`
- `hasDerivAt_integratedPhotonDensity`: its derivative is `photonModeDensity`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §52
-/

@[expose] public section

open Real Filter PhysicsMath.Mathematics PhysicsMath.StatisticalMechanics.IdealGases
open scoped Topology

namespace PhysicsMath.CondensedMatter.LatticeVibrations

/-- The frequency `c |2πn/L|` of the running wave with integer vector `n` in a cube of side `L`. -/
noncomputable def photonFrequency (c L : ℝ) (n : Fin 3 → ℤ) : ℝ :=
  c * (2 * π * √(∑ i, (n i : ℝ) ^ 2) / L)

/-- The number of modes, both polarizations counted, with frequency at most `w`. -/
noncomputable def photonNumber (c L w : ℝ) : ℕ :=
  Nat.card {p : (Fin 3 → ℤ) × Fin 2 // photonFrequency c L p.1 ≤ w}

/-- The limit of the number of modes per volume. -/
noncomputable def integratedPhotonDensity (c w : ℝ) : ℝ := w ^ 3 / (3 * π ^ 2 * c ^ 3)

/-- The derivative of the number of modes per volume is `ω²/(π² c³)`. -/
theorem hasDerivAt_integratedPhotonDensity (c w : ℝ) :
    HasDerivAt (integratedPhotonDensity c) (photonModeDensity c w) w := by
  refine ((hasDerivAt_pow 3 w).div_const (3 * π ^ 2 * c ^ 3)).congr_deriv ?_
  rw [photonModeDensity]
  push_cast
  ring

/-- **Counting the modes of light**: `N(ω)/V → ω³/(3π²c³)`. -/
theorem tendsto_photonNumber_div_volume {c w : ℝ} (hc : 0 < c) (hw : 0 ≤ w) :
    Tendsto (fun L => (photonNumber c L w : ℝ) / L ^ 3) atTop
      (𝓝 (integratedPhotonDensity c w)) := by
  set r : ℝ := w / (2 * π * c) with hr
  have h2πc : 0 < 2 * π * c := by have := pi_pos; positivity
  have hr0 : 0 ≤ r := div_nonneg hw h2πc.le
  have hlim := (tendsto_card_lattice_ball_div_pow hr0).const_mul 2
  have e : 2 * (π * 4 / 3 * r ^ 3) = integratedPhotonDensity c w := by
    rw [integratedPhotonDensity, hr]
    have := pi_ne_zero
    have := hc.ne'
    field_simp
    ring
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hfreq : ∀ n, photonFrequency c L n ≤ w ↔ √(∑ i, (n i : ℝ) ^ 2) / L ≤ r := fun n => by
    have : c * (2 * π * √(∑ i, (n i : ℝ) ^ 2) / L)
        = √(∑ i, (n i : ℝ) ^ 2) / L * (2 * π * c) := by ring
    rw [hr, photonFrequency, le_div_iff₀ h2πc, this]
  have hcard : photonNumber c L w = Nat.card {n // photonFrequency c L n ≤ w} * 2 := by
    rw [photonNumber, Nat.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
      (p := fun n => photonFrequency c L n ≤ w) (β := Fin 2)), Nat.card_prod, Nat.card_fin]
  rw [hcard, Nat.card_congr (Equiv.subtypeEquivRight hfreq), Nat.cast_mul, Nat.cast_ofNat]
  ring

end PhysicsMath.CondensedMatter.LatticeVibrations
