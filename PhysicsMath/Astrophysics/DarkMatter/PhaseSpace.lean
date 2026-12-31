module

public import PhysicsMath.StatisticalMechanics.KineticTheory.Maxwellian

/-!
# Tremaine and Gunn: a lower bound for the mass of fermionic dark matter

By the principle of Pauli, fermions with `g` spin states have at most `g/(2πħ)³` particles per
volume of phase space `d³x d³p`. A core of the mass density `ρ₀` with Maxwell's distribution of the
velocities with the dispersion `σ` has its largest phase-space density at `v = 0`, and it obeys the
bound only if

`m⁴ ≥ (2πħ)³ ρ₀ / (g (2πσ²)^{3/2})`.

For the densest dwarf galaxies this is some hundred eV (`Examples/TremaineGunn.lean`): neutrinos
with small masses cannot be the dark matter.

No particle of dark matter has been observed.

## Physical assumptions
The bound of Pauli on the density in phase space and Maxwell's distribution for the velocities of
the core are **inputs**. Tremaine and Gunn argue with the initial phase-space density, which a
collisionless evolution cannot increase; only the version with the Pauli principle is formalized.

## Main definitions
- `IsPauliBounded g ħ m f`

## Main results
- `isPauliBounded_maxwellian_iff`

## Not covered
The bound for other distributions; the conservation of the phase-space density; bosons, for which
there is no such bound.

## References
- S. Tremaine, J. E. Gunn, *Dynamical Role of Light Neutral Leptons in Cosmology*, Phys. Rev.
  Lett. **42**, 407 (1979), doi 10.1103/PhysRevLett.42.407
-/

@[expose] public section

open Real PhysicsMath.Mathematics PhysicsMath.StatisticalMechanics.KineticTheory

namespace PhysicsMath.Astrophysics.DarkMatter

/-- **The bound of Pauli**: `f(v)` particles per `d³x d³v` of fermions of mass `m`, that is
`f(v)/m³` per `d³x d³p`, are at most `g/(2πħ)³`. -/
def IsPauliBounded (g ħ m : ℝ) (f : Velocity → ℝ) : Prop :=
  ∀ v, f v / m ^ 3 ≤ g / (2 * π * ħ) ^ 3

/-- **The mass bound**: Maxwell's distribution of fermions with the mass density `ρ₀ = m n` and the
velocity dispersion `σ` obeys the Pauli principle exactly if
`(2πħ)³ ρ₀ / (g (2πσ²)^{3/2}) ≤ m⁴`. -/
theorem isPauliBounded_maxwellian_iff {g ħ m σ ρ₀ : ℝ} (hg : 0 < g) (hħ : 0 < ħ) (hm : 0 < m)
    (hσ : 0 < σ) (hρ : 0 ≤ ρ₀) :
    IsPauliBounded g ħ m (maxwellian (ρ₀ / m) 0 (σ ^ 2))
      ↔ (2 * π * ħ) ^ 3 * ρ₀ / (g * √(2 * π * σ ^ 2) ^ 3) ≤ m ^ 4 := by
  have hs : 0 < √(2 * π * σ ^ 2) := sqrt_pos.2 (by positivity)
  have hC : 0 ≤ ρ₀ / m / √(2 * π * σ ^ 2) ^ 3 :=
    div_nonneg (div_nonneg hρ hm.le) (pow_nonneg hs.le 3)
  have h0 : maxwellian (ρ₀ / m) 0 (σ ^ 2) 0 = ρ₀ / m / √(2 * π * σ ^ 2) ^ 3 := by
    simp [maxwellian, radiusSq]
  have hmax : ∀ v, maxwellian (ρ₀ / m) 0 (σ ^ 2) v ≤ maxwellian (ρ₀ / m) 0 (σ ^ 2) 0 := by
    intro v
    rw [h0, maxwellian]
    refine mul_le_of_le_one_right hC (exp_le_one_iff.2 ?_)
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
  have hiff : IsPauliBounded g ħ m (maxwellian (ρ₀ / m) 0 (σ ^ 2))
      ↔ ρ₀ / m / √(2 * π * σ ^ 2) ^ 3 / m ^ 3 ≤ g / (2 * π * ħ) ^ 3 := by
    rw [← h0]
    exact ⟨fun h => h 0, fun h v =>
      (div_le_div_of_nonneg_right (hmax v) (pow_nonneg hm.le 3)).trans h⟩
  have e : ρ₀ / m / √(2 * π * σ ^ 2) ^ 3 / m ^ 3 = ρ₀ / (m ^ 4 * √(2 * π * σ ^ 2) ^ 3) := by
    field_simp
  rw [hiff, e, div_le_div_iff₀ (by positivity) (by positivity),
    div_le_iff₀ (mul_pos hg (pow_pos hs 3))]
  constructor <;> intro h <;> linear_combination h

end PhysicsMath.Astrophysics.DarkMatter
