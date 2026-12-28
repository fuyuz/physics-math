module

public import PhysicsMath.Electromagnetism.Matter.Macroscopic

/-!
# Energy in a linear medium: Poynting's theorem

In a homogeneous medium with `D = εE` and `B = μH` the energy density
`u = (E·D + H·B)/2` and the energy current `S = E × H` satisfy

`∂_t u + ∇ · S = -j · E`,

with `j` the free current density.

## Physical assumptions
- The macroscopic Maxwell equations `∇×H - ∂_t D = j`, `∇×E + ∂_t B = 0`, which follow from the
  equations in vacuum (`Macroscopic.lean`).
- The **linear response** of the medium, `D = εE`, `B = μH`, with constants `ε, μ`. This is a
  property of the material, an input. Dispersion and absorption are excluded.

## Main results
- `poynting`: `∂_t u + ∇ · (E × H) = -j · E`

## References
- J. D. Jackson, *Classical Electrodynamics*, §6.7
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell

namespace PhysicsMath.Electromagnetism.Matter

/-- The energy density `(E·D + H·B)/2` in a medium with `D = εE` and `B = μH`. -/
noncomputable def linearEnergyDensity (ε μ : ℝ) (E H : Field) (x : FourVector) : ℝ :=
  (E x ⬝ᵥ (ε • E x) + H x ⬝ᵥ (μ • H x)) / 2

/-- The **Poynting vector** `S = E × H`. -/
def poyntingVector (E H : Field) : Field :=
  fun x => E x ⨯₃ H x

/-- **Poynting's theorem** in a linear medium: `∂_t u + ∇ · (E × H) = -j · E`. -/
theorem poynting {ε μ : ℝ} {E H j : Field} {x : FourVector} (hE : DifferentiableAt ℝ E x)
    (hH : DifferentiableAt ℝ H x)
    (ampere : ∀ i, spatialCurl H x i - ε * partialDeriv 0 (fun y => E y i) x = j x i)
    (faraday : ∀ i, spatialCurl E x i + μ * partialDeriv 0 (fun y => H y i) x = 0) :
    partialDeriv 0 (linearEnergyDensity ε μ E H) x + spatialDiv (poyntingVector E H) x
      = -(j x ⬝ᵥ E x) :=
  poynting_of_ampere_faraday hE hH ampere faraday

end PhysicsMath.Electromagnetism.Matter
