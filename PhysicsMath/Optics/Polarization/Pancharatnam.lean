module

public import Mathlib.LinearAlgebra.CrossProduct
public import PhysicsMath.Optics.Polarization.Stokes

/-!
# Pancharatnam's phase

The light in the state `B` interferes with that in the state `A` with the phase of `⟨A|B⟩`.
Pancharatnam: `A` in phase with `B` and `B` in phase with `C` does not imply `A` in phase with `C`;
the difference is the argument of `⟨A|B⟩⟨B|C⟩⟨C|A⟩`. For unit amplitudes with the Stokes vectors
`a, b, c` this product is `(1 + a·b + b·c + c·a + i a·(b × c))/4`, so the phase depends only on
the triangle `abc` on the sphere of Poincaré.

Remark (not proved here): the argument of this number is one half of the solid angle of the
spherical triangle.

## Physical assumptions
Those of `Polarization/Stokes.lean`.

Not covered: the relation to the solid angle of the triangle, and the phase along continuous paths.

## Main results
- `bargmann_eq`: the product for amplitudes of any intensity
- `bargmann_eq_of_unit`: the formula for unit amplitudes

## References
- S. Pancharatnam, *Generalized theory of interference, and its applications*, Proc. Indian Acad.
  Sci. A **44**, 247 (1956)
- M. V. Berry, *The Adiabatic Phase and Pancharatnam's Phase for Polarized Light*, J. Mod. Opt.
  **34**, 1401 (1987)
-/

@[expose] public section

open Complex
open scoped Matrix ComplexConjugate

namespace PhysicsMath.Optics.Polarization

/-- The product `⟨A|B⟩⟨B|C⟩⟨C|A⟩` expressed by Stokes' parameters. -/
theorem bargmann_eq (A B C : Jones) :
    jonesInner A B * jonesInner B C * jonesInner C A
      = (((intensity A * intensity B * intensity C + intensity C * (stokes A ⬝ᵥ stokes B)
          + intensity A * (stokes B ⬝ᵥ stokes C) + intensity B * (stokes C ⬝ᵥ stokes A) : ℝ) : ℂ)
        + I * ((stokes A ⬝ᵥ (stokes B ⨯₃ stokes C) : ℝ) : ℂ)) / 4 := by
  refine Complex.ext ?_ ?_ <;>
    simp [jonesInner, intensity, stokes, dotProduct, cross_apply, Fin.sum_univ_three,
      normSq_apply] <;>
    ring

/-- **Pancharatnam's phase**: for unit amplitudes with the Stokes vectors `a, b, c`,
`⟨A|B⟩⟨B|C⟩⟨C|A⟩ = (1 + a·b + b·c + c·a + i a·(b × c))/4`. -/
theorem bargmann_eq_of_unit {A B C : Jones} (hA : intensity A = 1) (hB : intensity B = 1)
    (hC : intensity C = 1) :
    jonesInner A B * jonesInner B C * jonesInner C A
      = (((1 + stokes A ⬝ᵥ stokes B + stokes B ⬝ᵥ stokes C + stokes C ⬝ᵥ stokes A : ℝ) : ℂ)
        + I * ((stokes A ⬝ᵥ (stokes B ⨯₃ stokes C) : ℝ) : ℂ)) / 4 := by
  rw [bargmann_eq, hA, hB, hC]
  simp only [mul_one, one_mul]

end PhysicsMath.Optics.Polarization
