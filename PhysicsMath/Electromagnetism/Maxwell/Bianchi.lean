module

public import PhysicsMath.Electromagnetism.Maxwell.Basic

/-!
# The homogeneous Maxwell equations (Bianchi identity)

`∂_κ F_μν + ∂_μ F_νκ + ∂_ν F_κμ = 0` follows from `F = dA` and the symmetry of second
derivatives. No physical assumption is used beyond the description of the field by a potential.

## Main results
- `partialDeriv_fieldStrength_cyclic`: the Bianchi identity

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §26
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open scoped ContDiff

namespace PhysicsMath.Electromagnetism.Maxwell

variable {A : Potential}

theorem partialDeriv_fieldStrength (hA : ContDiff ℝ 2 A) (κ μ ν : Fin 4) (x : FourVector) :
    partialDeriv κ (fun y => fieldStrength A y μ ν) x
      = partialDeriv κ (partialDeriv μ fun y => A y ν) x
        - partialDeriv κ (partialDeriv ν fun y => A y μ) x := by
  have h : ∀ α β : Fin 4, DifferentiableAt ℝ (partialDeriv α fun y => A y β) x := fun α β =>
    (contDiff_partialDeriv (n := 1) (contDiff_pi.1 hA β)).differentiable one_ne_zero x
  exact partialDeriv_sub (h μ ν) (h ν μ)

/-- **Homogeneous Maxwell equations** (Bianchi identity):
`∂_κ F_μν + ∂_μ F_νκ + ∂_ν F_κμ = 0`. -/
theorem partialDeriv_fieldStrength_cyclic (hA : ContDiff ℝ 2 A) (κ μ ν : Fin 4)
    (x : FourVector) :
    partialDeriv κ (fun y => fieldStrength A y μ ν) x
      + partialDeriv μ (fun y => fieldStrength A y ν κ) x
      + partialDeriv ν (fun y => fieldStrength A y κ μ) x = 0 := by
  have h : ∀ β : Fin 4, ContDiff ℝ 2 fun y => A y β := contDiff_pi.1 hA
  rw [partialDeriv_fieldStrength hA, partialDeriv_fieldStrength hA,
    partialDeriv_fieldStrength hA, partialDeriv_comm (h ν) κ μ, partialDeriv_comm (h μ) κ ν,
    partialDeriv_comm (h κ) μ ν]
  ring

end PhysicsMath.Electromagnetism.Maxwell
