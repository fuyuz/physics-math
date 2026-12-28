module

public import PhysicsMath.ParticlePhysics.DiracEquation.Examples.AtRest
public import PhysicsMath.QuantumFieldTheory.DiracField.Hamiltonian

/-!
# Dirac's matrices satisfy the assumptions of the Dirac field

`αᵢ = γ⁰γⁱ`, `β = γ⁰` of the standard representation are Hermitian Dirac matrices, so the
assumption `IsHermitianDirac` of the Dirac field is satisfiable, with four components.

## Main results
- `isHermitianDirac_diracGamma`

## References
- P. A. M. Dirac, *The quantum theory of the electron*, Proc. R. Soc. Lond. A **117**, 610 (1928)
-/

@[expose] public section

open Matrix PhysicsMath.ParticlePhysics.DiracEquation

namespace PhysicsMath.QuantumFieldTheory.DiracField

/-- **Hermitian Dirac matrices exist**: the standard representation. -/
theorem isHermitianDirac_diracGamma :
    IsHermitianDirac (fun i => diracGamma 0 * diracGamma i.succ) (diracGamma 0) := by
  have hβ : (diracGamma 0).IsHermitian := by
    simp [Matrix.IsHermitian, fromBlocks_conjTranspose]
  refine ⟨isDiracFamily_diracGamma, fun i => ?_, hβ⟩
  have h : diracGamma 0 * spatialGamma i = -(spatialGamma i * diracGamma 0) := by
    simp [spatialGamma, fromBlocks_multiply, fromBlocks_neg]
  rw [Matrix.IsHermitian, conjTranspose_mul, hβ.eq, diracGamma_succ, conjTranspose_spatialGamma,
    neg_mul, h]

end PhysicsMath.QuantumFieldTheory.DiracField
