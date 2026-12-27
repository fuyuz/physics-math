module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import PhysicsMath.QuantumMechanics.Foundations.Basic

/-!
# The vocabulary of composite systems

Definitions for a system made of two parts with Hilbert spaces `H₁` and `H₂`, on the tensor product
`H₁ ⊗[ℂ] H₂` with the inner product `⟪a ⊗ b, c ⊗ d⟫ = ⟪a, c⟫ ⟪b, d⟫` of Mathlib. This file
contains only definitions and their algebraic properties; the physical assumptions that give them
their meaning are in `PhysicsMath.QuantumMechanics.Composite.Postulates`.

## Restriction: finite dimensions
`H₁` and `H₂` are finite-dimensional. Then the algebraic tensor product `H₁ ⊗[ℂ] H₂` is already
complete, so it is a Hilbert space. In infinite dimensions the state space of a composite system is
the *completion* of the algebraic tensor product, which is **not covered**.

## Main definitions
- `tmulState ψ φ`: the product state `ψ ⊗ φ`
- `onFst A`, `onSnd B`: the observables `A ⊗ 1` and `1 ⊗ B`
- `IsProductVector v`: the vector `v` has the form `a ⊗ b`; a state whose vector does not have
  this form is called entangled

## Main results
- `commute_onFst_onSnd`: observables of different parts commute

## References
- J. von Neumann, *Mathematical Foundations of Quantum Mechanics*, Ch. VI
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §2.1.7, §2.2.8
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct

namespace PhysicsMath.QuantumMechanics.Composite

open Foundations

variable {H₁ H₂ : Type*}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]

/-- The tensor product of two finite-dimensional Hilbert spaces is complete. -/
instance completeSpace_tensorProduct : CompleteSpace (H₁ ⊗[ℂ] H₂) :=
  FiniteDimensional.completeSpace ℂ _

/-- The product state `ψ ⊗ φ`: the first part is in the state `ψ` and the second in `φ`. -/
noncomputable def tmulState (ψ : State H₁) (φ : State H₂) : State (H₁ ⊗[ℂ] H₂) :=
  ⟨ψ.vec ⊗ₜ[ℂ] φ.vec, by rw [TensorProduct.norm_tmul, ψ.norm_vec, φ.norm_vec, mul_one]⟩

/-- A vector of the composite system is a product vector if it has the form `a ⊗ b`. A state whose
vector is not a product vector is called entangled. -/
def IsProductVector (v : H₁ ⊗[ℂ] H₂) : Prop := ∃ (a : H₁) (b : H₂), v = a ⊗ₜ[ℂ] b

variable [CompleteSpace H₁] [CompleteSpace H₂]

/-- The observable `A ⊗ 1` of the composite system, for an observable `A` of the first part. -/
noncomputable def onFst (A : Observable H₁) : Observable (H₁ ⊗[ℂ] H₂) :=
  ⟨(A : H₁ →L[ℂ] H₁).rTensor H₂, by
    rw [selfAdjoint.mem_iff, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_rTensor, ← ContinuousLinearMap.star_eq_adjoint,
      selfAdjoint.star_val_eq]⟩

/-- The observable `1 ⊗ B` of the composite system, for an observable `B` of the second part. -/
noncomputable def onSnd (B : Observable H₂) : Observable (H₁ ⊗[ℂ] H₂) :=
  ⟨(B : H₂ →L[ℂ] H₂).lTensor H₁, by
    rw [selfAdjoint.mem_iff, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_lTensor, ← ContinuousLinearMap.star_eq_adjoint,
      selfAdjoint.star_val_eq]⟩

omit [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂] [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Operators that act on different parts commute. -/
theorem commute_rTensor_lTensor (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂) :
    Commute (A.rTensor H₂) (B.lTensor H₁) :=
  (ContinuousLinearMap.rTensor_comp_lTensor A B).trans
    (ContinuousLinearMap.lTensor_comp_rTensor B A).symm

/-- **Observables of different parts commute**: `[A ⊗ 1, 1 ⊗ B] = 0`. -/
theorem commute_onFst_onSnd (A : Observable H₁) (B : Observable H₂) :
    Commute (onFst (H₂ := H₂) A : H₁ ⊗[ℂ] H₂ →L[ℂ] H₁ ⊗[ℂ] H₂)
      (onSnd (H₁ := H₁) B : H₁ ⊗[ℂ] H₂ →L[ℂ] H₁ ⊗[ℂ] H₂) :=
  commute_rTensor_lTensor _ _

end PhysicsMath.QuantumMechanics.Composite
