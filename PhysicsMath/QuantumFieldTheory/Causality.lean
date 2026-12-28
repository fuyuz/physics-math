module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import PhysicsMath.QuantumFieldTheory.Postulates

/-!
# No signals faster than light

In a local quantum theory an operation in one region of spacetime does not change what is measured
in a spacelike separated region, whatever the state is.

## Physical assumptions
- The axioms of Haag and Kastler (`IsLocalQuantumTheory`); only locality is used.
- An operation in a region `O` is described by Kraus operators in the algebra `𝔄(O)`.

## Main results
- `IsLocalQuantumTheory.sum_inner_kraus`

## References
- R. Haag, D. Kastler, *An algebraic approach to quantum field theory*, J. Math. Phys. **5**,
  848 (1964)
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.QuantumFieldTheory

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **No signals faster than light**: an operation in the region `O₁`, with Kraus operators
`V k ∈ 𝔄(O₁)` and `∑ V_k† V_k = 1`, does not change the expectation value of any observable in a
spacelike separated region `O₂`. -/
theorem IsLocalQuantumTheory.sum_inner_kraus
    {𝔄 : Set (ℝ × EuclideanSpace ℝ (Fin d)) → VonNeumannAlgebra H}
    {U : ℝ × EuclideanSpace ℝ (Fin d) → H ≃ₗᵢ[ℂ] H} {Ω : H}
    (h : IsLocalQuantumTheory 𝔄 U Ω) {O₁ O₂ : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    (hs : SpacelikeSeparated O₁ O₂) {ι : Type*} [Fintype ι] {V : ι → H →L[ℂ] H}
    (hV : ∀ k, V k ∈ 𝔄 O₁) (h1 : ∑ k, star (V k) * V k = 1) {A : H →L[ℂ] H} (hA : A ∈ 𝔄 O₂)
    (ψ : H) : ∑ k, ⟪V k ψ, A (V k ψ)⟫_ℂ = ⟪ψ, A ψ⟫_ℂ := by
  have h2 : ∀ k, ⟪V k ψ, A (V k ψ)⟫_ℂ = ⟪ψ, (star (V k) * V k) (A ψ)⟫_ℂ := by
    intro k
    have h3 : A (V k ψ) = V k (A ψ) :=
      DFunLike.congr_fun (h.locality _ _ hs _ (hV k) _ hA).eq.symm ψ
    rw [h3, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  simp only [h2]
  rw [← inner_sum, ← _root_.sum_apply, h1, one_apply_eq_self]

end PhysicsMath.QuantumFieldTheory
