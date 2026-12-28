module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import PhysicsMath.Mathematics.PositiveSpectrum

/-!
# Postulates of local quantum theory

The axioms of Haag and Kastler in the vacuum representation, for a quantum field theory in `d`
space dimensions (`ħ = c = 1`): to every region `O` of spacetime `ℝ × ℝ^d` belongs the von
Neumann algebra `𝔄(O)` of the observables that can be measured in `O`. The translations of
spacetime act by unitary operators, and there is a vacuum vector `Ω`.

## Physical assumptions
`IsLocalQuantumTheory 𝔄 U Ω`:
- isotony: what can be measured in a region can be measured in every larger one;
- **locality** (Einstein causality): observables of spacelike separated regions commute;
- the translations are a strongly continuous unitary representation, which moves the algebras
  with the regions;
- **positive energy**: `t ↦ ⟪ψ, U(t, 0) ψ⟫` is the Fourier transform of a finite measure on
  `[0, ∞)`;
- the **vacuum** is a unit vector, invariant under translations, and up to a factor the only
  invariant vector;
- the vacuum is cyclic for the algebra of all of spacetime.

The free scalar field satisfies them (`FreeField/Net.lean`), which shows that they are
consistent. No example with interaction is known in four spacetime dimensions.

## Not covered
Lorentz transformations other than translations are not part of the axioms here, so that positive
energy is required in one frame only. Superselection sectors, fermionic fields, gauge theories and
Wightman's axioms for unbounded field operators.

## Main definitions
- `SpacelikeSeparated O₁ O₂`
- `IsLocalQuantumTheory`

## Main results
- `IsLocalQuantumTheory.sum_inner_kraus`: **no signals faster than light**

## References
- R. Haag, D. Kastler, *An algebraic approach to quantum field theory*, J. Math. Phys. **5**,
  848 (1964)
-/

@[expose] public section

open Set PhysicsMath.Mathematics
open scoped InnerProductSpace

namespace PhysicsMath.QuantumFieldTheory

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- All points of `O₁` are spacelike to all points of `O₂`: `|t - s| < |x - y|`. -/
def SpacelikeSeparated (O₁ O₂ : Set (ℝ × EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ p ∈ O₁, ∀ q ∈ O₂, |p.1 - q.1| < ‖p.2 - q.2‖

/-- The **Haag–Kastler axioms** in the vacuum representation, for the net `𝔄` of observables, the
representation `U` of the translations of spacetime and the vacuum `Ω`. Lorentz transformations
other than translations are not part of them here. -/
structure IsLocalQuantumTheory (𝔄 : Set (ℝ × EuclideanSpace ℝ (Fin d)) → VonNeumannAlgebra H)
    (U : ℝ × EuclideanSpace ℝ (Fin d) → H ≃ₗᵢ[ℂ] H) (Ω : H) : Prop where
  /-- Isotony: the algebra grows with the region. -/
  isotony : ∀ O₁ O₂, O₁ ⊆ O₂ → ∀ A ∈ 𝔄 O₁, A ∈ 𝔄 O₂
  /-- Locality: observables of spacelike separated regions commute. -/
  locality : ∀ O₁ O₂, SpacelikeSeparated O₁ O₂ → ∀ A ∈ 𝔄 O₁, ∀ B ∈ 𝔄 O₂, Commute A B
  /-- The translations form a representation. -/
  translation_add : ∀ a b, U (a + b) = U a * U b
  /-- The representation is strongly continuous. -/
  continuous_translation : ∀ ψ : H, Continuous fun a => U a ψ
  /-- Covariance: `U(a) 𝔄(O) U(a)⁻¹` belongs to the translated region `a + O`. -/
  covariance : ∀ a O, ∀ A ∈ 𝔄 O, (U a).conjStarAlgEquiv A ∈ 𝔄 ((a + ·) '' O)
  /-- Positive energy. -/
  positive_energy : ∀ ψ : H, IsNonnegativeFrequency fun t => ⟪ψ, U (t, 0) ψ⟫_ℂ
  /-- The vacuum is a state. -/
  norm_vacuum : ‖Ω‖ = 1
  /-- The vacuum is invariant under translations. -/
  vacuum_invariant : ∀ a, U a Ω = Ω
  /-- Up to a factor, the vacuum is the only invariant vector. -/
  vacuum_unique : ∀ ψ : H, (∀ a, U a ψ = ψ) → ∃ c : ℂ, ψ = c • Ω
  /-- The vectors `A Ω` with `A` in the algebra of all of spacetime are dense. -/
  cyclic : Dense {ψ : H | ∃ A ∈ 𝔄 univ, A Ω = ψ}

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
