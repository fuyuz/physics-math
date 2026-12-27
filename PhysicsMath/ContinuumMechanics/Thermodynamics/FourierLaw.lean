module

public import PhysicsMath.ContinuumMechanics.Foundations.IsotropicResponse
public import PhysicsMath.ContinuumMechanics.Thermodynamics.Postulates

/-!
# Fourier's law

A linear law of heat conduction without a preferred direction is `q = -k ∇T`. The sign of `k` does
not follow from this; it follows from the second law (see
`FluidDynamics/HeatConducting/ColemanNoll.lean`).

## Physical assumptions
- `IsFourierHeatFlux`: the heat flux is a linear function of the temperature gradient, without a
  preferred direction.

## Main results
- `isIsotropicConduction_iff`: `K g = -k g`
- `IsFourierHeatFlux.exists_conductivity`: `q = -k ∇T`
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open scoped Matrix

namespace PhysicsMath.ContinuumMechanics.Thermodynamics

/-- **Isotropic linear heat conduction** is `K g = -k g` for a number `k`, the thermal
conductivity. -/
theorem isIsotropicConduction_iff (K : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) :
    IsIsotropicConduction K ↔ ∃ k : ℝ, ∀ g, K g = -(k • g) := by
  constructor
  · intro h
    have hM : ∀ g, LinearMap.toMatrix' K *ᵥ g = K g := fun g =>
      LinearMap.toMatrix'_mulVec K g
    have hinv : ∀ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 → R.det = 1 →
        R * LinearMap.toMatrix' K * Rᵀ = LinearMap.toMatrix' K := by
      intro R hR hdet
      have hcomm : LinearMap.toMatrix' K * R = R * LinearMap.toMatrix' K := by
        refine Matrix.toLin'.injective (LinearMap.ext fun g => ?_)
        simp only [Matrix.toLin'_apply', Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, hM]
        exact h R hR hdet g
      rw [← hcomm, Matrix.mul_assoc, mul_eq_one_comm.1 hR, Matrix.mul_one]
    obtain ⟨c, hc⟩ := (rotation_invariant_iff _).1 hinv
    refine ⟨-c, fun g => ?_⟩
    rw [← hM, hc, Matrix.smul_mulVec, Matrix.one_mulVec, neg_smul, neg_neg]
  · rintro ⟨k, h⟩ R _ _ g
    rw [h, h, Matrix.mulVec_neg, Matrix.mulVec_smul]

/-- **Fourier's law** `q = -k ∇T`: the conductivity `k` may depend on the event. -/
theorem IsFourierHeatFlux.exists_conductivity
    {K : Event → (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)} {T : ScalarField} {q : VectorField}
    (h : IsFourierHeatFlux K T q) :
    ∃ k : Event → ℝ, ∀ x, q x = -(k x • spatialGradient T x) := by
  choose k hk using fun x => (isIsotropicConduction_iff (K x)).1 (h.isotropic x)
  exact ⟨k, fun x => by rw [h.flux_eq x, hk x]⟩

end PhysicsMath.ContinuumMechanics.Thermodynamics
