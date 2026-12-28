module

public import PhysicsMath.QuantumFieldTheory.FockSpace.Weyl

/-!
# Factorization of correlations and uniqueness of the vacuum

If single-particle states are moved away from each other, `⟪f, U_t g⟫ → 0`, then correlations in
Fock space factorize into vacuum expectation values, and the vacuum is the only state that is
invariant under all `Γ(U_t)`.

## Physical assumptions
- None.

## Main results
- `tendsto_inner_secondQuant`: `⟪ψ, Γ(U_t) χ⟫ → ⟪ψ, Ω⟫ ⟪Ω, χ⟫`
- `eq_smul_vacuum_of_invariant`

## References
- R. Haag, D. Kastler, *An algebraic approach to quantum field theory*, J. Math. Phys. **5**,
  848 (1964)
-/

@[expose] public section

open Filter Set PhysicsMath.Mathematics
open scoped InnerProductSpace ComplexConjugate Topology

namespace PhysicsMath.QuantumFieldTheory.FockSpace

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
  {T : Type*} {l : Filter T} {U : T → 𝓗 ≃ₗᵢ[ℂ] 𝓗}

/-- **Factorization of correlations**: if `⟪f, U_t g⟫ → 0` for all `f`, `g`, then
`⟪ψ, Γ(U_t) χ⟫ → ⟪ψ, Ω⟫ ⟪Ω, χ⟫`. -/
theorem tendsto_inner_secondQuant (hU : ∀ f g, Tendsto (fun t => ⟪f, U t g⟫_ℂ) l (𝓝 0))
    (ψ χ : Fock 𝓗) :
    Tendsto (fun t => ⟪ψ, secondQuant (U t) χ⟫_ℂ) l
      (𝓝 (⟪ψ, vacuum 𝓗⟫_ℂ * ⟪vacuum 𝓗, χ⟫_ℂ)) := by
  have hg : ∀ (g : 𝓗) (ψ : Fock 𝓗),
      Tendsto (fun t => ⟪ψ, expVec (U t g)⟫_ℂ) l (𝓝 ⟪ψ, vacuum 𝓗⟫_ℂ) := by
    intro g ψ
    have h : Tendsto (fun t => innerSL ℂ (expVec (U t g)) ψ) l
        (𝓝 (innerSL ℂ (vacuum 𝓗) ψ)) := by
      refine tendsto_apply_of_dense_span (C := √(Real.exp (‖g‖ ^ 2))) (fun t => ?_)
        (dense_span_expVec 𝓗) ?_ ψ
      · rw [innerSL_apply_norm, ← Real.sqrt_sq (norm_nonneg (expVec (U t g))), norm_sq_expVec,
          (U t).norm_map]
      · rintro _ ⟨f, rfl⟩
        have h1 := (Complex.continuous_conj.tendsto _).comp
          ((Complex.continuous_exp.tendsto 0).comp (hU f g))
        rw [Complex.exp_zero, map_one] at h1
        simp only [innerSL_apply_apply, inner_vacuum_expVec]
        refine h1.congr fun t => ?_
        rw [Function.comp_apply, Function.comp_apply, ← inner_expVec, inner_conj_symm]
    have h' := (Complex.continuous_conj.tendsto _).comp h
    simp only [Function.comp_def, innerSL_apply_apply, inner_conj_symm] at h'
    exact h'
  have h : Tendsto (fun t => (innerSL ℂ ψ ∘L
        (secondQuant (U t)).toLinearIsometry.toContinuousLinearMap) χ) l
      (𝓝 ((⟪ψ, vacuum 𝓗⟫_ℂ • innerSL ℂ (vacuum 𝓗)) χ)) := by
    refine tendsto_apply_of_dense_span (C := ‖ψ‖ * 1) (fun t => ?_) (dense_span_expVec 𝓗) ?_ χ
    · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [innerSL_apply_norm]
      exact mul_le_mul_of_nonneg_left
        (secondQuant (U t)).toLinearIsometry.norm_toContinuousLinearMap_le (norm_nonneg _)
    · rintro _ ⟨g, rfl⟩
      rw [_root_.smul_apply, innerSL_apply_apply, inner_vacuum_expVec, smul_eq_mul, mul_one]
      refine (hg g ψ).congr fun t => ?_
      change _ = ⟪ψ, secondQuant (U t) (expVec g)⟫_ℂ
      rw [secondQuant_expVec]
  exact h

/-- **The vacuum is the only invariant state**: if `⟪f, U_t g⟫ → 0` for all `f`, `g`, then a
vector that is invariant under all `Γ(U_t)` is a multiple of the vacuum. -/
theorem eq_smul_vacuum_of_invariant [l.NeBot]
    (hU : ∀ f g, Tendsto (fun t => ⟪f, U t g⟫_ℂ) l (𝓝 0)) {ψ : Fock 𝓗}
    (hψ : ∀ t, secondQuant (U t) ψ = ψ) : ψ = ⟪vacuum 𝓗, ψ⟫_ℂ • vacuum 𝓗 := by
  refine ext_inner_left ℂ fun χ => ?_
  have h := tendsto_inner_secondQuant hU χ ψ
  simp only [hψ] at h
  rw [tendsto_nhds_unique tendsto_const_nhds h, inner_smul_right, mul_comm]

end PhysicsMath.QuantumFieldTheory.FockSpace
