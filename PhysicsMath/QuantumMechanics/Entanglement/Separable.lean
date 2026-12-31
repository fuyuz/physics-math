module

public import PhysicsMath.QuantumMechanics.Channels.Examples.Transpose

/-!
# Separable states

Two ways to use the definition `Channels.IsSeparable` of a mixture of product states.

## Main results
- `isSeparable_of_eq_sum_tmul`: a finite mixture of product states is separable
- `exists_eq_sum_rankOne_of_isSeparable`: a separable state is a sum of projections on product
  vectors `u ⊗ v`

## References
- R. F. Werner, *Quantum states with Einstein-Podolsky-Rosen correlations admitting a
  hidden-variable model*, Phys. Rev. A 40, 4277 (1989), doi 10.1103/PhysRevA.40.4277
- P. Horodecki, *Separability criterion and inseparable mixed states with positive partial
  transposition*, Phys. Lett. A 232, 333 (1997), doi 10.1016/S0375-9601(97)00416-7
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct ComplexOrder

namespace PhysicsMath.QuantumMechanics.Entanglement

open Foundations Composite MixedStates MixedStates.DensityOperator Channels InnerProductSpace

variable {H E : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

omit [CompleteSpace H] [CompleteSpace E] in
/-- **A finite mixture of product states is separable**, whatever the labels of its members. -/
theorem isSeparable_of_eq_sum_tmul {κ : Type*} [Fintype κ] {ρ : DensityOperator (H ⊗[ℂ] E)}
    (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1) (σ : κ → DensityOperator H)
    (τ : κ → DensityOperator E)
    (h : ρ.op = ∑ k, (w k : ℂ) • ((σ k).tmul (τ k)).op) : IsSeparable ρ := by
  set e := (Fintype.equivFin κ).symm with he
  refine ⟨Fintype.card κ, fun k => w (e k), fun k => hw _, by rw [e.sum_comp w, hsum],
    fun k => σ (e k), fun k => τ (e k), DensityOperator.ext ?_⟩
  rw [h]
  exact (e.sum_comp fun k => (w k : ℂ) • ((σ k).tmul (τ k)).op).symm

omit [CompleteSpace H] [CompleteSpace E] in
/-- **A separable state is a sum of projections on product vectors.** -/
theorem exists_eq_sum_rankOne_of_isSeparable {ρ : DensityOperator (H ⊗[ℂ] E)}
    (h : IsSeparable ρ) : ∃ (ι : Type) (_ : Fintype ι) (u : ι → H) (v : ι → E),
      ρ.op = ∑ i, rankOne ℂ (u i ⊗ₜ[ℂ] v i) (u i ⊗ₜ[ℂ] v i) := by
  obtain ⟨n, w, hw, hsum, σ, τ, rfl⟩ := h
  choose a u hu using fun k =>
    ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp (σ k).isPositive
  choose b v hv using fun k =>
    ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp (τ k).isPositive
  refine ⟨Σ k, Fin (a k) × Fin (b k), inferInstance,
    fun i => ((√(w i.1) : ℝ) : ℂ) • u i.1 i.2.1, fun i => v i.1 i.2.2, ?_⟩
  change ∑ k, (w k : ℂ) • ((σ k).tmul (τ k)).op = _
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hterm : ∀ (i : Fin (a k)) (j : Fin (b k)),
      rankOne ℂ ((((√(w k) : ℝ) : ℂ) • u k i) ⊗ₜ[ℂ] v k j)
          ((((√(w k) : ℝ) : ℂ) • u k i) ⊗ₜ[ℂ] v k j)
        = (w k : ℂ) • TensorProduct.mapL (rankOne ℂ (u k i) (u k i))
            (rankOne ℂ (v k j) (v k j)) := fun i j => by
    have hs : ((√(w k) : ℝ) : ℂ) * ((√(w k) : ℝ) : ℂ) = w k := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw k)]
    rw [mapL_rankOne, ← TensorProduct.smul_tmul']
    refine ContinuousLinearMap.ext fun z => ?_
    have h : ∀ c : ℂ, ⟪c • (u k i ⊗ₜ[ℂ] v k j), z⟫_ℂ
        = starRingEnd ℂ c * ⟪u k i ⊗ₜ[ℂ] v k j, z⟫_ℂ := fun c =>
      inner_smul_left (𝕜 := ℂ) (E := H ⊗[ℂ] E) _ _ c
    rw [rankOne_apply, _root_.smul_apply, rankOne_apply, h, Complex.conj_ofReal, smul_smul,
      smul_smul, ← hs]
    ring_nf
  simp only [Fintype.sum_prod_type, hterm, ← Finset.smul_sum]
  congr 1
  change TensorProduct.mapL (σ k).op (τ k).op = _
  rw [hu k, hv k]
  refine ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' fun x y => ?_)
  simp only [ContinuousLinearMap.coe_coe, TensorProduct.mapL_tmul, _root_.sum_apply,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  exact Finset.sum_comm

end PhysicsMath.QuantumMechanics.Entanglement
