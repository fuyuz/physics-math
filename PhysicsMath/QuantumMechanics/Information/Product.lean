module

public import PhysicsMath.QuantumMechanics.Entropy.Composite

/-!
# Relative entropy of independent systems

For two independently prepared systems the relative entropies add:
`D(ρ₁ ⊗ ρ₂ ‖ σ₁ ⊗ σ₂) = D(ρ₁ ‖ σ₁) + D(ρ₂ ‖ σ₂)`, if each `ρᵢ` is supported on `σᵢ`.

Entropies are measured with the natural logarithm, in units of `k_B` (nats).

No physical assumption is made here beyond those of the density operator formalism.

## Restriction: finite dimensions
All Hilbert spaces are finite-dimensional.

## Main results
- `re_tr_op_mul_log`: `Tr (ρ log σ)` in the eigenbasis of `σ`
- `supportedOn_tprod`: products of supported states are supported
- `relativeEntropy_tprod`: additivity of the relative entropy

## References
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §11.3
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct ComplexOrder
open Real

namespace PhysicsMath.QuantumMechanics.Information

open Foundations Composite MixedStates MixedStates.DensityOperator Entropy
  StatisticalMechanics.Canonical

variable {H H₁ H₂ : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
  [CompleteSpace H₂]

/-- `Tr (ρ log σ) = ∑ j, ⟪fⱼ, ρ fⱼ⟫ log μⱼ` for the eigenvectors `fⱼ` and eigenvalues `μⱼ` of
`σ`. -/
theorem re_tr_op_mul_log (ρ σ : DensityOperator H) :
    (tr (ρ.op * CFC.log σ.op)).re
      = ∑ j, outcomeProb ρ σ.eigenvectorBasis j * log (σ.eigenvalues j) := by
  rw [tr_eq_sum_inner σ.eigenvectorBasis, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_apply_eq_comp, CFC.log, cfc_apply_eigenvector σ.isPositive.isSelfAdjoint
    (σ.op_apply_eigenvectorBasis j), map_smul, inner_smul_right, Complex.re_ofReal_mul, mul_comm,
    outcomeProb]

omit [CompleteSpace H] in
/-- If `ρ` is supported on `σ`, an eigenvector of `σ` with eigenvalue zero has probability zero in
`ρ`. -/
theorem outcomeProb_eq_zero_of_supportedOn {ρ σ : DensityOperator H} (h : SupportedOn ρ σ)
    {j : Fin (Module.finrank ℂ H)} (hj : σ.eigenvalues j = 0) :
    outcomeProb ρ σ.eigenvectorBasis j = 0 := by
  rw [outcomeProb, h _ (by rw [σ.op_apply_eigenvectorBasis, hj]; simp), inner_zero_right,
    Complex.zero_re]

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- **The product of supported states is supported**: if `ρ₁` is supported on `σ₁` and `ρ₂` on `σ₂`,
then `ρ₁ ⊗ ρ₂` is supported on `σ₁ ⊗ σ₂`. -/
theorem supportedOn_tprod {ρ₁ σ₁ : DensityOperator H₁} {ρ₂ σ₂ : DensityOperator H₂}
    (h₁ : SupportedOn ρ₁ σ₁) (h₂ : SupportedOn ρ₂ σ₂) :
    SupportedOn (tprod ρ₁ ρ₂) (tprod σ₁ σ₂) := by
  intro v hv
  set b := productEigenbasis σ₁ σ₂ with hb
  conv_lhs => rw [← b.sum_repr' v]
  rw [map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h : ⟪b k, (tprod σ₁ σ₂).op v⟫_ℂ
      = ((σ₁.eigenvalues k.1 * σ₂.eigenvalues k.2 : ℝ) : ℂ) * ⟪b k, v⟫_ℂ := by
    have := (tprod σ₁ σ₂).isPositive.isSymmetric (b k) v
    simp only [ContinuousLinearMap.coe_coe] at this
    rw [← this, hb, Entropy.tprod_apply]
    have key : ∀ (c : ℂ) (x y : H₁ ⊗[ℂ] H₂), ⟪c • x, y⟫_ℂ = starRingEnd ℂ c * ⟪x, y⟫_ℂ :=
      fun c x y => inner_smul_left x y c
    rw [key, Complex.conj_ofReal]
  rw [hv, inner_zero_right, eq_comm, mul_eq_zero, Complex.ofReal_eq_zero] at h
  rw [map_smul]
  rcases h with h | h
  · have hbk : b k = σ₁.eigenvectorBasis k.1 ⊗ₜ[ℂ] σ₂.eigenvectorBasis k.2 :=
      OrthonormalBasis.tensorProduct_apply' _ _ _
    have h0 : (tprod ρ₁ ρ₂).op (b k) = 0 := by
      rw [tprod_op, hbk, TensorProduct.mapL_tmul]
      rcases mul_eq_zero.mp h with h | h
      · rw [h₁ (σ₁.eigenvectorBasis k.1) (by rw [σ₁.op_apply_eigenvectorBasis, h]; simp),
          TensorProduct.zero_tmul]
      · rw [h₂ (σ₂.eigenvectorBasis k.2) (by rw [σ₂.op_apply_eigenvectorBasis, h]; simp),
          TensorProduct.tmul_zero]
    rw [h0, smul_zero]
  · rw [h, zero_smul]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
/-- The expectation value `⟪v, ρ v⟫` of a density operator is real. -/
private theorem inner_op_eq_re (ρ : DensityOperator H) (v : H) :
    ⟪v, ρ.op v⟫_ℂ = ((⟪v, ρ.op v⟫_ℂ).re : ℂ) :=
  Complex.ext (by simp)
    (by simpa using ((Complex.le_def.mp (ρ.isPositive.inner_nonneg_right v)).2).symm)

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- The probabilities of the outcomes of a product state in a product basis are the products of
those of the factors. -/
theorem outcomeProb_tprod {ι κ : Type*} [Fintype ι] [Fintype κ] (ρ₁ : DensityOperator H₁)
    (ρ₂ : DensityOperator H₂) (e : OrthonormalBasis ι ℂ H₁) (f : OrthonormalBasis κ ℂ H₂)
    (k : ι × κ) :
    outcomeProb (tprod ρ₁ ρ₂) (e.tensorProduct f) k
      = outcomeProb ρ₁ e k.1 * outcomeProb ρ₂ f k.2 := by
  rw [outcomeProb, OrthonormalBasis.tensorProduct_apply', tprod_op, TensorProduct.mapL_tmul,
    TensorProduct.inner_tmul, inner_op_eq_re ρ₁, inner_op_eq_re ρ₂, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  rfl

/-- `Tr ((ρ₁ ⊗ ρ₂) log (σ₁ ⊗ σ₂)) = Tr (ρ₁ log σ₁) + Tr (ρ₂ log σ₂)` under the support
conditions. -/
theorem re_tr_tprod_mul_log {ρ₁ σ₁ : DensityOperator H₁} {ρ₂ σ₂ : DensityOperator H₂}
    (h₁ : SupportedOn ρ₁ σ₁) (h₂ : SupportedOn ρ₂ σ₂) :
    (tr ((tprod ρ₁ ρ₂).op * CFC.log (tprod σ₁ σ₂).op)).re
      = (tr (ρ₁.op * CFC.log σ₁.op)).re + (tr (ρ₂.op * CFC.log σ₂.op)).re := by
  set p := outcomeProb ρ₁ σ₁.eigenvectorBasis with hp
  set q := outcomeProb ρ₂ σ₂.eigenvectorBasis with hq
  have hpd := isDistribution_outcomeProb ρ₁ σ₁.eigenvectorBasis
  have hqd := isDistribution_outcomeProb ρ₂ σ₂.eigenvectorBasis
  have h : (tr ((tprod ρ₁ ρ₂).op * CFC.log (tprod σ₁ σ₂).op)).re
      = ∑ k : Fin (Module.finrank ℂ H₁) × Fin (Module.finrank ℂ H₂),
          p k.1 * q k.2 * log (σ₁.eigenvalues k.1 * σ₂.eigenvalues k.2) := by
    rw [tr_eq_sum_inner (productEigenbasis σ₁ σ₂), Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_apply_eq_comp, CFC.log, cfc_apply_eigenvector
      (tprod σ₁ σ₂).isPositive.isSelfAdjoint (Entropy.tprod_apply _ _ k), map_smul]
    have key : ∀ (c : ℂ) (x y : H₁ ⊗[ℂ] H₂), ⟪x, c • y⟫_ℂ = c * ⟪x, y⟫_ℂ :=
      fun c x y => inner_smul_right x y c
    rw [key, Complex.re_ofReal_mul, mul_comm, hp, hq,
      ← outcomeProb_tprod ρ₁ ρ₂ σ₁.eigenvectorBasis σ₂.eigenvectorBasis]
    rfl
  have hlog : ∀ i j, p i * q j * log (σ₁.eigenvalues i * σ₂.eigenvalues j)
      = p i * log (σ₁.eigenvalues i) * q j + p i * (q j * log (σ₂.eigenvalues j)) := by
    intro i j
    by_cases hi : σ₁.eigenvalues i = 0
    · have : p i = 0 := outcomeProb_eq_zero_of_supportedOn h₁ hi
      simp [this]
    by_cases hj : σ₂.eigenvalues j = 0
    · have : q j = 0 := outcomeProb_eq_zero_of_supportedOn h₂ hj
      simp [this]
    rw [log_mul hi hj]
    ring
  rw [h, re_tr_op_mul_log, re_tr_op_mul_log, Fintype.sum_prod_type]
  simp only [hlog, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← hp, ← hq]
  rw [show ∑ j, q j = 1 from hqd.sum_eq_one, show ∑ i, p i = 1 from hpd.sum_eq_one, mul_one,
    one_mul]

/-- **The relative entropy of independent systems adds**:
`D(ρ₁ ⊗ ρ₂ ‖ σ₁ ⊗ σ₂) = D(ρ₁ ‖ σ₁) + D(ρ₂ ‖ σ₂)` if `ρᵢ` is supported on `σᵢ`. -/
theorem relativeEntropy_tprod {ρ₁ σ₁ : DensityOperator H₁} {ρ₂ σ₂ : DensityOperator H₂}
    (h₁ : SupportedOn ρ₁ σ₁) (h₂ : SupportedOn ρ₂ σ₂) :
    relativeEntropy (tprod ρ₁ ρ₂) (tprod σ₁ σ₂)
      = relativeEntropy ρ₁ σ₁ + relativeEntropy ρ₂ σ₂ := by
  simp only [relativeEntropy, vonNeumannEntropy_tprod, re_tr_tprod_mul_log h₁ h₂]
  ring

end PhysicsMath.QuantumMechanics.Information
