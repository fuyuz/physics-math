module

public import PhysicsMath.QuantumMechanics.MixedStates.Basic

/-!
# Purity

The purity `Tr (ρ²)` of a density operator is at most `1`, and equals `1` exactly for pure states.

## Main definitions
- `DensityOperator.purity ρ`: `Tr (ρ²)`
- `DensityOperator.IsPure ρ`: `ρ` is the density operator of a state vector

## Main results
- `DensityOperator.tr_op_mul_op`: `Tr (ρ²)` is the sum of the squares of the eigenvalues
- `DensityOperator.purity_le_one`
- `DensityOperator.norm_op_le_one`: a density operator has norm at most `1`
- `DensityOperator.purity_eq_one_iff`

## References
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §2.4
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder

namespace PhysicsMath.QuantumMechanics.MixedStates.DensityOperator

open Foundations InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
variable (ρ : DensityOperator H)

/-- The purity `Tr (ρ²)`. It is real, see `tr_op_mul_op`. -/
noncomputable def purity : ℝ := (tr (ρ.op * ρ.op)).re

/-- A density operator is pure if it is `|ψ⟩⟨ψ|` for a state `ψ`. -/
def IsPure : Prop := ∃ ψ : State H, ρ = ofState ψ

omit [FiniteDimensional ℂ H] in
/-- A density operator is a symmetric linear map. -/
theorem isSymmetric : (ρ.op : H →ₗ[ℂ] H).IsSymmetric := ρ.isPositive.isSymmetric

/-- The eigenvalues of `ρ`, with multiplicity. They are the probabilities of the eigenvectors. -/
noncomputable def eigenvalues : Fin (Module.finrank ℂ H) → ℝ := ρ.isSymmetric.eigenvalues rfl

/-- An orthonormal basis of eigenvectors of `ρ`. -/
noncomputable def eigenvectorBasis : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H :=
  ρ.isSymmetric.eigenvectorBasis rfl

/-- `ρ bᵢ = λᵢ bᵢ`. -/
theorem op_apply_eigenvectorBasis (i : Fin (Module.finrank ℂ H)) :
    ρ.op (ρ.eigenvectorBasis i) = (ρ.eigenvalues i : ℂ) • ρ.eigenvectorBasis i :=
  ρ.isSymmetric.apply_eigenvectorBasis rfl i

/-- The eigenvalues are nonnegative. -/
theorem eigenvalues_nonneg (i : Fin (Module.finrank ℂ H)) : 0 ≤ ρ.eigenvalues i :=
  ρ.isPositive.toLinearMap.nonneg_eigenvalues rfl i

/-- The eigenvalues add up to `1`. -/
theorem sum_eigenvalues : ∑ i, ρ.eigenvalues i = 1 := by
  have h := ρ.isSymmetric.trace_eq_sum_eigenvalues rfl
  rw [show LinearMap.trace ℂ H (ρ.op : H →ₗ[ℂ] H) = 1 from ρ.tr_op] at h
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_one]
  exact h.symm

/-- Each eigenvalue is at most `1`. -/
theorem eigenvalues_le_one (i : Fin (Module.finrank ℂ H)) : ρ.eigenvalues i ≤ 1 :=
  ρ.sum_eigenvalues ▸ Finset.single_le_sum (fun j _ => ρ.eigenvalues_nonneg j)
    (Finset.mem_univ i)

/-- A density operator has norm at most `1`. -/
theorem norm_op_le_one : ‖ρ.op‖ ≤ 1 := by
  refine ρ.op.opNorm_le_bound zero_le_one fun x => ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← ρ.eigenvectorBasis.sum_sq_norm_inner_right (ρ.op x),
    ← ρ.eigenvectorBasis.sum_sq_norm_inner_right x]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : ⟪ρ.eigenvectorBasis i, ρ.op x⟫_ℂ
      = (ρ.eigenvalues i : ℂ) * ⟪ρ.eigenvectorBasis i, x⟫_ℂ := by
    rw [show ⟪ρ.eigenvectorBasis i, ρ.op x⟫_ℂ = ⟪ρ.op (ρ.eigenvectorBasis i), x⟫_ℂ from
      (ρ.isSymmetric _ _).symm, op_apply_eigenvectorBasis, inner_smul_left, Complex.conj_ofReal]
  rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ρ.eigenvalues_nonneg i)]
  exact pow_le_pow_left₀ (mul_nonneg (ρ.eigenvalues_nonneg i) (norm_nonneg _))
    (mul_le_of_le_one_left (norm_nonneg _) (ρ.eigenvalues_le_one i)) 2

/-- `Tr (ρ²) = ∑ i, λᵢ²`. -/
theorem tr_op_mul_op : tr (ρ.op * ρ.op) = ((∑ i, ρ.eigenvalues i ^ 2 : ℝ) : ℂ) := by
  rw [tr, LinearMap.trace_eq_sum_inner _ ρ.eigenvectorBasis, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.coe_coe, mul_apply_eq_comp, ρ.op_apply_eigenvectorBasis, map_smul,
    ρ.op_apply_eigenvectorBasis, inner_smul_right, inner_smul_right,
    inner_self_eq_norm_sq_to_K, ρ.eigenvectorBasis.norm_eq_one]
  simp [sq]

/-- The purity is the sum of the squares of the eigenvalues. -/
theorem purity_eq_sum : ρ.purity = ∑ i, ρ.eigenvalues i ^ 2 := by
  rw [purity, tr_op_mul_op, Complex.ofReal_re]

/-- **The purity is at most `1`.** -/
theorem purity_le_one : ρ.purity ≤ 1 := by
  rw [purity_eq_sum, ← ρ.sum_eigenvalues]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sq]
  exact mul_le_of_le_one_left (ρ.eigenvalues_nonneg i) (ρ.eigenvalues_le_one i)

/-- The density operator of a pure state has purity `1`. -/
theorem purity_ofState (ψ : State H) : (ofState ψ).purity = 1 := by
  rw [purity, tr_ofState_mul]
  change (⟪ψ.vec, rankOne ℂ ψ.vec ψ.vec ψ.vec⟫_ℂ).re = 1
  rw [rankOne_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, ψ.norm_vec]
  simp

/-- A density operator of purity `1` is pure. -/
theorem isPure_of_purity_eq_one (h : ρ.purity = 1) : ρ.IsPure := by
  have hzero : ∑ i, ρ.eigenvalues i * (1 - ρ.eigenvalues i) = 0 := by
    simp only [mul_sub, mul_one, ← sq, Finset.sum_sub_distrib]
    rw [ρ.sum_eigenvalues, ← ρ.purity_eq_sum, h, sub_self]
  have h01 : ∀ i, ρ.eigenvalues i = 0 ∨ ρ.eigenvalues i = 1 := fun i => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (ρ.eigenvalues_nonneg j)
      (sub_nonneg.mpr (ρ.eigenvalues_le_one j))).mp hzero i (Finset.mem_univ i)
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  obtain ⟨k, hk⟩ : ∃ k, ρ.eigenvalues k = 1 := by
    by_contra hne
    push Not at hne
    have := ρ.sum_eigenvalues
    rw [Finset.sum_eq_zero fun i _ => (h01 i).resolve_right (hne i)] at this
    exact zero_ne_one this
  have hother : ∀ j, j ≠ k → ρ.eigenvalues j = 0 := fun j hj => by
    classical
    have hsum := ρ.sum_eigenvalues
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), hk, add_eq_right,
      Finset.sum_eq_zero_iff_of_nonneg fun i _ => ρ.eigenvalues_nonneg i] at hsum
    exact hsum j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  refine ⟨⟨ρ.eigenvectorBasis k, ρ.eigenvectorBasis.norm_eq_one k⟩, DensityOperator.ext ?_⟩
  refine ContinuousLinearMap.coe_inj.mp (ρ.eigenvectorBasis.toBasis.ext fun j => ?_)
  change ρ.op (ρ.eigenvectorBasis.toBasis j)
    = rankOne ℂ (ρ.eigenvectorBasis k) (ρ.eigenvectorBasis k) (ρ.eigenvectorBasis.toBasis j)
  rw [OrthonormalBasis.coe_toBasis, ρ.op_apply_eigenvectorBasis, rankOne_apply]
  by_cases hj : j = k
  · rw [hj, hk, inner_self_eq_norm_sq_to_K, ρ.eigenvectorBasis.norm_eq_one]
    simp
  · rw [hother j hj, ρ.eigenvectorBasis.inner_eq_zero (Ne.symm hj)]
    simp

/-- **The purity is `1` exactly for pure states.** -/
theorem purity_eq_one_iff : ρ.purity = 1 ↔ ρ.IsPure := by
  refine ⟨ρ.isPure_of_purity_eq_one, ?_⟩
  rintro ⟨ψ, rfl⟩
  exact purity_ofState ψ

end PhysicsMath.QuantumMechanics.MixedStates.DensityOperator
