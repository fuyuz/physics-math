module

public import PhysicsMath.QuantumMechanics.Entropy.Basic

/-!
# Relative entropy and Klein's inequality

The relative entropy `D(ρ‖σ) = Tr ρ (log ρ - log σ)` measures how far the state `ρ` is from `σ`.
**Klein's inequality** says that it is never negative and vanishes only for `ρ = σ`.

## Restriction: the support of `ρ`
`D(ρ‖σ)` is infinite in mathematics if `ρ` has weight on a direction on which `σ` vanishes. In
Lean `log 0 = 0`, so `relativeEntropy` has a finite value there which has no meaning. The theorems
therefore assume `SupportedOn ρ σ`: `σ v = 0` implies `ρ v = 0`. It holds for every positive
definite `σ`.

## Main definitions
- `relativeEntropy ρ σ`: `-S(ρ) - Tr (ρ log σ)`
- `SupportedOn ρ σ`: the kernel of `σ` is contained in the kernel of `ρ`

## Main results
- `relativeEntropy_eq_tr`: it equals `Tr (ρ (log ρ - log σ))`
- `relativeEntropy_nonneg`: **Klein's inequality**
- `relativeEntropy_eq_zero_iff`: equality holds exactly for `ρ = σ`

## References
- O. Klein, *Zur quantenmechanischen Begründung des zweiten Hauptsatzes der Wärmelehre*,
  Z. Physik **72**, 767 (1931)
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §11.3
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder ComplexConjugate
open Real InnerProductSpace

namespace PhysicsMath.QuantumMechanics.Entropy

open Foundations MixedStates MixedStates.DensityOperator StatisticalMechanics.Canonical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {ρ σ : DensityOperator H}

/-- The **relative entropy** `D(ρ‖σ) = -S(ρ) - Tr (ρ log σ)`. It has its meaning when `ρ` is
supported on `σ`. -/
noncomputable def relativeEntropy (ρ σ : DensityOperator H) : ℝ :=
  -vonNeumannEntropy ρ - (tr (ρ.op * CFC.log σ.op)).re

/-- **`D(ρ‖σ) = Tr (ρ (log ρ - log σ))`**. -/
theorem relativeEntropy_eq_tr (ρ σ : DensityOperator H) :
    relativeEntropy ρ σ = (tr (ρ.op * (CFC.log ρ.op - CFC.log σ.op))).re := by
  have h : tr (ρ.op * (CFC.log ρ.op - CFC.log σ.op))
      = tr (ρ.op * CFC.log ρ.op) - tr (ρ.op * CFC.log σ.op) := by
    simp [tr, mul_sub]
  rw [relativeEntropy, vonNeumannEntropy_eq_tr, h, neg_neg, Complex.sub_re]

/-- The state `ρ` is supported on `σ`: it vanishes wherever `σ` does. -/
def SupportedOn (ρ σ : DensityOperator H) : Prop := ∀ v, σ.op v = 0 → ρ.op v = 0

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
/-- Every state is supported on a positive definite one. -/
theorem supportedOn_of_posDef (hσ : ∀ v : H, v ≠ 0 → 0 < (⟪v, σ.op v⟫_ℂ).re)
    (ρ : DensityOperator H) : SupportedOn ρ σ := fun v hv => by
  by_cases h : v = 0
  · simp [h]
  · exact absurd (hσ v h) (by simp [hv])

/-- The overlap `|⟪eᵢ, fⱼ⟫|²` of the eigenvectors of two states. -/
noncomputable def overlap (ρ σ : DensityOperator H) (i j : Fin (Module.finrank ℂ H)) : ℝ :=
  ‖⟪ρ.eigenvectorBasis i, σ.eigenvectorBasis j⟫_ℂ‖ ^ 2

omit [CompleteSpace H] in
/-- The overlaps are nonnegative. -/
theorem overlap_nonneg (ρ σ : DensityOperator H) (i j : Fin (Module.finrank ℂ H)) :
    0 ≤ overlap ρ σ i j := sq_nonneg _

omit [CompleteSpace H] in
/-- The overlaps with one eigenvector of `ρ` add up to `1`. -/
theorem sum_overlap_right (ρ σ : DensityOperator H) (i : Fin (Module.finrank ℂ H)) :
    ∑ j, overlap ρ σ i j = 1 := by
  simp only [overlap]
  rw [σ.eigenvectorBasis.sum_sq_norm_inner_left, ρ.eigenvectorBasis.norm_eq_one, one_pow]

omit [CompleteSpace H] in
/-- The overlaps with one eigenvector of `σ` add up to `1`. -/
theorem sum_overlap_left (ρ σ : DensityOperator H) (j : Fin (Module.finrank ℂ H)) :
    ∑ i, overlap ρ σ i j = 1 := by
  simp only [overlap]
  rw [ρ.eigenvectorBasis.sum_sq_norm_inner_right, σ.eigenvectorBasis.norm_eq_one, one_pow]

omit [CompleteSpace H] in
/-- `⟪eᵢ, ρ fⱼ⟫ = λᵢ ⟪eᵢ, fⱼ⟫`. -/
theorem inner_eigenvectorBasis_op (ρ : DensityOperator H) (i : Fin (Module.finrank ℂ H))
    (v : H) : ⟪ρ.eigenvectorBasis i, ρ.op v⟫_ℂ
      = (ρ.eigenvalues i : ℂ) * ⟪ρ.eigenvectorBasis i, v⟫_ℂ := by
  have := ρ.isPositive.isSymmetric (ρ.eigenvectorBasis i) v
  simp only [ContinuousLinearMap.coe_coe] at this
  rw [← this, ρ.op_apply_eigenvectorBasis, inner_smul_left, Complex.conj_ofReal]

omit [CompleteSpace H] in
/-- If `ρ` is supported on `σ`, an eigenvector of `ρ` with positive eigenvalue has no overlap with
the kernel of `σ`. -/
theorem eigenvalues_eq_zero_of_supportedOn (h : SupportedOn ρ σ) {i j : Fin (Module.finrank ℂ H)}
    (hj : σ.eigenvalues j = 0) (hij : overlap ρ σ i j ≠ 0) : ρ.eigenvalues i = 0 := by
  have h0 : ρ.op (σ.eigenvectorBasis j) = 0 :=
    h _ (by rw [σ.op_apply_eigenvectorBasis, hj]; simp)
  have h1 := inner_eigenvectorBasis_op ρ i (σ.eigenvectorBasis j)
  rw [h0, inner_zero_right, eq_comm, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact_mod_cast h1
  · exact absurd (by simp [overlap, h1]) hij

/-- `⟪eᵢ, (log σ) eᵢ⟫ = ∑ j, |⟪eᵢ, fⱼ⟫|² log μⱼ`. -/
theorem inner_log_eigenvectorBasis (ρ σ : DensityOperator H) (i : Fin (Module.finrank ℂ H)) :
    ⟪ρ.eigenvectorBasis i, CFC.log σ.op (ρ.eigenvectorBasis i)⟫_ℂ
      = ((∑ j, overlap ρ σ i j * log (σ.eigenvalues j) : ℝ) : ℂ) := by
  have hsum : CFC.log σ.op (ρ.eigenvectorBasis i)
      = ∑ j, CFC.log σ.op (⟪σ.eigenvectorBasis j, ρ.eigenvectorBasis i⟫_ℂ
          • σ.eigenvectorBasis j) := by
    rw [← map_sum, σ.eigenvectorBasis.sum_repr']
  rw [hsum, inner_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, CFC.log, cfc_apply_eigenvector σ.isPositive.isSelfAdjoint
    (σ.op_apply_eigenvectorBasis j), inner_smul_right, inner_smul_right, overlap,
    ← inner_conj_symm (σ.eigenvectorBasis j), Complex.ofReal_mul, Complex.ofReal_pow,
    ← Complex.conj_mul']
  ring

/-- The relative entropy in the eigenbases of the two states:
`D = ∑ i j, |⟪eᵢ, fⱼ⟫|² (λᵢ log λᵢ - λᵢ log μⱼ)`. -/
theorem relativeEntropy_eq_sum (ρ σ : DensityOperator H) :
    relativeEntropy ρ σ = ∑ i, ∑ j, overlap ρ σ i j *
      (ρ.eigenvalues i * log (ρ.eigenvalues i)
        - ρ.eigenvalues i * log (σ.eigenvalues j)) := by
  have h : (tr (ρ.op * CFC.log σ.op)).re
      = ∑ i, ∑ j, overlap ρ σ i j * (ρ.eigenvalues i * log (σ.eigenvalues j)) := by
    rw [tr_mul_comm, tr_eq_sum_inner ρ.eigenvectorBasis, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_apply_eq_comp, ρ.op_apply_eigenvectorBasis, map_smul, inner_smul_right,
      inner_log_eigenvectorBasis, ← Complex.ofReal_mul, Complex.ofReal_re, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hS : -vonNeumannEntropy ρ
      = ∑ i, ∑ j, overlap ρ σ i j * (ρ.eigenvalues i * log (ρ.eigenvalues i)) := by
    rw [vonNeumannEntropy, entropy, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, sum_overlap_right, one_mul, negMulLog, neg_mul, neg_neg]
  simp only [relativeEntropy, h, hS, ← Finset.sum_sub_distrib, ← mul_sub]

omit [CompleteSpace H] in
/-- The terms of the eigenvalues cancel: `∑ i j, |⟪eᵢ, fⱼ⟫|² (λᵢ - μⱼ) = 0`. -/
private theorem sum_overlap_mul_sub (ρ σ : DensityOperator H) :
    ∑ i, ∑ j, overlap ρ σ i j * (ρ.eigenvalues i - σ.eigenvalues j) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => overlap ρ σ i j * σ.eigenvalues j)]
  simp only [← Finset.sum_mul, sum_overlap_right, sum_overlap_left, one_mul,
    ρ.sum_eigenvalues, σ.sum_eigenvalues, sub_self]

private theorem sub_le_mul_log {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b = 0 → a = 0) :
    a - b ≤ a * log a - a * log b ∧ (a - b = a * log a - a * log b → a = b) := by
  rcases ha.eq_or_lt with rfl | ha
  · refine ⟨by simp [hb], fun he => ?_⟩
    simp only [zero_sub, zero_mul, sub_self, neg_eq_zero] at he
    exact he.symm
  have hb : 0 < b := hb.lt_of_ne fun hb => ha.ne' (h hb.symm)
  have key : a * log a - a * log b - (a - b) = a * (b / a - 1 - log (b / a)) := by
    rw [log_div hb.ne' ha.ne']
    field_simp
    ring
  have hnn : 0 ≤ b / a - 1 - log (b / a) := by
    linarith [log_le_sub_one_of_pos (div_pos hb ha)]
  refine ⟨by linarith [mul_nonneg ha.le hnn], fun he => ?_⟩
  by_contra hne
  have hne' : b / a ≠ 1 := fun h1 => hne ((div_eq_one_iff_eq ha.ne').mp h1).symm
  have := mul_pos ha (show 0 < b / a - 1 - log (b / a) by
    linarith [log_lt_sub_one_of_pos (div_pos hb ha) hne'])
  linarith

omit [CompleteSpace H] in
private theorem term_le (h : SupportedOn ρ σ) (i j : Fin (Module.finrank ℂ H)) :
    overlap ρ σ i j * (ρ.eigenvalues i - σ.eigenvalues j)
        ≤ overlap ρ σ i j * (ρ.eigenvalues i * log (ρ.eigenvalues i)
          - ρ.eigenvalues i * log (σ.eigenvalues j)) ∧
      (overlap ρ σ i j * (ρ.eigenvalues i - σ.eigenvalues j)
          = overlap ρ σ i j * (ρ.eigenvalues i * log (ρ.eigenvalues i)
            - ρ.eigenvalues i * log (σ.eigenvalues j)) →
        overlap ρ σ i j ≠ 0 → ρ.eigenvalues i = σ.eigenvalues j) := by
  by_cases hw : overlap ρ σ i j = 0
  · simp [hw]
  have := sub_le_mul_log (ρ.eigenvalues_nonneg i) (σ.eigenvalues_nonneg j)
    fun hj => eigenvalues_eq_zero_of_supportedOn h hj hw
  exact ⟨mul_le_mul_of_nonneg_left this.1 (overlap_nonneg _ _ _ _),
    fun he _ => this.2 (mul_left_cancel₀ hw he)⟩

/-- **Klein's inequality**: the relative entropy is nonnegative. -/
theorem relativeEntropy_nonneg (h : SupportedOn ρ σ) : 0 ≤ relativeEntropy ρ σ := by
  rw [relativeEntropy_eq_sum, ← sum_overlap_mul_sub ρ σ]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (term_le h i j).1

/-- The relative entropy of a state to itself vanishes. -/
@[simp]
theorem relativeEntropy_self (ρ : DensityOperator H) : relativeEntropy ρ ρ = 0 := by
  rw [relativeEntropy, vonNeumannEntropy_eq_tr, neg_neg, sub_self]

/-- **Equality in Klein's inequality**: `D(ρ‖σ) = 0` exactly for `ρ = σ`. -/
theorem relativeEntropy_eq_zero_iff (h : SupportedOn ρ σ) : relativeEntropy ρ σ = 0 ↔ ρ = σ := by
  refine ⟨fun h0 => ?_, fun he => he ▸ relativeEntropy_self ρ⟩
  rw [relativeEntropy_eq_sum, ← sum_overlap_mul_sub ρ σ, eq_comm,
    Finset.sum_eq_sum_iff_of_le fun i _ => Finset.sum_le_sum fun j _ => (term_le h i j).1] at h0
  have h1 : ∀ i j, overlap ρ σ i j ≠ 0 → ρ.eigenvalues i = σ.eigenvalues j := fun i j => by
    have h2 := (Finset.sum_eq_sum_iff_of_le fun j _ => (term_le h i j).1).mp
      (h0 i (Finset.mem_univ i))
    exact (term_le h i j).2 (h2 j (Finset.mem_univ j))
  refine DensityOperator.ext (op_eq_of_apply σ.eigenvectorBasis fun j => ?_)
  refine ρ.eigenvectorBasis.repr.injective (PiLp.ext fun i => ?_)
  rw [ρ.eigenvectorBasis.repr_apply_apply, ρ.eigenvectorBasis.repr_apply_apply,
    inner_eigenvectorBasis_op, σ.op_apply_eigenvectorBasis, inner_smul_right]
  by_cases hw : overlap ρ σ i j = 0
  · have : ⟪ρ.eigenvectorBasis i, σ.eigenvectorBasis j⟫_ℂ = 0 := by
      simpa [overlap] using hw
    rw [this, mul_zero, mul_zero]
  · rw [h1 i j hw]

end PhysicsMath.QuantumMechanics.Entropy
