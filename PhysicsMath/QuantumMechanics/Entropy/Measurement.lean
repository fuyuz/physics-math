module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import PhysicsMath.QuantumMechanics.Entropy.Relative
public import PhysicsMath.QuantumMechanics.Foundations.Measurement

/-!
# Measurements and concavity

A measurement cannot lower the entropy. The outcomes of a measurement in an orthonormal basis have
a Shannon entropy of at least `S(ρ)`, and a projective measurement whose result is ignored does not
lower the von Neumann entropy. Together with the first fact this gives the concavity of `S`: mixing
states does not lower the entropy.

The probabilities of the outcomes are `Tr (ρ P i)`, which follows from the Born rule (see
`MixedStates/Born`). The state after a measurement whose result is ignored is **defined** here as
`∑ i, P i ρ P i` (Lüders' rule). That real measurements change the state in this way is the
projection postulate, which is not among the postulates of this project; the theorem about
`ignoreOutcome` is a statement about this operator.

## Restriction: finite dimensions
The Hilbert space is finite-dimensional.

## Main definitions
- `outcomeProb ρ b i`: the probability `⟪b i, ρ b i⟫` of the outcome `i`
- `ignoreOutcome M ρ`: `∑ i, P i ρ P i`

## Main results
- `vonNeumannEntropy_le_entropy_outcomeProb`: the Shannon entropy of the outcomes is at least
  `S(ρ)`
- `vonNeumannEntropy_le_ignoreOutcome`: ignoring the result of a measurement does not lower `S`
- `sum_mul_vonNeumannEntropy_le_mix`: `S` is concave

## References
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §11.3
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder
open Real InnerProductSpace

namespace PhysicsMath.QuantumMechanics.Entropy

open Foundations MixedStates MixedStates.DensityOperator StatisticalMechanics.Canonical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The probability `⟪b i, ρ b i⟫` of the outcome `i` of a measurement in the orthonormal basis
`b`. -/
noncomputable def outcomeProb (ρ : DensityOperator H) (b : OrthonormalBasis ι ℂ H) (i : ι) : ℝ :=
  (⟪b i, ρ.op (b i)⟫_ℂ).re

omit [CompleteSpace H] in
/-- It is the expectation value of the projection `|b i⟩⟨b i|`, as the Born rule demands. -/
theorem outcomeProb_eq_expectation (ρ : DensityOperator H) (b : OrthonormalBasis ι ℂ H) (i : ι) :
    outcomeProb ρ b i = ρ.expectation (rankOne ℂ (b i) (b i)) := by
  rw [outcomeProb, DensityOperator.expectation, tr_mul_rankOne]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
/-- The probabilities of the outcomes form a probability distribution. -/
theorem isDistribution_outcomeProb (ρ : DensityOperator H) (b : OrthonormalBasis ι ℂ H) :
    IsDistribution (outcomeProb ρ b) := by
  refine ⟨fun i => ρ.isPositive.re_inner_nonneg_right (b i), ?_⟩
  simp only [outcomeProb]
  rw [← Complex.re_sum, ← tr_eq_sum_inner b, ρ.tr_op, Complex.one_re]

omit [CompleteSpace H] in
/-- `⟪v, ρ v⟫ = ∑ j, λⱼ |⟪eⱼ, v⟫|²`. -/
theorem re_inner_op_eq_sum (ρ : DensityOperator H) (v : H) :
    (⟪v, ρ.op v⟫_ℂ).re
      = ∑ j, ‖⟪ρ.eigenvectorBasis j, v⟫_ℂ‖ ^ 2 * ρ.eigenvalues j := by
  rw [← ρ.eigenvectorBasis.sum_inner_mul_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_eigenvectorBasis_op, ← inner_conj_symm v, mul_left_comm, Complex.conj_mul',
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]

omit [CompleteSpace H] in
/-- **The Shannon entropy of the outcomes of a measurement is at least the von Neumann
entropy.** -/
theorem vonNeumannEntropy_le_entropy_outcomeProb (ρ : DensityOperator H)
    (b : OrthonormalBasis ι ℂ H) : vonNeumannEntropy ρ ≤ entropy (outcomeProb ρ b) := by
  have hrow : ∀ i, ∑ j, ‖⟪ρ.eigenvectorBasis j, b i⟫_ℂ‖ ^ 2 = 1 := fun i => by
    rw [ρ.eigenvectorBasis.sum_sq_norm_inner_right, b.norm_eq_one, one_pow]
  have hcol : ∀ j, ∑ i, ‖⟪ρ.eigenvectorBasis j, b i⟫_ℂ‖ ^ 2 = 1 := fun j => by
    rw [b.sum_sq_norm_inner_left, ρ.eigenvectorBasis.norm_eq_one, one_pow]
  have h : ∀ i, ∑ j, ‖⟪ρ.eigenvectorBasis j, b i⟫_ℂ‖ ^ 2 * negMulLog (ρ.eigenvalues j)
      ≤ negMulLog (outcomeProb ρ b i) := fun i => by
    have := concaveOn_negMulLog.le_map_sum (t := Finset.univ)
      (w := fun j => ‖⟪ρ.eigenvectorBasis j, b i⟫_ℂ‖ ^ 2) (p := ρ.eigenvalues)
      (fun _ _ => sq_nonneg _) (hrow i) (fun j _ => ρ.eigenvalues_nonneg j)
    simp only [smul_eq_mul] at this
    rwa [outcomeProb, re_inner_op_eq_sum]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => h i)
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hcol, one_mul]
  rfl

omit [CompleteSpace H] in
/-- **The von Neumann entropy is concave**: mixing states does not lower the entropy. -/
theorem sum_mul_vonNeumannEntropy_le_mix (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1)
    (ρ : κ → DensityOperator H) :
    ∑ k, w k * vonNeumannEntropy (ρ k) ≤ vonNeumannEntropy (mix w hw hsum ρ) := by
  set σ := mix w hw hsum ρ with hσ
  have hout : ∀ i, outcomeProb σ σ.eigenvectorBasis i
      = ∑ k, w k * outcomeProb (ρ k) σ.eigenvectorBasis i := fun i => by
    simp only [outcomeProb_eq_expectation]
    rw [hσ, expectation_mix]
  have heig : outcomeProb σ σ.eigenvectorBasis = σ.eigenvalues := funext fun i => by
    rw [outcomeProb, σ.op_apply_eigenvectorBasis, inner_smul_right, inner_self_eq_norm_sq_to_K,
      σ.eigenvectorBasis.norm_eq_one]
    simp
  calc ∑ k, w k * vonNeumannEntropy (ρ k)
      ≤ ∑ k, w k * entropy (outcomeProb (ρ k) σ.eigenvectorBasis) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
          (vonNeumannEntropy_le_entropy_outcomeProb _ _) (hw k)
    _ = ∑ i, ∑ k, w k * negMulLog (outcomeProb (ρ k) σ.eigenvectorBasis i) := by
        simp only [entropy, Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ i, negMulLog (σ.eigenvalues i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← heig, hout]
        have := concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := w)
          (p := fun k => outcomeProb (ρ k) σ.eigenvectorBasis i) (fun k _ => hw k) hsum
          (fun k _ => (isDistribution_outcomeProb (ρ k) _).nonneg i)
        simpa only [smul_eq_mul] using this
    _ = vonNeumannEntropy σ := rfl

/-! ### Ignoring the result of a projective measurement -/

variable (M : ProjectiveMeasurement H ι)

/-- The state `∑ i, P i ρ P i` after a projective measurement whose result is ignored. -/
noncomputable def ignoreOutcome (ρ : DensityOperator H) : DensityOperator H where
  op := ∑ i, M.proj i * ρ.op * M.proj i
  isPositive := ContinuousLinearMap.isPositive_sum _ fun i _ => by
    have h := ρ.isPositive.adjoint_conj (M.proj i)
    rw [← ContinuousLinearMap.star_eq_adjoint,
      (M.isStarProjection i).isSelfAdjoint.star_eq] at h
    exact h
  tr_op := by
    have h : ∀ i, tr (M.proj i * ρ.op * M.proj i) = tr (ρ.op * M.proj i) := fun i => by
      rw [tr_mul_comm, ← mul_assoc, (M.isStarProjection i).isIdempotentElem.eq, tr_mul_comm]
    rw [tr_sum]
    simp only [h]
    rw [← tr_sum, ← Finset.mul_sum, M.sum_proj, mul_one, ρ.tr_op]

omit [FiniteDimensional ℂ H] in
/-- An operator that commutes with all projections has the same expectation value before and after
the measurement. -/
theorem tr_ignoreOutcome_mul (ρ : DensityOperator H) {A : H →L[ℂ] H}
    (hA : ∀ i, Commute (M.proj i) A) :
    tr ((ignoreOutcome M ρ).op * A) = tr (ρ.op * A) := by
  have h : ∀ i, tr (M.proj i * ρ.op * M.proj i * A) = tr (ρ.op * (A * M.proj i)) := fun i => by
    rw [mul_assoc, (hA i).eq, mul_assoc, tr_mul_comm, mul_assoc, mul_assoc,
      (M.isStarProjection i).isIdempotentElem.eq]
  simp only [ignoreOutcome, Finset.sum_mul, tr_sum, h]
  rw [← tr_sum, ← Finset.mul_sum, ← Finset.mul_sum, M.sum_proj, mul_one]

omit [FiniteDimensional ℂ H] in
/-- The state after the measurement commutes with the projections. -/
theorem commute_proj_ignoreOutcome (ρ : DensityOperator H) (i : ι) :
    Commute (M.proj i) (ignoreOutcome M ρ).op := by
  classical
  have horth : ∀ j k, j ≠ k → M.proj j * M.proj k = 0 := fun j k h =>
    ContinuousLinearMap.ext fun v => M.proj_apply_proj_of_ne h v
  have hidem := (M.isStarProjection i).isIdempotentElem.eq
  have h1 : M.proj i * (ignoreOutcome M ρ).op = M.proj i * ρ.op * M.proj i := by
    simp only [ignoreOutcome, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [horth i j hj.symm]; simp)
      (fun h => absurd (Finset.mem_univ i) h), hidem]
  have h2 : (ignoreOutcome M ρ).op * M.proj i = M.proj i * ρ.op * M.proj i := by
    simp only [ignoreOutcome, Finset.sum_mul]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [mul_assoc, horth j i hj, mul_zero])
      (fun h => absurd (Finset.mem_univ i) h), mul_assoc, hidem]
  exact h1.trans h2.symm

/-- The state before the measurement is supported on the state after it. -/
theorem supportedOn_ignoreOutcome (ρ : DensityOperator H) :
    SupportedOn ρ (ignoreOutcome M ρ) := by
  intro v hv
  have hsymm : ∀ i x y, ⟪M.proj i x, y⟫_ℂ = ⟪x, M.proj i y⟫_ℂ := fun i =>
    (M.isStarProjection i).isSelfAdjoint.isSymmetric
  have hsum : ∑ i, (⟪M.proj i v, ρ.op (M.proj i v)⟫_ℂ).re = 0 := by
    have h : ⟪v, (ignoreOutcome M ρ).op v⟫_ℂ
        = ∑ i, ⟪M.proj i v, ρ.op (M.proj i v)⟫_ℂ := by
      simp only [ignoreOutcome, _root_.sum_apply, inner_sum, mul_apply_eq_comp, hsymm]
    rw [← Complex.re_sum, ← h, hv, inner_zero_right, Complex.zero_re]
  have h0 : ∀ i, ρ.op (M.proj i v) = 0 := fun i => by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      ρ.isPositive.re_inner_nonneg_right (M.proj j v)).mp hsum i (Finset.mem_univ i)
    exact apply_eq_zero_of_re_inner_eq_zero ρ hi
  conv_lhs => rw [← M.sum_proj_apply v]
  rw [map_sum]
  exact Finset.sum_eq_zero fun i _ => h0 i

/-- **Ignoring the result of a projective measurement does not lower the entropy.** -/
theorem vonNeumannEntropy_le_ignoreOutcome (ρ : DensityOperator H) :
    vonNeumannEntropy ρ ≤ vonNeumannEntropy (ignoreOutcome M ρ) := by
  have h := relativeEntropy_nonneg (supportedOn_ignoreOutcome M ρ)
  have hcomm : ∀ i, Commute (M.proj i) (CFC.log (ignoreOutcome M ρ).op) := fun i =>
    (Commute.cfc_real (Commute.symm (commute_proj_ignoreOutcome M ρ i)) Real.log).symm
  rw [relativeEntropy, ← tr_ignoreOutcome_mul M ρ hcomm] at h
  rw [vonNeumannEntropy_eq_tr (ignoreOutcome M ρ)]
  linarith

end PhysicsMath.QuantumMechanics.Entropy
