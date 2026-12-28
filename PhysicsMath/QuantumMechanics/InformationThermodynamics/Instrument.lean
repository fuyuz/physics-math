module

public import PhysicsMath.Mathematics.AdjointComposition
public import PhysicsMath.QuantumMechanics.Information.Holevo

/-!
# Measurements with one Kraus operator per outcome, and the information they gain

A measurement is described by operators `M k` with `∑ M k† M k = 1`. The outcome `k` occurs with
the probability `p k = Tr (M k ρ M k†)`, and the state after it is `ρ k = M k ρ M k† / p k`. The
**information gain** `I = S(ρ) - ∑ p k S(ρ k)` satisfies `0 ≤ I ≤ H(p)`.

## Physical assumptions
No postulate is added. That an apparatus changes the state by `M k ρ M k† / p k` is **part of the
description of the apparatus** (of the input `KrausMeasurement`), just as a Hamiltonian is part of
the description of a system. It is not derived here, and `Channels/Measurement` does not derive it
either: the theorems are about the states defined by this formula. That `p k` is the probability of
the outcome is the Born rule.

## Restriction
Finite dimensions, finitely many outcomes, exactly **one** Kraus operator per outcome. With several
operators per outcome `I` can be negative.

## Main definitions
- `KrausMeasurement H μ`: the operators `M k`
- `prob`, `postState`: `p k` and `ρ k`
- `informationGain`: `I`
- `sqrtState`, `dualState`: `√ρ` and `√ρ M k† M k √ρ / p k`

## Main results
- `vonNeumannEntropy_postState`: `ρ k` and `√ρ M k† M k √ρ / p k` have the same entropy
- `sum_prob_smul_dualState`: `∑ √ρ M k† M k √ρ = ρ`
- `informationGain_nonneg`, `informationGain_le_entropy_prob`: `0 ≤ I ≤ H(p)`

## References
- H. J. Groenewold, *A problem of information gain by quantal measurements*, Int. J. Theor. Phys.
  **4**, 327 (1971)
- T. Sagawa, M. Ueda, *Second law of thermodynamics with discrete quantum feedback control*,
  Phys. Rev. Lett. **100**, 080403 (2008)
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder
open Real InnerProductSpace

namespace PhysicsMath.QuantumMechanics.InformationThermodynamics

open Foundations MixedStates MixedStates.DensityOperator Entropy Information
  StatisticalMechanics.Canonical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {μ : Type*} [Fintype μ]

/-! ### Positive operators as unnormalized states -/

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
/-- The trace of a positive operator on a finite-dimensional space is real and nonnegative, and it
vanishes only for the operator `0`. -/
theorem tr_positive [FiniteDimensional ℂ H] {T : H →L[ℂ] H} (hT : T.IsPositive) :
    tr T = ((tr T).re : ℂ) ∧ 0 ≤ (tr T).re ∧ ((tr T).re = 0 → T = 0) := by
  have hsym := hT.isSymmetric
  set b := hsym.eigenvectorBasis (n := Module.finrank ℂ H) rfl with hb
  set w := hsym.eigenvalues (n := Module.finrank ℂ H) rfl with hw
  have heig : ∀ i, T (b i) = (w i : ℂ) • b i := fun i => hsym.apply_eigenvectorBasis rfl i
  have hinner : ∀ i, ⟪b i, T (b i)⟫_ℂ = (w i : ℂ) := fun i => by
    rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, b.norm_eq_one]
    simp
  have hnn : ∀ i, 0 ≤ w i := fun i => by
    have h := hT.re_inner_nonneg_right (b i)
    rwa [hinner] at h
  have htr : tr T = ((∑ i, w i : ℝ) : ℂ) := by
    rw [tr_eq_sum_inner b, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => hinner i
  have hre : (tr T).re = ∑ i, w i := by rw [htr, Complex.ofReal_re]
  refine ⟨by rw [hre, htr], by rw [hre]; exact Finset.sum_nonneg fun i _ => hnn i, fun h0 => ?_⟩
  rw [hre, Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i] at h0
  refine op_eq_of_apply b fun i => ?_
  rw [heig, h0 i (Finset.mem_univ i), Complex.ofReal_zero, zero_smul, zero_apply]

/-- The state `T / Tr T` of a positive operator, and `ρ₀` if `Tr T = 0`. -/
noncomputable def normalizeState (T : H →L[ℂ] H) (hT : T.IsPositive) (ρ₀ : DensityOperator H) :
    DensityOperator H :=
  if h : 0 < (tr T).re then
    { op := ((tr T).re : ℂ)⁻¹ • T
      isPositive := hT.smul_of_nonneg (by
        rw [← Complex.ofReal_inv]
        exact Complex.zero_le_real.mpr (inv_nonneg.mpr h.le))
      tr_op := by
        have hne : ((tr T).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne'
        rw [tr_smul]
        nth_rewrite 2 [(tr_positive hT).1]
        rw [inv_mul_cancel₀ hne] }
  else ρ₀

omit [CompleteSpace H] in
/-- `Tr T • (T / Tr T) = T`, also if `Tr T = 0`. -/
theorem re_tr_smul_normalizeState (T : H →L[ℂ] H) (hT : T.IsPositive) (ρ₀ : DensityOperator H) :
    ((tr T).re : ℂ) • (normalizeState T hT ρ₀).op = T := by
  unfold normalizeState
  split_ifs with h
  · exact smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr h.ne') T
  · have h0 : (tr T).re = 0 := le_antisymm (not_lt.mp h) (tr_positive hT).2.1
    have h1 : tr (0 : H →L[ℂ] H) = 0 := by simp [tr]
    rw [(tr_positive hT).2.2 h0, h1, Complex.zero_re, Complex.ofReal_zero, zero_smul]

/-! ### The square root of a state -/

/-- The positive square root `√ρ`. -/
noncomputable def sqrtState (ρ : DensityOperator H) : H →L[ℂ] H := cfc Real.sqrt ρ.op

omit [FiniteDimensional ℂ H] in
/-- `√ρ` is self-adjoint. -/
theorem star_sqrtState (ρ : DensityOperator H) :
    star (sqrtState ρ) = sqrtState ρ :=
  (cfc_predicate Real.sqrt ρ.op : IsSelfAdjoint (sqrtState ρ)).star_eq

/-- `√ρ √ρ = ρ`. -/
theorem sqrtState_mul_self (ρ : DensityOperator H) : sqrtState ρ * sqrtState ρ = ρ.op := by
  refine op_eq_of_apply ρ.eigenvectorBasis fun i => ?_
  have h : sqrtState ρ (ρ.eigenvectorBasis i)
      = (√(ρ.eigenvalues i) : ℂ) • ρ.eigenvectorBasis i :=
    cfc_apply_eigenvector ρ.isPositive.isSelfAdjoint (ρ.op_apply_eigenvectorBasis i) Real.sqrt
  rw [mul_apply_eq_comp, h, map_smul, h, smul_smul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (ρ.eigenvalues_nonneg i), ρ.op_apply_eigenvectorBasis]

/-! ### Measurements -/

variable (H μ) in
/-- A measurement with the Kraus operator `M k` for the outcome `k`. -/
structure KrausMeasurement where
  /-- The Kraus operator of the outcome `k`. -/
  op : μ → H →L[ℂ] H
  /-- `∑ k, M k† M k = 1`: some outcome occurs. -/
  sum_star_mul : ∑ k, star (op k) * op k = 1

variable (M : KrausMeasurement H μ) (ρ : DensityOperator H)

/-- The unnormalized state `M k ρ M k†` after the outcome `k`. -/
noncomputable def conditionalOp (k : μ) : H →L[ℂ] H := M.op k * ρ.op * star (M.op k)

omit [FiniteDimensional ℂ H] in
/-- `M k ρ M k†` is positive. -/
theorem isPositive_conditionalOp (k : μ) : (conditionalOp M ρ k).IsPositive :=
  ρ.isPositive.conj_adjoint (M.op k)

/-- The probability `p k = Tr (M k ρ M k†)` of the outcome `k`. -/
noncomputable def prob (k : μ) : ℝ := (tr (conditionalOp M ρ k)).re

/-- The state `ρ k = M k ρ M k† / p k` after the outcome `k`. For an outcome of probability zero it
is set to `ρ`; no statement depends on this choice, since every such term has the factor `p k`. -/
noncomputable def postState (k : μ) : DensityOperator H :=
  normalizeState (conditionalOp M ρ k) (isPositive_conditionalOp M ρ k) ρ

/-- `p k • ρ k = M k ρ M k†`. -/
theorem prob_smul_postState (k : μ) :
    (prob M ρ k : ℂ) • (postState M ρ k).op = M.op k * ρ.op * star (M.op k) :=
  re_tr_smul_normalizeState _ _ _

/-- The operator `√ρ M k† M k √ρ`. -/
noncomputable def dualOp (k : μ) : H →L[ℂ] H :=
  star (M.op k * sqrtState ρ) * (M.op k * sqrtState ρ)

omit [FiniteDimensional ℂ H] in
/-- `√ρ M k† M k √ρ` is positive. -/
theorem isPositive_dualOp (k : μ) : (dualOp M ρ k).IsPositive := by
  rw [dualOp, ContinuousLinearMap.star_eq_adjoint]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self _

/-- `M k ρ M k† = A A†` with `A = M k √ρ`, while `√ρ M k† M k √ρ = A† A`. -/
theorem conditionalOp_eq (k : μ) :
    conditionalOp M ρ k = (M.op k * sqrtState ρ) * star (M.op k * sqrtState ρ) := by
  rw [conditionalOp, star_mul, star_sqrtState, ← sqrtState_mul_self ρ]
  simp only [mul_assoc]

/-- `√ρ M k† M k √ρ` has the trace `p k`. -/
theorem re_tr_dualOp (k : μ) : (tr (dualOp M ρ k)).re = prob M ρ k := by
  rw [prob, conditionalOp_eq, dualOp, tr_mul_comm]

/-- The state `√ρ M k† M k √ρ / p k` (set to `ρ` if `p k = 0`). -/
noncomputable def dualState (k : μ) : DensityOperator H :=
  normalizeState (dualOp M ρ k) (isPositive_dualOp M ρ k) ρ

/-- `p k • σ k = √ρ M k† M k √ρ`. -/
theorem prob_smul_dualState (k : μ) :
    (prob M ρ k : ℂ) • (dualState M ρ k).op = dualOp M ρ k := by
  rw [← re_tr_dualOp]
  exact re_tr_smul_normalizeState _ _ _

/-- **The states `√ρ M k† M k √ρ / p k` average to `ρ`.** -/
theorem sum_prob_smul_dualState :
    ∑ k, (prob M ρ k : ℂ) • (dualState M ρ k).op = ρ.op := by
  have h : ∀ k, dualOp M ρ k
      = sqrtState ρ * (star (M.op k) * M.op k) * sqrtState ρ := fun k => by
    rw [dualOp, star_mul, star_sqrtState]
    simp only [mul_assoc]
  simp only [prob_smul_dualState, h, ← Finset.sum_mul, ← Finset.mul_sum, M.sum_star_mul, mul_one,
    sqrtState_mul_self]

/-- The probabilities of the outcomes form a probability distribution. -/
theorem isDistribution_prob : IsDistribution (prob M ρ) := by
  refine ⟨fun k => (tr_positive (isPositive_conditionalOp M ρ k)).2.1, ?_⟩
  have h : tr (∑ k, (prob M ρ k : ℂ) • (dualState M ρ k).op) = tr ρ.op := by
    rw [sum_prob_smul_dualState]
  simp only [tr_sum, tr_smul, DensityOperator.tr_op, mul_one] at h
  exact_mod_cast h

/-- **The two states have the same entropy**: `M k ρ M k†` and `√ρ M k† M k √ρ` have the same
spectrum. -/
theorem vonNeumannEntropy_postState (k : μ) :
    vonNeumannEntropy (postState M ρ k) = vonNeumannEntropy (dualState M ρ k) := by
  have hp : (tr (dualOp M ρ k)).re = (tr (conditionalOp M ρ k)).re := re_tr_dualOp M ρ k
  by_cases h : 0 < prob M ρ k
  · have h' : 0 < (tr (conditionalOp M ρ k)).re := h
    obtain ⟨b, c, w, -, hb, hc⟩ :=
      Mathematics.exists_eigenbases_adjoint_comp (M.op k * sqrtState ρ)
    have h1 : ∀ i, (postState M ρ k).op (c i) = (((prob M ρ k)⁻¹ * w i : ℝ) : ℂ) • c i :=
      fun i => by
        rw [postState, normalizeState, dite_eq_left h']
        simp only [smul_apply]
        rw [conditionalOp_eq, hc, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
        rw [← conditionalOp_eq, prob]
    have h2 : ∀ i, (dualState M ρ k).op (b i) = (((prob M ρ k)⁻¹ * w i : ℝ) : ℂ) • b i :=
      fun i => by
        rw [dualState, normalizeState, dite_eq_left (hp ▸ h')]
        simp only [smul_apply]
        rw [dualOp, hb, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
        rw [← dualOp, hp, prob]
    rw [vonNeumannEntropy_of_apply _ c _ h1, vonNeumannEntropy_of_apply _ b _ h2]
  · have h' : ¬ 0 < (tr (conditionalOp M ρ k)).re := h
    rw [postState, dualState, normalizeState, normalizeState, dite_eq_right h',
      dite_eq_right (hp ▸ h')]

/-! ### Information gain -/

/-- The **information gain** `I = S(ρ) - ∑ p k S(ρ k)` of the measurement (also called the
QC-mutual information). -/
noncomputable def informationGain : ℝ :=
  vonNeumannEntropy ρ - ∑ k, prob M ρ k * vonNeumannEntropy (postState M ρ k)

private theorem average_dualState :
    averageState (prob M ρ) (isDistribution_prob M ρ) (dualState M ρ) = ρ :=
  DensityOperator.ext (sum_prob_smul_dualState M ρ)

/-- **The information gain is nonnegative**: `0 ≤ I`, by the concavity of the entropy. -/
theorem informationGain_nonneg : 0 ≤ informationGain M ρ := by
  have h := holevoQuantity_nonneg (prob M ρ) (isDistribution_prob M ρ) (dualState M ρ)
  rw [holevoQuantity, average_dualState] at h
  simpa only [informationGain, vonNeumannEntropy_postState] using h

/-- **The information gain is at most the Shannon entropy of the outcomes**: `I ≤ H(p)`. -/
theorem informationGain_le_entropy_prob : informationGain M ρ ≤ entropy (prob M ρ) := by
  have h := holevoQuantity_le_entropy (prob M ρ) (isDistribution_prob M ρ) (dualState M ρ)
  rw [holevoQuantity, average_dualState] at h
  simpa only [informationGain, vonNeumannEntropy_postState] using h

/-! ### No measurement -/

/-- The measurement that does nothing: one outcome with the operator `1`. -/
def trivialMeasurement : KrausMeasurement H Unit where
  op _ := 1
  sum_star_mul := by simp

omit [FiniteDimensional ℂ H] in
/-- Its outcome is certain. -/
theorem prob_trivialMeasurement (k : Unit) : prob trivialMeasurement ρ k = 1 := by
  simp [prob, conditionalOp, trivialMeasurement, ρ.tr_op]

/-- It leaves the state unchanged. -/
theorem postState_trivialMeasurement (k : Unit) : postState trivialMeasurement ρ k = ρ := by
  refine DensityOperator.ext ?_
  have h := prob_smul_postState trivialMeasurement ρ k
  rw [prob_trivialMeasurement, Complex.ofReal_one, one_smul] at h
  simpa [trivialMeasurement] using h

/-- It gains no information. -/
theorem informationGain_trivialMeasurement : informationGain trivialMeasurement ρ = 0 := by
  simp [informationGain, prob_trivialMeasurement, postState_trivialMeasurement]

end PhysicsMath.QuantumMechanics.InformationThermodynamics
