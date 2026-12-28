module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import PhysicsMath.QuantumMechanics.Foundations.Basic

/-!
# Density operators

A mixed state is described by a density operator: a positive operator with trace `1`. This file
contains only definitions and their algebraic properties. No new postulate is needed for mixed
states: that `Tr (ρ P)` is a probability follows from the Born rule of pure states, see `Born`.

## Restriction: finite dimensions
The Hilbert space is finite-dimensional, so every operator has a trace. In infinite dimensions a
density operator has to be trace class, which is **not covered**.

## Main definitions
- `tr T`: the trace of an operator; `traceCLM` is the same as a continuous linear map
- `DensityOperator H`: a positive operator with trace `1`
- `DensityOperator.ofState ψ`: the density operator `|ψ⟩⟨ψ|` of a pure state
- `DensityOperator.mix`: a convex combination of density operators
- `DensityOperator.expectation ρ A`: the expectation value `Tr (ρ A)`

## Main results
- `DensityOperator.expectation_ofState`: for a pure state, `Tr (ρ A) = ⟨ψ, A ψ⟩`
- `DensityOperator.tr_mul_observable`: the expectation value of an observable is real
- `DensityOperator.expectation_nonneg`: it is not negative for a positive operator; it is linear,
  see `expectation_add`, `expectation_sub`, `expectation_smul`, `expectation_sum`
- `eq_of_tr_mul_eq`: an operator is determined by the traces `Tr (T A)`

## References
- J. von Neumann, *Mathematical Foundations of Quantum Mechanics*, Ch. IV
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §2.4
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate ComplexOrder

namespace PhysicsMath.QuantumMechanics.MixedStates

open Foundations InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The trace of an operator on a finite-dimensional space. -/
noncomputable def tr (T : H →L[ℂ] H) : ℂ := LinearMap.trace ℂ H (T : H →ₗ[ℂ] H)

/-- The trace is cyclic: `Tr (S T) = Tr (T S)`. -/
theorem tr_mul_comm (S T : H →L[ℂ] H) : tr (S * T) = tr (T * S) :=
  LinearMap.trace_mul_comm ℂ (S : H →ₗ[ℂ] H) (T : H →ₗ[ℂ] H)

/-- The trace is additive over finite sums. -/
theorem tr_sum {ι : Type*} (s : Finset ι) (T : ι → H →L[ℂ] H) :
    tr (∑ i ∈ s, T i) = ∑ i ∈ s, tr (T i) := by
  simp [tr]

/-- The trace is homogeneous. -/
theorem tr_smul (c : ℂ) (T : H →L[ℂ] H) : tr (c • T) = c * tr T := by
  simp [tr]

variable [FiniteDimensional ℂ H]

/-- The trace as a continuous linear map. -/
noncomputable def traceCLM : (H →L[ℂ] H) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (LinearMap.trace ℂ H ∘ₗ ContinuousLinearMap.coeLM ℂ)

theorem traceCLM_apply (A : H →L[ℂ] H) : traceCLM A = tr A := rfl

/-- `Tr (|x⟩⟨y|) = ⟨y, x⟩`. -/
theorem tr_rankOne (x y : H) : tr (rankOne ℂ x y) = ⟪y, x⟫_ℂ :=
  InnerProductSpace.trace_rankOne x y

/-- `Tr (T |x⟩⟨y|) = ⟨y, T x⟩`. -/
theorem tr_mul_rankOne (T : H →L[ℂ] H) (x y : H) : tr (T * rankOne ℂ x y) = ⟪y, T x⟫_ℂ := by
  rw [ContinuousLinearMap.mul_def, comp_rankOne, tr_rankOne]

/-- An operator is determined by the traces of its products with all operators. -/
theorem eq_of_tr_mul_eq {S T : H →L[ℂ] H} (h : ∀ A : H →L[ℂ] H, tr (S * A) = tr (T * A)) :
    S = T := by
  refine ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
  rw [← tr_mul_rankOne, ← tr_mul_rankOne, h]

/-- The trace of the adjoint is the complex conjugate of the trace. -/
theorem tr_star [CompleteSpace H] (T : H →L[ℂ] H) : tr (star T) = conj (tr T) := by
  have b := stdOrthonormalBasis ℂ H
  rw [tr, tr, LinearMap.trace_eq_sum_inner _ b, LinearMap.trace_eq_sum_inner _ b, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    inner_conj_symm]

/-- A density operator: a positive operator with trace `1`. It describes a state that may be
mixed. -/
@[ext]
structure DensityOperator (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- The operator `ρ`. -/
  op : H →L[ℂ] H
  /-- `ρ` is positive: self-adjoint with `⟪v, ρ v⟫ ≥ 0`. -/
  isPositive : op.IsPositive
  /-- `ρ` has trace `1`: the total probability is `1`. -/
  tr_op : tr op = 1

namespace DensityOperator

/-- The expectation value `Tr (ρ A)`. It is defined as the real part; for a self-adjoint `A`
nothing is lost, see `tr_mul_observable`. -/
noncomputable def expectation (ρ : DensityOperator H) (A : H →L[ℂ] H) : ℝ := (tr (ρ.op * A)).re

/-- The density operator `|ψ⟩⟨ψ|` of the pure state `ψ`. -/
noncomputable def ofState (ψ : State H) : DensityOperator H where
  op := rankOne ℂ ψ.vec ψ.vec
  isPositive := isPositive_rankOne_self _
  tr_op := by
    rw [tr_rankOne, inner_self_eq_norm_sq_to_K, ψ.norm_vec]
    simp

/-- The convex combination `∑ k, w k • ρ k`: the state of an ensemble in which the state `ρ k` is
prepared with probability `w k`. -/
noncomputable def mix {κ : Type*} [Fintype κ] (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hsum : ∑ k, w k = 1) (ρ : κ → DensityOperator H) : DensityOperator H where
  op := ∑ k, (w k : ℂ) • (ρ k).op
  isPositive := ContinuousLinearMap.isPositive_sum _ fun k _ =>
    (ρ k).isPositive.smul_of_nonneg (Complex.zero_le_real.mpr (hw k))
  tr_op := by
    simp only [tr_sum, tr_smul, tr_op, mul_one]
    exact_mod_cast hsum

omit [FiniteDimensional ℂ H] in
/-- The expectation value of an ensemble is the weighted mean of the expectation values. -/
theorem expectation_mix {κ : Type*} [Fintype κ] (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hsum : ∑ k, w k = 1) (ρ : κ → DensityOperator H) (A : H →L[ℂ] H) :
    (mix w hw hsum ρ).expectation A = ∑ k, w k * (ρ k).expectation A := by
  simp only [expectation, mix, Finset.sum_mul, smul_mul_assoc, tr_sum, tr_smul, Complex.re_sum,
    Complex.re_ofReal_mul]

/-- For a pure state, `Tr (ρ A) = ⟨ψ, A ψ⟩`. -/
theorem tr_ofState_mul (ψ : State H) (A : H →L[ℂ] H) :
    tr ((ofState ψ).op * A) = ⟪ψ.vec, A ψ.vec⟫_ℂ := by
  rw [tr_mul_comm]
  exact tr_mul_rankOne A _ _

/-- The expectation value of the density operator of a pure state is the expectation value of the
state vector. -/
theorem expectation_ofState (ψ : State H) (A : H →L[ℂ] H) :
    (ofState ψ).expectation A = Foundations.expectation A ψ.vec := by
  rw [expectation, tr_ofState_mul, Foundations.expectation]

/-- **The expectation value of an observable is real**: `Tr (ρ A)` equals its real part. -/
theorem tr_mul_observable [CompleteSpace H] (ρ : DensityOperator H) (A : Observable H) :
    tr (ρ.op * (A : H →L[ℂ] H)) = (ρ.expectation A : ℂ) := by
  refine (Complex.conj_eq_iff_re.mp ?_).symm
  rw [← tr_star, star_mul, selfAdjoint.star_val_eq, ρ.isPositive.isSelfAdjoint.star_eq,
    tr_mul_comm]

omit [FiniteDimensional ℂ H] in
/-- The expectation value of a positive operator in a density operator is nonnegative. -/
theorem expectation_nonneg [CompleteSpace H] (ρ : DensityOperator H)
    {T : H →L[ℂ] H} (hT : 0 ≤ T) : 0 ≤ ρ.expectation T := by
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hT
  have h : tr (ρ.op * (star S * S)) = tr (S * ρ.op * star S) := by
    rw [← mul_assoc, tr_mul_comm, mul_assoc]
  have hpos : (S * ρ.op * star S).IsPositive := by
    have := ρ.isPositive.conj_adjoint S
    rwa [← ContinuousLinearMap.star_eq_adjoint] at this
  rw [expectation, h]
  exact (Complex.nonneg_iff.mp
    (ContinuousLinearMap.isPositive_toLinearMap_iff _ |>.mpr hpos).trace_nonneg).1

omit [FiniteDimensional ℂ H] in
/-- The expectation value is additive. -/
theorem expectation_add (ρ : DensityOperator H) (S T : H →L[ℂ] H) :
    ρ.expectation (S + T) = ρ.expectation S + ρ.expectation T := by
  simp [expectation, tr, mul_add]

omit [FiniteDimensional ℂ H] in
/-- The expectation value respects differences. -/
theorem expectation_sub (ρ : DensityOperator H) (S T : H →L[ℂ] H) :
    ρ.expectation (S - T) = ρ.expectation S - ρ.expectation T := by
  simp [expectation, tr, mul_sub]

omit [FiniteDimensional ℂ H] in
/-- The expectation value is homogeneous for real factors. -/
theorem expectation_smul (ρ : DensityOperator H) (c : ℝ) (T : H →L[ℂ] H) :
    ρ.expectation ((c : ℂ) • T) = c * ρ.expectation T := by
  simp [expectation, tr]

omit [FiniteDimensional ℂ H] in
/-- The expectation value of a finite sum. -/
theorem expectation_sum (ρ : DensityOperator H) {ι : Type*} (s : Finset ι)
    (T : ι → H →L[ℂ] H) : ρ.expectation (∑ i ∈ s, T i) = ∑ i ∈ s, ρ.expectation (T i) := by
  simp [expectation, Finset.mul_sum, tr_sum]

omit [FiniteDimensional ℂ H] in
/-- The expectation value of `1` is `1`. -/
theorem expectation_one (ρ : DensityOperator H) : ρ.expectation 1 = 1 := by
  simp [expectation, ρ.tr_op]

end DensityOperator

end PhysicsMath.QuantumMechanics.MixedStates
