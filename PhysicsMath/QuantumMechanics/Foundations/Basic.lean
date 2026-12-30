module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# States, observables, expectation values

The vocabulary of quantum mechanics on a complex Hilbert space `H`. This file contains only
definitions; the physical assumptions that give them their meaning are in
`PhysicsMath.QuantumMechanics.Foundations.Postulates`.

## Restriction: bounded observables only
Observables are *bounded* self-adjoint operators `H →L[ℂ] H`. Many observables of physics are
unbounded. In particular, the canonical commutation relation `[x, p] = iħ` has no realization by
bounded operators on a nonzero Hilbert space (Wintner 1947, Wielandt 1949; proved in
`QuantumMechanics/Unbounded/Necessity.lean`), so position and momentum are not covered here. They
require operators defined on a dense domain, which are treated in `QuantumMechanics/Unbounded`.

## Main definitions
- `State H`: a pure state, given by a unit vector
- `Observable H`: a bounded self-adjoint operator
- `expectation A v`: the expectation value `⟪v, A v⟫`
- `variance A v`: the variance `‖(A - ⟨A⟩) v‖²`

## Main results
- `inner_apply_eq_expectation`: the expectation value of an observable is real
- `variance_eq`: `Var A = ⟨A²⟩ - ⟨A⟩²`

## References
- J. von Neumann, *Mathematical Foundations of Quantum Mechanics*, Ch. III
- J. J. Sakurai, *Modern Quantum Mechanics*, Ch. 1
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.QuantumMechanics.Foundations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A pure state, represented by a unit vector. Unit vectors that differ by a phase factor
describe the same physical state; this identification is not built into the type. -/
structure State (H : Type*) [NormedAddCommGroup H] where
  /-- The state vector. -/
  vec : H
  /-- The state vector is normalized. -/
  norm_vec : ‖vec‖ = 1

/-- A (bounded) observable: a bounded self-adjoint operator. -/
noncomputable abbrev Observable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :=
  selfAdjoint (H →L[ℂ] H)

/-- The expectation value `⟪v, A v⟫` of the operator `A` in the vector `v`. It is defined as the
real part; for a self-adjoint `A` nothing is lost, see `inner_apply_eq_expectation`. It has the
meaning of a mean value when `v` is a unit vector. -/
noncomputable def expectation (A : H →L[ℂ] H) (v : H) : ℝ := (⟪v, A v⟫_ℂ).re

/-- The variance `‖(A - ⟨A⟩) v‖²` of the operator `A` in the vector `v`: the mean square deviation
from the expectation value when `A` is self-adjoint and `v` is a unit vector. -/
noncomputable def variance (A : H →L[ℂ] H) (v : H) : ℝ :=
  ‖A v - (expectation A v : ℂ) • v‖ ^ 2

/-- The variance is nonnegative. -/
theorem variance_nonneg (A : H →L[ℂ] H) (v : H) : 0 ≤ variance A v := sq_nonneg _

/-- The expectation value is homogeneous for real factors. -/
theorem expectation_real_smul (A : H →L[ℂ] H) (c : ℝ) (v : H) :
    expectation ((c : ℂ) • A) v = c * expectation A v := by
  rw [expectation, _root_.smul_apply, inner_smul_right, Complex.re_ofReal_mul, expectation]

/-- `Var (c A) = c² Var A` for a real factor `c`. -/
theorem variance_real_smul (A : H →L[ℂ] H) (c : ℝ) (v : H) :
    variance ((c : ℂ) • A) v = c ^ 2 * variance A v := by
  rw [variance, expectation_real_smul, _root_.smul_apply, Complex.ofReal_mul, ← smul_smul,
    ← smul_sub, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, variance]

variable [CompleteSpace H]

/-- **The expectation value of an observable is real**: `⟪v, A v⟫` equals its real part. -/
theorem inner_apply_eq_expectation (A : Observable H) (v : H) :
    ⟪v, (A : H →L[ℂ] H) v⟫_ℂ = (expectation (A : H →L[ℂ] H) v : ℂ) :=
  (A.2.isSymmetric.coe_re_inner_self_apply v).symm

/-- In a unit vector, the variance of an observable is `⟨A²⟩ - ⟨A⟩²`. -/
theorem variance_eq (A : Observable H) (ψ : State H) :
    variance (A : H →L[ℂ] H) ψ.vec
      = expectation ((A : H →L[ℂ] H) * (A : H →L[ℂ] H)) ψ.vec
        - expectation (A : H →L[ℂ] H) ψ.vec ^ 2 := by
  have hsymm : ∀ x y : H, ⟪(A : H →L[ℂ] H) x, y⟫_ℂ = ⟪x, (A : H →L[ℂ] H) y⟫_ℂ :=
    fun x y => A.2.isSymmetric x y
  have hsq : expectation ((A : H →L[ℂ] H) * (A : H →L[ℂ] H)) ψ.vec
      = ‖(A : H →L[ℂ] H) ψ.vec‖ ^ 2 := by
    rw [expectation, mul_apply_eq_comp, ← hsymm]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hre : (⟪(A : H →L[ℂ] H) ψ.vec,
      (expectation (A : H →L[ℂ] H) ψ.vec : ℂ) • ψ.vec⟫_ℂ).re
      = expectation (A : H →L[ℂ] H) ψ.vec ^ 2 := by
    rw [inner_smul_right, hsymm, inner_apply_eq_expectation, ← Complex.ofReal_mul,
      Complex.ofReal_re, sq]
  rw [variance, hsq, @norm_sub_sq ℂ, RCLike.re_to_complex, hre, norm_smul, ψ.norm_vec,
    Complex.norm_real, mul_one, Real.norm_eq_abs, sq_abs]
  ring

end PhysicsMath.QuantumMechanics.Foundations
