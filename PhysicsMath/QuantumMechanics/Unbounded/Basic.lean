module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import PhysicsMath.QuantumMechanics.Foundations.Basic

/-!
# Unbounded observables

An observable that is not bounded is a self-adjoint operator defined on a dense subspace, its
domain: a `LinearPMap` `A` with `A† = A`. Expectation values and variances are defined for vectors
of the domain. This file contains only definitions and their elementary properties.

## Main definitions
- `UnboundedObservable H`: a self-adjoint `LinearPMap`
- `IsSymmetricOp A`: `⟪A x, y⟫ = ⟪x, A y⟫` on the domain
- `expectation A ψ`, `variance A ψ`: for `ψ` in the domain
- `IsEigenvalue A μ`: `A ψ = μ ψ` for a nonzero `ψ` in the domain
- `ofBounded A`: a bounded observable, seen as an unbounded one with the whole space as domain

## Main results
- `UnboundedObservable.isSymmetricOp`: self-adjoint operators are symmetric
- `expectation_ofBounded`, `variance_ofBounded`: agreement with `Foundations`

The spectral theorem for unbounded operators is in `Mathematics/SpectralTheorem.lean`, and the Born
rule for measurements with a continuum of outcomes in `QuantumMechanics/Spectral`.

## References
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* I, Ch. VIII
-/

@[expose] public section

open scoped InnerProductSpace
open LinearPMap

namespace PhysicsMath.QuantumMechanics.Unbounded

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A linear operator with domain `A.domain` is symmetric if `⟪A x, y⟫ = ⟪x, A y⟫` for all `x`, `y`
in the domain. This is weaker than being self-adjoint. -/
abbrev IsSymmetricOp (A : H →ₗ.[ℂ] H) : Prop := A.IsFormalAdjoint A

/-- The expectation value `⟪ψ, A ψ⟫` for `ψ` in the domain. It is defined as the real part; for a
symmetric `A` nothing is lost, see `inner_apply_eq_expectation`. -/
noncomputable def expectation (A : H →ₗ.[ℂ] H) (ψ : A.domain) : ℝ := (⟪(ψ : H), A ψ⟫_ℂ).re

/-- The variance `‖(A - ⟨A⟩) ψ‖²` for `ψ` in the domain. -/
noncomputable def variance (A : H →ₗ.[ℂ] H) (ψ : A.domain) : ℝ :=
  ‖A ψ - (expectation A ψ : ℂ) • (ψ : H)‖ ^ 2

/-- `μ` is an eigenvalue of `A`: `A ψ = μ ψ` for some nonzero `ψ` in the domain. -/
def IsEigenvalue (A : H →ₗ.[ℂ] H) (μ : ℂ) : Prop :=
  ∃ ψ : A.domain, (ψ : H) ≠ 0 ∧ A ψ = μ • (ψ : H)

/-- The expectation value of a symmetric operator is real. -/
theorem inner_apply_eq_expectation {A : H →ₗ.[ℂ] H} (hA : IsSymmetricOp A) (ψ : A.domain) :
    ⟪(ψ : H), A ψ⟫_ℂ = (expectation A ψ : ℂ) := by
  refine (Complex.conj_eq_iff_re.mp ?_).symm
  rw [inner_conj_symm, hA]

/-- In a unit vector, the variance of a symmetric operator is `‖A ψ‖² - ⟨A⟩²`. -/
theorem variance_eq {A : H →ₗ.[ℂ] H} (hA : IsSymmetricOp A) (ψ : A.domain) (hψ : ‖(ψ : H)‖ = 1) :
    variance A ψ = ‖A ψ‖ ^ 2 - expectation A ψ ^ 2 := by
  rw [variance, @norm_sub_sq ℂ, inner_smul_right, hA, inner_apply_eq_expectation hA,
    norm_smul, hψ, Complex.norm_real, Real.norm_eq_abs, mul_one, sq_abs, RCLike.re_to_complex,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

variable [CompleteSpace H]

/-- An observable, possibly unbounded: a self-adjoint operator with a (dense) domain. -/
abbrev UnboundedObservable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :=
  {A : H →ₗ.[ℂ] H // IsSelfAdjoint A}

/-- A self-adjoint operator is symmetric. -/
theorem UnboundedObservable.isSymmetricOp (A : UnboundedObservable H) : IsSymmetricOp A.1 := by
  have h := adjoint_isFormalAdjoint (T := A.1) A.2.dense_domain
  rwa [isSelfAdjoint_def.mp A.2] at h

/-- A bounded observable as an unbounded one: its domain is the whole space. -/
noncomputable def ofBounded (A : Foundations.Observable H) : UnboundedObservable H :=
  ⟨(A : H →L[ℂ] H).toLinearMap.toPMap ⊤, by
    rw [isSelfAdjoint_def]
    have h := (A : H →L[ℂ] H).toPMap_adjoint_eq_adjoint_toPMap_of_dense (p := ⊤) (by simp)
    rwa [ContinuousLinearMap.isSelfAdjoint_iff'.mp A.2] at h⟩

/-- Every vector belongs to the domain of a bounded observable. -/
theorem mem_domain_ofBounded (A : Foundations.Observable H) (v : H) :
    v ∈ (ofBounded A).1.domain := Submodule.mem_top

/-- The unbounded form of a bounded observable acts as the observable. -/
theorem ofBounded_apply (A : Foundations.Observable H) (v : (ofBounded A).1.domain) :
    (ofBounded A).1 v = (A : H →L[ℂ] H) v := rfl

/-- The expectation value agrees with that of `Foundations`. -/
theorem expectation_ofBounded (A : Foundations.Observable H) (v : (ofBounded A).1.domain) :
    expectation (ofBounded A).1 v = Foundations.expectation (A : H →L[ℂ] H) v := rfl

/-- The variance agrees with that of `Foundations`. -/
theorem variance_ofBounded (A : Foundations.Observable H) (v : (ofBounded A).1.domain) :
    variance (ofBounded A).1 v = Foundations.variance (A : H →L[ℂ] H) v := rfl

end PhysicsMath.QuantumMechanics.Unbounded
