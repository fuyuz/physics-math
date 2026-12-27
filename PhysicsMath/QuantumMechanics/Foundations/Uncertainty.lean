module

public import Mathlib.Algebra.Ring.Commute
public import PhysicsMath.QuantumMechanics.Foundations.Basic

/-!
# Uncertainty relations

The uncertainty relations are theorems about the definitions of `Basic`; they use neither the Born
rule nor the Schrödinger equation. Their physical reading, as a bound on the spread of measurement
outcomes, uses the Born rule (`IsBornDistribution.sum_mul_sq_eq_variance`).

## Main results
- `schrodinger_uncertainty`: `(⟨{A, B}⟩/2 - ⟨A⟩⟨B⟩)² + (|⟨[A, B]⟩|/2)² ≤ Var A · Var B`
- `robertson_uncertainty`: `(|⟨[A, B]⟩|/2)² ≤ Var A · Var B`

## References
- H. P. Robertson, *The uncertainty principle*, Phys. Rev. 34, 163 (1929)
- E. Schrödinger, *Zum Heisenbergschen Unschärfeprinzip*, Sitzungsber. Preuss. Akad. Wiss. (1930)
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.QuantumMechanics.Foundations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The inner product of the deviations `(A - ⟨A⟩) ψ` and `(B - ⟨B⟩) ψ` is `⟨AB⟩ - ⟨A⟩⟨B⟩`. -/
theorem inner_deviation (A B : Observable H) (ψ : State H) :
    ⟪(A : H →L[ℂ] H) ψ.vec - (expectation (A : H →L[ℂ] H) ψ.vec : ℂ) • ψ.vec,
        (B : H →L[ℂ] H) ψ.vec - (expectation (B : H →L[ℂ] H) ψ.vec : ℂ) • ψ.vec⟫_ℂ
      = ⟪ψ.vec, ((A : H →L[ℂ] H) * (B : H →L[ℂ] H)) ψ.vec⟫_ℂ
        - expectation (A : H →L[ℂ] H) ψ.vec * expectation (B : H →L[ℂ] H) ψ.vec := by
  have hA : ∀ y : H, ⟪(A : H →L[ℂ] H) ψ.vec, y⟫_ℂ = ⟪ψ.vec, (A : H →L[ℂ] H) y⟫_ℂ :=
    fun y => A.2.isSymmetric ψ.vec y
  have hψ : ⟪ψ.vec, ψ.vec⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, ψ.norm_vec]
    norm_num
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, Complex.conj_ofReal, hψ, hA, hA,
    inner_apply_eq_expectation A, inner_apply_eq_expectation B, mul_apply_eq_comp]
  ring

/-- **Schrödinger uncertainty relation**: the product of the variances bounds the sum of the squared
symmetrized covariance `⟨AB + BA⟩/2 - ⟨A⟩⟨B⟩` and the squared half commutator. -/
theorem schrodinger_uncertainty (A B : Observable H) (ψ : State H) :
    (expectation (A.1 * B.1 + B.1 * A.1) ψ.vec / 2
          - expectation (A : H →L[ℂ] H) ψ.vec * expectation (B : H →L[ℂ] H) ψ.vec) ^ 2
        + (‖⟪ψ.vec, (⁅(A : H →L[ℂ] H), (B : H →L[ℂ] H)⁆) ψ.vec⟫_ℂ‖ / 2) ^ 2
      ≤ variance (A : H →L[ℂ] H) ψ.vec * variance (B : H →L[ℂ] H) ψ.vec := by
  have huv := inner_deviation A B ψ
  have hvu := inner_deviation B A ψ
  unfold variance
  set u := (A : H →L[ℂ] H) ψ.vec - (expectation (A : H →L[ℂ] H) ψ.vec : ℂ) • ψ.vec
  set v := (B : H →L[ℂ] H) ψ.vec - (expectation (B : H →L[ℂ] H) ψ.vec : ℂ) • ψ.vec
  set z := ⟪u, v⟫_ℂ with hz
  have hconj : ⟪v, u⟫_ℂ = conj z := (inner_conj_symm v u).symm
  have hcomm : ⟪ψ.vec, (⁅(A : H →L[ℂ] H), (B : H →L[ℂ] H)⁆) ψ.vec⟫_ℂ = z - conj z := by
    rw [Ring.lie_def, sub_apply, inner_sub_right, ← hconj, huv, hvu]
    ring
  have hanti : expectation (A.1 * B.1 + B.1 * A.1) ψ.vec / 2
      - expectation (A : H →L[ℂ] H) ψ.vec * expectation (B : H →L[ℂ] H) ψ.vec = z.re := by
    have h : z + conj z = ⟪ψ.vec, (A.1 * B.1 + B.1 * A.1) ψ.vec⟫_ℂ
        - 2 * (expectation (A : H →L[ℂ] H) ψ.vec * expectation (B : H →L[ℂ] H) ψ.vec : ℝ) := by
      rw [add_apply, inner_add_right, ← hconj, huv, hvu]
      push_cast
      ring
    have hre := congrArg Complex.re h
    rw [Complex.add_re, Complex.conj_re, Complex.sub_re, ← Complex.ofReal_ofNat 2,
      Complex.re_ofReal_mul, Complex.ofReal_re] at hre
    rw [expectation]
    linarith
  have him : (‖z - conj z‖ / 2) ^ 2 = z.im ^ 2 := by
    rw [Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_two, mul_div_cancel_left₀ _ two_ne_zero, sq_abs]
  rw [hcomm, hanti, him]
  have hz2 : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rw [hz2, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm u v) 2

/-- **Robertson uncertainty relation**: `Var A · Var B ≥ (|⟨[A, B]⟩| / 2)²`. -/
theorem robertson_uncertainty (A B : Observable H) (ψ : State H) :
    (‖⟪ψ.vec, (⁅(A : H →L[ℂ] H), (B : H →L[ℂ] H)⁆) ψ.vec⟫_ℂ‖ / 2) ^ 2
      ≤ variance (A : H →L[ℂ] H) ψ.vec * variance (B : H →L[ℂ] H) ψ.vec :=
  le_trans (le_add_of_nonneg_left (sq_nonneg _)) (schrodinger_uncertainty A B ψ)

end PhysicsMath.QuantumMechanics.Foundations
