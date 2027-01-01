module

public import PhysicsMath.QuantumMechanics.Unbounded.Basic

/-!
# Uncertainty relations for unbounded observables

The uncertainty relations for symmetric operators with a domain; self-adjointness is not needed.
They use no physical assumption.

For unbounded operators the commutator `AB - BA` is only defined on vectors `ψ` for which `Bψ` lies
in the domain of `A` and `Aψ` in that of `B`. The relations hold already for every `ψ` in both
domains, with `⟨[A, B]⟩` read as `⟪Aψ, Bψ⟫ - ⟪Bψ, Aψ⟫`.

## Main results
- `schrodinger_uncertainty`, `robertson_uncertainty`: for `ψ` in both domains
- `robertson_uncertainty_commutator`: `(|⟨[A, B]⟩|/2)² ≤ Var A · Var B` if both products are
  defined on `ψ`

## References
- H. P. Robertson, *The uncertainty principle*, Phys. Rev. 34, 163 (1929)
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* I, §VIII.5
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.QuantumMechanics.Unbounded

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {A B : H →ₗ.[ℂ] H}

/-- **Schrödinger uncertainty relation** for a unit vector `ψ` in the domains of two symmetric
operators: the product of the variances bounds the sum of the squared symmetrized covariance and
the squared half commutator. -/
theorem schrodinger_uncertainty (hA : IsSymmetricOp A) (hB : IsSymmetricOp B)
    (ψA : A.domain) (ψB : B.domain) (h : (ψA : H) = ψB) (hψ : ‖(ψA : H)‖ = 1) :
    ((⟪A ψA, B ψB⟫_ℂ).re - expectation A ψA * expectation B ψB) ^ 2
        + (‖⟪A ψA, B ψB⟫_ℂ - ⟪B ψB, A ψA⟫_ℂ‖ / 2) ^ 2
      ≤ variance A ψA * variance B ψB := by
  set a := expectation A ψA with ha
  set b := expectation B ψB with hb
  set u := A ψA - (a : ℂ) • (ψA : H) with hu
  set v := B ψB - (b : ℂ) • (ψB : H) with hv
  set z := ⟪u, v⟫_ℂ with hz
  have hψψ : ⟪(ψB : H), (ψB : H)⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, ← h, hψ]
    norm_num
  have hzval : z = ⟪A ψA, B ψB⟫_ℂ - a * b := by
    have h1 : ⟪A ψA, (ψB : H)⟫_ℂ = a := by
      rw [← h, hA, inner_apply_eq_expectation hA]
    have h2 : ⟪(ψA : H), B ψB⟫_ℂ = b := by
      rw [h, inner_apply_eq_expectation hB]
    have h3 : ⟪(ψA : H), (ψB : H)⟫_ℂ = 1 := by rw [h, hψψ]
    rw [hz, hu, hv, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
      inner_smul_left, inner_smul_right, inner_smul_right, Complex.conj_ofReal, h1, h2, h3]
    ring
  have hre : (⟪A ψA, B ψB⟫_ℂ).re - a * b = z.re := by
    rw [hzval, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hcomm : ⟪A ψA, B ψB⟫_ℂ - ⟪B ψB, A ψA⟫_ℂ = z - conj z := by
    rw [← inner_conj_symm (B ψB), hzval, map_sub, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal]
    ring
  have him : (‖z - conj z‖ / 2) ^ 2 = z.im ^ 2 := by
    rw [Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_two, mul_div_cancel_left₀ _ two_ne_zero, sq_abs]
  have hz2 : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rw [hre, hcomm, him, hz2, variance, variance, ← ha, ← hb, ← hu, ← hv, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm u v) 2

/-- **Robertson uncertainty relation** for a unit vector `ψ` in both domains. -/
theorem robertson_uncertainty (hA : IsSymmetricOp A) (hB : IsSymmetricOp B)
    (ψA : A.domain) (ψB : B.domain) (h : (ψA : H) = ψB) (hψ : ‖(ψA : H)‖ = 1) :
    (‖⟪A ψA, B ψB⟫_ℂ - ⟪B ψB, A ψA⟫_ℂ‖ / 2) ^ 2 ≤ variance A ψA * variance B ψB :=
  le_trans (le_add_of_nonneg_left (sq_nonneg _)) (schrodinger_uncertainty hA hB ψA ψB h hψ)

/-- The **Robertson uncertainty relation** with the commutator, for a unit vector `ψ` on which both
products `AB` and `BA` are defined: `Var A · Var B ≥ (|⟨[A, B]⟩| / 2)²`. -/
theorem robertson_uncertainty_commutator (hA : IsSymmetricOp A) (hB : IsSymmetricOp B)
    (ψA : A.domain) (ψB : B.domain) (h : (ψA : H) = ψB) (hψ : ‖(ψA : H)‖ = 1)
    (hBA : B ψB ∈ A.domain) (hAB : A ψA ∈ B.domain) :
    (‖⟪(ψA : H), A ⟨B ψB, hBA⟩ - B ⟨A ψA, hAB⟩⟫_ℂ‖ / 2) ^ 2
      ≤ variance A ψA * variance B ψB := by
  have h1 : ⟪(ψA : H), A ⟨B ψB, hBA⟩⟫_ℂ = ⟪A ψA, B ψB⟫_ℂ := (hA ψA ⟨B ψB, hBA⟩).symm
  have h2 : ⟪(ψA : H), B ⟨A ψA, hAB⟩⟫_ℂ = ⟪B ψB, A ψA⟫_ℂ := by
    rw [h]
    exact (hB ψB ⟨A ψA, hAB⟩).symm
  rw [inner_sub_right, h1, h2]
  exact robertson_uncertainty hA hB ψA ψB h hψ

end PhysicsMath.QuantumMechanics.Unbounded
