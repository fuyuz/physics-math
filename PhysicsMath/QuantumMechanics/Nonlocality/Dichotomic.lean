module

public import PhysicsMath.QuantumMechanics.Foundations.Measurement
public import PhysicsMath.QuantumMechanics.Nonlocality.Basic

/-!
# Observables with the values `±1`

A self-adjoint operator with `S² = 1` is an observable with the values `+1` and `-1`. Its
measurement has the projections `(1 ± S)/2`.

## Main definitions
- `ofInvolution S`: the measurement of `S`, with outcome `0` for `+1` and `1` for `-1`
- `signed M`: the operator `P 0 - P 1` of a measurement with two outcomes

## Main results
- `signed_ofInvolution`: `signed (ofInvolution S) = S`
- `signed_mul_self`: `(P 0 - P 1)² = 1`
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.Nonlocality

open Foundations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The measurement of a self-adjoint involution `S`, with the projections `(1 ± S)/2`. -/
noncomputable def ofInvolution (S : H →L[ℂ] H) (hS : IsSelfAdjoint S) (hsq : S * S = 1) :
    ProjectiveMeasurement H (Fin 2) where
  proj a := (2⁻¹ : ℂ) • (1 + (sign a : ℂ) • S)
  isStarProjection a := by
    have h : (sign a : ℂ) * (sign a : ℂ) = 1 := by exact_mod_cast sign_mul_self a
    refine ⟨?_, ?_⟩
    · have key : (1 + (sign a : ℂ) • S) * (1 + (sign a : ℂ) • S)
          = (2 : ℂ) • (1 + (sign a : ℂ) • S) := by
        rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, h, hsq, one_smul, one_mul, mul_one,
          one_mul, two_smul]
        abel
      rw [IsIdempotentElem, smul_mul_smul_comm, key, smul_smul]
      norm_num
    · have h2 : IsSelfAdjoint (2⁻¹ : ℂ) := by
        rw [isSelfAdjoint_iff, star_inv₀, star_ofNat]
      have h3 : IsSelfAdjoint (sign a : ℂ) := Complex.conj_ofReal _
      exact h2.smul ((IsSelfAdjoint.one _).add (h3.smul hS))
  sum_proj := by
    simp only [Fin.sum_univ_two, sign_zero, sign_one, Complex.ofReal_one, Complex.ofReal_neg]
    module

/-- The operator of a measurement with the outcomes `+1` and `-1`. -/
noncomputable def signed (M : ProjectiveMeasurement H (Fin 2)) : H →L[ℂ] H :=
  M.proj 0 - M.proj 1

/-- The measurement of `S` has the operator `S`. -/
theorem signed_ofInvolution (S : H →L[ℂ] H) (hS : IsSelfAdjoint S) (hsq : S * S = 1) :
    signed (ofInvolution S hS hsq) = S := by
  simp only [signed, ofInvolution, sign_zero, sign_one, Complex.ofReal_one, Complex.ofReal_neg]
  module

/-- `signed M` is `∑ a, sign a • P a`. -/
theorem sum_sign_smul_proj (M : ProjectiveMeasurement H (Fin 2)) :
    ∑ a, (sign a : ℂ) • M.proj a = signed M := by
  simp only [signed, Fin.sum_univ_two, sign_zero, sign_one, Complex.ofReal_one,
    Complex.ofReal_neg]
  module

/-- `signed M` is self-adjoint. -/
theorem isSelfAdjoint_signed (M : ProjectiveMeasurement H (Fin 2)) : IsSelfAdjoint (signed M) :=
  (M.isStarProjection 0).isSelfAdjoint.sub (M.isStarProjection 1).isSelfAdjoint

/-- `signed M` squares to one. -/
theorem signed_mul_self (M : ProjectiveMeasurement H (Fin 2)) : signed M * signed M = 1 := by
  have h01 : M.proj 0 * M.proj 1 = 0 :=
    ContinuousLinearMap.ext fun v => M.proj_apply_proj_of_ne (by decide) v
  have h10 : M.proj 1 * M.proj 0 = 0 :=
    ContinuousLinearMap.ext fun v => M.proj_apply_proj_of_ne (by decide) v
  have h := M.sum_proj
  rw [Fin.sum_univ_two] at h
  rw [signed, sub_mul, mul_sub, mul_sub, h01, h10,
    (M.isStarProjection 0).isIdempotentElem.eq, (M.isStarProjection 1).isIdempotentElem.eq,
    sub_zero, zero_sub, sub_neg_eq_add, h]

end PhysicsMath.QuantumMechanics.Nonlocality
