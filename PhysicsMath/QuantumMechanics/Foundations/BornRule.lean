module

public import PhysicsMath.QuantumMechanics.Foundations.Postulates

/-!
# Consequences of the Born rule

## Main results
- `IsBornDistribution.nonneg`, `IsBornDistribution.sum_eq_one`: the Born probabilities form a
  probability distribution
- `IsBornDistribution.sum_mul_eq_expectation`: the mean outcome is the expectation value of the
  observable `∑ i, a i • P i`
- `IsBornDistribution.sum_mul_sq_eq_variance`: the variance of the outcomes is the variance of that
  observable

## References
- J. J. Sakurai, *Modern Quantum Mechanics*, §1.4
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.QuantumMechanics.Foundations.IsBornDistribution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι]
variable {M : ProjectiveMeasurement H ι} {ψ : State H} {p : ι → ℝ}

/-- Born probabilities are nonnegative. -/
theorem nonneg (h : IsBornDistribution M ψ p) (i : ι) : 0 ≤ p i := by
  rw [h.born]
  exact sq_nonneg _

/-- Born probabilities sum to one. -/
theorem sum_eq_one (h : IsBornDistribution M ψ p) : ∑ i, p i = 1 := by
  simp only [h.born]
  rw [M.sum_norm_sq, ψ.norm_vec, one_pow]

/-- The mean of the values `a i` weighted by the Born probabilities is the expectation value of the
observable `∑ i, a i • P i`. -/
theorem sum_mul_eq_expectation (h : IsBornDistribution M ψ p) (a : ι → ℝ) :
    ∑ i, a i * p i = expectation (M.observable a : H →L[ℂ] H) ψ.vec := by
  rw [expectation, M.observable_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, Complex.re_ofReal_mul, h.born, M.norm_sq_proj, expectation]

/-- The variance of the values `a i` in the Born distribution is the variance of the observable
`∑ i, a i • P i`. -/
theorem sum_mul_sq_eq_variance (h : IsBornDistribution M ψ p) (a : ι → ℝ) :
    ∑ i, (a i - expectation (M.observable a : H →L[ℂ] H) ψ.vec) ^ 2 * p i
      = variance (M.observable a : H →L[ℂ] H) ψ.vec := by
  classical
  rw [variance]
  generalize expectation (M.observable a : H →L[ℂ] H) ψ.vec = c
  have hdev : (M.observable a : H →L[ℂ] H) ψ.vec - (c : ℂ) • ψ.vec
      = ∑ i, ((a i - c : ℝ) : ℂ) • M.proj i ψ.vec := by
    conv_lhs => arg 2; rw [← M.sum_proj_apply ψ.vec]
    rw [M.observable_apply, Finset.smul_sum, ← Finset.sum_sub_distrib]
    simp only [Complex.ofReal_sub, sub_smul]
  have horth : ∀ i j, i ≠ j → ⟪M.proj i ψ.vec, M.proj j ψ.vec⟫_ℂ = 0 := by
    intro i j hij
    have := (M.isStarProjection i).isSelfAdjoint.isSymmetric ψ.vec (M.proj j ψ.vec)
    simp only [ContinuousLinearMap.coe_coe] at this
    rw [this, M.proj_apply_proj_of_ne hij, inner_zero_right]
  rw [hdev, ← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.re_ofReal_mul, h.born,
      ← RCLike.re_to_complex, inner_self_eq_norm_sq, sq (a i - c)]
  · intro j _ hji
    rw [inner_smul_left, inner_smul_right, horth i j hji.symm, mul_zero, mul_zero]
  · exact fun hi => absurd (Finset.mem_univ i) hi

end PhysicsMath.QuantumMechanics.Foundations.IsBornDistribution
