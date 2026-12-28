module

public import PhysicsMath.QuantumMechanics.Channels.Kraus

/-!
# The trace distance does not grow under a channel

The distance of two states is the largest difference of the probabilities they give to the same
outcome of a measurement. An outcome of a general measurement is described by an effect, an operator
`0 ≤ Q ≤ 1`. It equals half the sum of the absolute values of the eigenvalues of `ρ - σ`, that is,
`½ Tr |ρ - σ|`. No physical operation can make two states easier to distinguish.

## Main definitions
- `IsEffect Q`, `traceDistance ρ σ`

## Main results
- `isGreatest_traceDistance`: the distance is attained by a projective measurement, and equals half
  the sum of `|λᵢ|`
- `traceDistance_apply_le`: **contractivity under channels**

## References
- C. W. Helstrom, *Quantum Detection and Estimation Theory* (1976)
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §9.2.1
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder

namespace PhysicsMath.QuantumMechanics.Channels

open Foundations MixedStates MixedStates.DensityOperator InnerProductSpace

variable {H K : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  [CompleteSpace K]

/-- An effect `0 ≤ Q ≤ 1`: the operator of one outcome of a general measurement. -/
structure IsEffect (Q : Op H) : Prop where
  /-- Probabilities are nonnegative. -/
  isPositive : Q.IsPositive
  /-- Probabilities are at most `1`. -/
  isPositive_one_sub : (1 - Q).IsPositive

/-- The difference of the probabilities of the outcome `Q` in the states `ρ` and `σ`. -/
noncomputable def probDiff (ρ σ : DensityOperator H) (Q : Op H) : ℝ :=
  ρ.expectation Q - σ.expectation Q

/-- The **trace distance**: the largest difference of probabilities of an outcome. -/
noncomputable def traceDistance (ρ σ : DensityOperator H) : ℝ :=
  sSup (probDiff ρ σ '' {Q | IsEffect Q})

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
/-- The difference of two density operators is symmetric, so it has real eigenvalues. -/
theorem isSymmetric_op_sub (ρ σ : DensityOperator H) :
    ((ρ.op - σ.op : Op H) : H →ₗ[ℂ] H).IsSymmetric :=
  ρ.isPositive.isSymmetric.sub σ.isPositive.isSymmetric

omit [CompleteSpace H] in
/-- `½ Tr |ρ - σ|` in terms of the eigenvalues of `ρ - σ` is the largest difference of
probabilities, and it is attained. -/
theorem isGreatest_traceDistance (ρ σ : DensityOperator H) {n : ℕ}
    (hn : Module.finrank ℂ H = n) :
    IsGreatest (probDiff ρ σ '' {Q | IsEffect Q})
      ((∑ i, |(isSymmetric_op_sub ρ σ).eigenvalues hn i|) / 2) := by
  classical
  have hsym := isSymmetric_op_sub ρ σ
  set u := hsym.eigenvectorBasis hn with hu
  set l := hsym.eigenvalues hn with hl
  have hΔ : ∀ i, (ρ.op - σ.op) (u i) = (l i : ℂ) • u i := fun i => hsym.apply_eigenvectorBasis hn i
  have htr : ∀ T : Op H, tr T = ∑ i, ⟪u i, T (u i)⟫_ℂ := fun T =>
    LinearMap.trace_eq_sum_inner _ u
  have hval : ∀ Q : Op H, probDiff ρ σ Q = ∑ i, l i * (⟪u i, Q (u i)⟫_ℂ).re := by
    intro Q
    have h : tr (ρ.op * Q) - tr (σ.op * Q) = tr (Q * (ρ.op - σ.op)) := by
      rw [tr_mul_comm ρ.op, tr_mul_comm σ.op, mul_sub, htr, htr, htr, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => (inner_sub_right _ _ _).symm
    rw [probDiff, DensityOperator.expectation, DensityOperator.expectation, ← Complex.sub_re, h,
      htr, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_apply_eq_comp, hΔ, map_smul, inner_smul_right, Complex.re_ofReal_mul]
  have hsum : ∑ i, l i = 0 := by
    have h : tr (ρ.op - σ.op) = 0 := by
      have : tr (ρ.op - σ.op) = tr ρ.op - tr σ.op := by
        simp only [tr, ContinuousLinearMap.toLinearMap_sub, map_sub]
      rw [this, ρ.tr_op, σ.tr_op, sub_self]
    rw [htr] at h
    have h' : ∑ i, (l i : ℂ) = 0 := by
      rw [← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hΔ, inner_smul_right, inner_self_eq_norm_sq_to_K, u.orthonormal.1 i]
      simp
    exact_mod_cast h'
  have hhalf : (∑ i, |l i|) / 2 = ∑ i, max (l i) 0 := by
    have h : ∀ i, |l i| = 2 * max (l i) 0 - l i := fun i => by
      rcases le_total 0 (l i) with h | h
      · rw [abs_of_nonneg h, max_eq_left h]
        ring
      · rw [abs_of_nonpos h, max_eq_right h]
        ring
    simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, sub_zero]
    ring
  rw [hhalf]
  constructor
  · -- the projector onto the eigenvectors with positive eigenvalue
    set Q : Op H := ∑ i, if 0 < l i then rankOne ℂ (u i) (u i) else 0 with hQ
    have hpos : ∀ (p : Fin n → Prop) [DecidablePred p],
        (∑ i, if p i then rankOne ℂ (u i) (u i) else 0 : Op H).IsPositive := fun p _ =>
      ContinuousLinearMap.isPositive_sum _ fun i _ => by
        split_ifs
        exacts [isPositive_rankOne_self _, ContinuousLinearMap.isPositive_zero]
    have h1Q : 1 - Q = ∑ i, if ¬ 0 < l i then rankOne ℂ (u i) (u i) else 0 := by
      rw [sub_eq_iff_eq_add, hQ, ← Finset.sum_add_distrib]
      conv_lhs => rw [ContinuousLinearMap.one_def, ← u.sum_rankOne_eq_id]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : 0 < l i <;> simp [h]
    refine ⟨Q, ⟨hpos _, h1Q ▸ hpos _⟩, ?_⟩
    rw [hval]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hQu : Q (u i) = if 0 < l i then u i else 0 := by
      rw [hQ, _root_.sum_apply, Finset.sum_eq_single i]
      · split_ifs
        · rw [rankOne_apply, u.inner_eq_ite, ite_eq_left rfl, one_smul]
        · rfl
      · intro j _ hj
        split_ifs
        · rw [rankOne_apply, u.inner_eq_ite, ite_eq_right hj, zero_smul]
        · rfl
      · simp
    rw [hQu]
    split_ifs with h
    · rw [max_eq_left h.le, inner_self_eq_norm_sq_to_K, u.orthonormal.1 i]
      simp
    · rw [max_eq_right (not_lt.mp h), inner_zero_right, Complex.zero_re, mul_zero]
  · rintro x ⟨Q, hQ, rfl⟩
    rw [hval]
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 : 0 ≤ (⟪u i, Q (u i)⟫_ℂ).re := hQ.isPositive.re_inner_nonneg_right (u i)
    have h1 : (⟪u i, Q (u i)⟫_ℂ).re ≤ 1 := by
      have h := hQ.isPositive_one_sub.re_inner_nonneg_right (u i)
      rw [_root_.sub_apply, one_apply_eq_self, inner_sub_right, map_sub,
        inner_self_eq_norm_sq, u.orthonormal.1 i, one_pow, sub_nonneg] at h
      exact h
    calc l i * (⟪u i, Q (u i)⟫_ℂ).re ≤ max (l i) 0 * (⟪u i, Q (u i)⟫_ℂ).re :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) h0
      _ ≤ max (l i) 0 * 1 := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
      _ = max (l i) 0 := mul_one _

/-- **The trace distance does not grow under a channel.** -/
theorem traceDistance_apply_le {Φ : SuperOp H K} (hΦ : IsChannel Φ) (ρ σ : DensityOperator H) :
    traceDistance (hΦ.apply ρ) (hΦ.apply σ) ≤ traceDistance ρ σ := by
  obtain ⟨m, V, hV, hK⟩ := (isChannel_iff_kraus Φ).mp hΦ
  have hbdd := (isGreatest_traceDistance ρ σ rfl).bddAbove
  have hne : (probDiff (hΦ.apply ρ) (hΦ.apply σ) '' {Q | IsEffect Q}).Nonempty :=
    ⟨_, 0, ⟨ContinuousLinearMap.isPositive_zero,
      by rw [sub_zero]; exact ContinuousLinearMap.isPositive_one⟩, rfl⟩
  refine csSup_le hne ?_
  rintro x ⟨Q, hQ, rfl⟩
  -- the same outcome, described before the channel acts
  set Q' : Op H := ∑ k, (V k).adjoint ∘L Q ∘L V k with hQ'
  have hQ'e : IsEffect Q' := by
    refine ⟨ContinuousLinearMap.isPositive_sum _ fun k _ => hQ.isPositive.adjoint_conj _, ?_⟩
    have h : 1 - Q' = ∑ k, (V k).adjoint ∘L (1 - Q) ∘L V k := by
      rw [hQ', ← hV, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_comp]
    rw [h]
    exact ContinuousLinearMap.isPositive_sum _ fun k _ =>
      hQ.isPositive_one_sub.adjoint_conj _
  have hdual : ∀ τ : DensityOperator H, (hΦ.apply τ).expectation Q = τ.expectation Q' := by
    intro τ
    refine congrArg Complex.re ?_
    change tr (Φ τ.op * Q) = tr (τ.op * Q')
    rw [tr_mul_comm τ.op, hK, krausMap_apply, Finset.sum_mul, tr_sum, hQ', Finset.sum_mul, tr_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [tr_adjoint_conj_mul, tr_mul_comm]
  refine le_csSup hbdd ⟨Q', hQ'e, ?_⟩
  rw [probDiff, probDiff, hdual, hdual]

end PhysicsMath.QuantumMechanics.Channels
