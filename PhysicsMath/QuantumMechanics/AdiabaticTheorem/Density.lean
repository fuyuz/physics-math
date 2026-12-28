module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import PhysicsMath.QuantumMechanics.AdiabaticTheorem.BerryPhase

/-!
# The adiabatic theorem for density operators, and the interference of two levels

For a density operator that obeys the von Neumann equation and starts in a level, the probability
to find the system outside the level is of order `(ħ / T)²`. Berry's phase of a single state is a
phase factor of the state vector and drops out of `ρ`. It can be observed in a superposition of two
levels: the matrix element of `ρ` between them contains the difference of their phases.

## Physical assumptions
The von Neumann equation with a time-dependent Hamiltonian,
`LinearResponse.IsVonNeumannEvolution`. The Born rule for `tr (P ρ)` as a probability is part of
the meaning of `ρ` and is not used in the proofs.

## Main results
- `IsGappedLevel.exists_outside_probability_le`: `tr ((1 - P) ρ) ≤ (C ħ / T)²`
- `exists_norm_coherence_sub_le`: `⟨n₁(T), ρ(T) n₂(T)⟩` is, up to order `ħ / T`, the initial
  matrix element times the dynamical and Berry phases

## Restriction
The Hilbert space is finite-dimensional.

## References
- T. Kato, *On the adiabatic theorem of quantum mechanics*, J. Phys. Soc. Jpn. **5**, 435 (1950)
- M. V. Berry, *Quantal phase factors accompanying adiabatic changes*, Proc. R. Soc. Lond. A
  **392**, 45 (1984)
-/

@[expose] public section

open Set InnerProductSpace
open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.QuantumMechanics.AdiabaticTheorem

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.QuantumMechanics.MixedStates
open PhysicsMath.StatisticalMechanics.LinearResponse PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {K : ℝ → Observable H} {E : ℝ → ℝ} {g : ℝ}

/-- A density operator that is found in the range of the projection `P` with certainty lives
there: `P ρ = ρ` and `ρ P = ρ`. -/
private theorem proj_mul_eq_of_tr (ρ : DensityOperator H) {P : H →L[ℂ] H}
    (hP : IsStarProjection P) (h : tr (P * ρ.op) = 1) : P * ρ.op = ρ.op ∧ ρ.op * P = ρ.op := by
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    ρ.isPositive.nonneg
  set Q := 1 - P with hQ
  have hQQ : Q * Q = Q := hP.one_sub.isIdempotentElem.eq
  have hQs : star Q = Q := hP.one_sub.isSelfAdjoint.star_eq
  have htr : tr (Q * ρ.op) = 0 := by
    have h1 : tr (Q * ρ.op) = tr ρ.op - tr (P * ρ.op) := by
      rw [hQ, sub_mul, one_mul]
      simp [tr]
    rw [h1, h, ρ.tr_op, sub_self]
  have hzero : S * Q = 0 := by
    have h1 : tr (star (S * Q) * (S * Q)) = 0 := by
      rw [star_mul, hQs, mul_assoc, ← mul_assoc (star S), ← hS, tr_mul_comm, mul_assoc, hQQ,
        tr_mul_comm, htr]
    set b := stdOrthonormalBasis ℂ H
    have h2 : tr (star (S * Q) * (S * Q)) = ((∑ i, ‖(S * Q) (b i)‖ ^ 2 : ℝ) : ℂ) := by
      rw [tr, LinearMap.trace_eq_sum_inner _ b, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ContinuousLinearMap.coe_coe, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      exact (Complex.ofReal_pow _ _).symm
    rw [h2, Complex.ofReal_eq_zero,
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at h1
    refine ContinuousLinearMap.coe_inj.mp (b.toBasis.ext fun i => ?_)
    rw [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (h1 i (Finset.mem_univ i)))
  have h1 : ρ.op * Q = 0 := by rw [hS, mul_assoc, hzero, mul_zero]
  have h2 : ρ.op * P = ρ.op := by
    rw [hQ, mul_sub, mul_one, sub_eq_zero] at h1
    exact h1.symm
  refine ⟨?_, h2⟩
  have h3 := congrArg star h2
  rwa [star_mul, hP.isSelfAdjoint.star_eq, ρ.isPositive.isSelfAdjoint.star_eq] at h3

/-- **The probability to leave the level** is of second order in `ħ / T`: a system that starts in
the level with certainty is found outside it at the time `t` with a probability of at most
`(C ħ / T)²`. -/
theorem IsGappedLevel.exists_outside_probability_le {P : ℝ → H →L[ℂ] H}
    (h : IsGappedLevel K E P g) :
    ∃ C, 0 ≤ C ∧ ∀ ħ T : ℝ, 0 < ħ → 0 < T → ∀ ρ : ℝ → H →L[ℂ] H,
      IsVonNeumannEvolution ħ (slowHamiltonian K T) ρ → ∀ ρ₀ : DensityOperator H, ρ 0 = ρ₀.op →
      tr (P 0 * ρ₀.op) = 1 → ∀ t ∈ Icc 0 T, (tr ((1 - P (t / T)) * ρ t)).re ≤ (C * ħ / T) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := h.exists_norm_leakage_le
  refine ⟨C, hC0, fun ħ T hħ hT ρ hρ ρ₀ h0 htr t ht => ?_⟩
  obtain ⟨h1, h2⟩ := proj_mul_eq_of_tr ρ₀ (h.gapped 0).proj htr
  set U := propagator ħ (slowHamiltonian K T) t with hU
  set Q := 1 - P (t / T) with hQ
  set A := Q * U * P 0 with hA
  have hQQ : Q * Q = Q := (h.gapped _).proj.one_sub.isIdempotentElem.eq
  have hQs : star Q = Q := (h.gapped _).proj.one_sub.isSelfAdjoint.star_eq
  have hP0s : star (P 0) = P 0 := (h.gapped 0).proj.isSelfAdjoint.star_eq
  have hρ0 : P 0 * ρ₀.op * P 0 = ρ₀.op := by rw [h1, h2]
  have hρt : ρ t = U * ρ₀.op * star U := by
    conv_lhs => rw [hρ.eq_evolve, h0]
    rfl
  have hsand : A * ρ₀.op * star A = Q * (U * ρ₀.op * star U) * Q := by
    conv_rhs => rw [← hρ0]
    rw [hA, star_mul, star_mul, hQs, hP0s]
    simp only [mul_assoc]
  have htrace : tr (Q * ρ t) = tr (ρ₀.op * (star A * A)) := by
    have h3 : tr (Q * ρ t) = tr (Q * ρ t * Q) := by
      rw [tr_mul_comm (Q * ρ t), ← mul_assoc, hQQ]
    rw [h3, hρt, ← hsand, mul_assoc, tr_mul_comm, mul_assoc, tr_mul_comm, mul_assoc, tr_mul_comm,
      mul_assoc]
  have hle : ρ₀.expectation (star A * A) ≤ ‖A‖ ^ 2 := by
    have hpos : 0 ≤ ((‖A‖ ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) - star A * A := by
      rw [sub_nonneg, Complex.coe_smul, ← Algebra.algebraMap_eq_smul_one]
      exact CStarAlgebra.star_mul_le_algebraMap_norm_sq A
    have h3 := ρ₀.expectation_nonneg hpos
    rwa [ρ₀.expectation_sub, ρ₀.expectation_smul, ρ₀.expectation_one, mul_one,
      sub_nonneg] at h3
  rw [htrace]
  exact hle.trans (pow_le_pow_left₀ (norm_nonneg _) (hC ħ T hħ hT t ht) 2)

/-- The norm of a density operator is at most one. -/
private theorem norm_op_le_one (ρ : DensityOperator H) : ‖ρ.op‖ ≤ 1 := by
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    ρ.isPositive.nonneg
  have hSn : ‖S‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one fun x hx => ?_
    have h1 : ρ.expectation (rankOne ℂ x x) = ‖S x‖ ^ 2 := by
      have h2 : ⟪x, ρ.op x⟫_ℂ = ⟪S x, S x⟫_ℂ := by
        rw [hS, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right]
      rw [DensityOperator.expectation, tr_mul_rankOne, h2, ← RCLike.re_to_complex,
        inner_self_eq_norm_sq (𝕜 := ℂ)]
    have h3 := ρ.expectation_nonneg (isStarProjection_rankOne_self hx).one_sub.nonneg
    rw [ρ.expectation_sub, ρ.expectation_one, h1, sub_nonneg] at h3
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h3
  rw [hS, CStarRing.norm_star_mul_self]
  exact (mul_le_of_le_one_left (norm_nonneg _) hSn).trans hSn

/-- **Berry's phase can be observed**: for two non-degenerate levels of the same Hamiltonians the
matrix element of the density operator between the eigenvectors is, up to order `ħ / T`, its
initial value times the two phase factors, so it contains the difference of the Berry phases. -/
theorem exists_norm_coherence_sub_le {E₁ E₂ : ℝ → ℝ} {n₁ n₂ : ℝ → H} {g₁ g₂ : ℝ}
    (h₁ : IsGappedEigenvector K E₁ n₁ g₁) (h₂ : IsGappedEigenvector K E₂ n₂ g₂) :
    ∃ C, 0 ≤ C ∧ ∀ ħ T : ℝ, 0 < ħ → 0 < T → ∀ ρ : ℝ → H →L[ℂ] H,
      IsVonNeumannEvolution ħ (slowHamiltonian K T) ρ → ∀ ρ₀ : DensityOperator H, ρ 0 = ρ₀.op →
      ∀ t ∈ Icc 0 T,
        ‖⟪n₁ (t / T), ρ t (n₂ (t / T))⟫_ℂ
          - adiabaticPhase E₁ n₁ ħ T t * conj (adiabaticPhase E₂ n₂ ħ T t)
            * ⟪n₁ 0, ρ₀.op (n₂ 0)⟫_ℂ‖ ≤ C * ħ / T := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := h₁.exists_norm_sub_le
  obtain ⟨C₂, hC₂0, hC₂⟩ := h₂.exists_norm_sub_le
  refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun ħ T hħ hT ρ hρ ρ₀ h0 t ht => ?_⟩
  set U := propagator ħ (slowHamiltonian K T) t with hU
  have hUU : U * star U = 1 :=
    propagator_mul_star_self (ħ := ħ) hρ.continuous_ham t
  have hUU' : star U * U = 1 := star_propagator_mul_self (ħ := ħ) hρ.continuous_ham t
  have hUn : ‖star U‖ ≤ 1 := by
    rw [norm_star]
    exact norm_le_one_of_star_mul_self hUU'
  -- `U†` carries the eigenvector back to its initial value
  have hback : ∀ (lam : ℂ) (x y : H), ‖lam‖ = 1 → ‖star U y - conj lam • x‖ ≤ ‖U x - lam • y‖ := by
    intro lam x y hlam
    have hl : conj lam * lam = 1 := by
      rw [Complex.conj_mul', hlam]
      norm_num
    have h1 : star U y - conj lam • x = -(conj lam • star U (U x - lam • y)) := by
      have h2 : star U (U x) = x := by
        rw [← mul_apply_eq_comp, hUU', one_apply_eq_self]
      rw [map_sub, map_smul, h2, smul_sub, smul_smul, hl, one_smul, neg_sub]
    rw [h1, norm_neg, norm_smul, RCLike.norm_conj, hlam, one_mul]
    exact ((star U).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hUn)
  set l₁ := adiabaticPhase E₁ n₁ ħ T t with hl₁
  set l₂ := adiabaticPhase E₂ n₂ ħ T t with hl₂
  set a := star U (n₁ (t / T)) with ha
  set b := star U (n₂ (t / T)) with hb
  set a₀ := conj l₁ • n₁ 0 with ha₀
  set b₀ := conj l₂ • n₂ 0 with hb₀
  have hda : ‖a - a₀‖ ≤ C₁ * ħ / T :=
    (hback l₁ _ _ (norm_adiabaticPhase _ _ _ _ _)).trans (hC₁ ħ T hħ hT t ht)
  have hdb : ‖b - b₀‖ ≤ C₂ * ħ / T :=
    (hback l₂ _ _ (norm_adiabaticPhase _ _ _ _ _)).trans (hC₂ ħ T hħ hT t ht)
  have hρt : ⟪n₁ (t / T), ρ t (n₂ (t / T))⟫_ℂ = ⟪a, ρ₀.op b⟫_ℂ := by
    have h3 : ρ t = U * ρ₀.op * star U := by
      conv_lhs => rw [hρ.eq_evolve, h0]
      rfl
    rw [h3, mul_apply_eq_comp, mul_apply_eq_comp, ha, hb,
      ContinuousLinearMap.star_eq_adjoint U, ContinuousLinearMap.adjoint_inner_left]
  have hmain : l₁ * conj l₂ * ⟪n₁ 0, ρ₀.op (n₂ 0)⟫_ℂ = ⟪a₀, ρ₀.op b₀⟫_ℂ := by
    rw [ha₀, hb₀, map_smul, inner_smul_left, inner_smul_right, Complex.conj_conj]
    ring
  have hsplit : ⟪a, ρ₀.op b⟫_ℂ - ⟪a₀, ρ₀.op b₀⟫_ℂ
      = ⟪a - a₀, ρ₀.op b⟫_ℂ + ⟪a₀, ρ₀.op (b - b₀)⟫_ℂ := by
    rw [inner_sub_left, map_sub, inner_sub_right]
    ring
  have hρn : ∀ x : H, ‖ρ₀.op x‖ ≤ ‖x‖ := fun x =>
    (ρ₀.op.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_op_le_one ρ₀))
  have hbn : ‖b‖ ≤ 1 := by
    refine ((star U).le_opNorm _).trans ?_
    rw [h₂.norm_vec, mul_one]
    exact hUn
  have ha₀n : ‖a₀‖ = 1 := by
    rw [ha₀, norm_smul, RCLike.norm_conj, hl₁, norm_adiabaticPhase, h₁.norm_vec, mul_one]
  rw [hρt, hmain, hsplit]
  refine (norm_add_le _ _).trans ?_
  have e1 : ‖⟪a - a₀, ρ₀.op b⟫_ℂ‖ ≤ C₁ * ħ / T := by
    refine (norm_inner_le_norm _ _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) ((hρn b).trans hbn)).trans hda
  have e2 : ‖⟪a₀, ρ₀.op (b - b₀)⟫_ℂ‖ ≤ C₂ * ħ / T := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [ha₀n, one_mul]
    exact (hρn _).trans hdb
  refine (add_le_add e1 e2).trans (le_of_eq ?_)
  ring

end PhysicsMath.QuantumMechanics.AdiabaticTheorem
