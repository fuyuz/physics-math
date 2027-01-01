module

public import Mathlib.Algebra.Star.CHSH
public import Mathlib.LinearAlgebra.Complex.Module
public import PhysicsMath.QuantumMechanics.Nonlocality.Quantum

/-!
# The CHSH inequality and Tsirelson's bound

Two settings and two outcomes `±1` for each party.

## Main results
- `IsLocal.abs_chshAt_le_two`, `IsLocal.abs_chsh_le_two`: **CHSH inequality**: for every local
  model `|E(0,0) + E(0,1) + E(1,0) - E(1,1)| ≤ 2`, and the same for the minus sign elsewhere
- `IsQuantumModel.abs_chsh_le_tsirelson`, `IsQuantum.abs_chshAt_le_tsirelson`: **Tsirelson's
  bound**: every quantum correlation, for all finite-dimensional systems and all states, has
  `|CHSH| ≤ 2√2`

The operator inequality behind Tsirelson's bound is `tsirelson_inequality` of Mathlib.

## References
- J. F. Clauser, M. A. Horne, A. Shimony, R. A. Holt, *Proposed experiment to test local
  hidden-variable theories*, Phys. Rev. Lett. 23, 880 (1969)
- B. S. Cirel'son, *Quantum generalizations of Bell's inequality*, Lett. Math. Phys. 4, 93 (1980)
-/

@[expose] public section

open scoped TensorProduct

namespace PhysicsMath.QuantumMechanics.Nonlocality

open Foundations Composite MixedStates MixedStates.DensityOperator

/-- The correlator of a deterministic strategy is the product of the two values. -/
theorem correlator_deterministic {X Y : Type*} (f : X → Fin 2) (g : Y → Fin 2) (x : X) (y : Y) :
    correlator (deterministic f g) x y = sign (f x) * sign (g y) := by
  have h : ∀ k : Fin 2, ∑ a : Fin 2, sign a * (if k = a then 1 else 0) = sign k := fun k => by
    simp
  rw [correlator]
  conv_rhs => rw [← h (f x), ← h (g y), Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [deterministic]
  ring

/-- The correlator of a mixture is the mixture of the correlators. -/
theorem IsDeterministicMixture.correlator_eq {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {q : (X → Fin 2) × (Y → Fin 2) → ℝ}
    {p : Behaviour (Fin 2) (Fin 2) X Y} (h : IsDeterministicMixture q p) (x : X) (y : Y) :
    correlator p x y = ∑ s, q s * (sign (s.1 x) * sign (s.2 y)) := by
  simp only [← correlator_deterministic, correlator, h.eq_sum, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun s _ => ?_
  ring

/-- **CHSH inequality**: every local model satisfies all eight CHSH inequalities. -/
theorem IsLocal.abs_chshAt_le_two {p : Behaviour (Fin 2) (Fin 2) (Fin 2) (Fin 2)}
    (h : IsLocal p) (x' y' : Fin 2) : |chshAt p x' y'| ≤ 2 := by
  obtain ⟨q, hq⟩ := isLocal_iff_exists_weights.mp h
  have hdet : ∀ f g : Fin 2 → Fin 2,
      |∑ x, ∑ y, (if x = x' ∧ y = y' then (-1 : ℝ) else 1) * (sign (f x) * sign (g y))| ≤ 2 := by
    intro f g
    have hs : ∀ a : Fin 2, sign a = 1 ∨ sign a = -1 := fun a => by fin_cases a <;> simp
    simp only [Fin.sum_univ_two]
    rcases hs (f 0) with h0 | h0 <;> rcases hs (f 1) with h1 | h1 <;>
      rcases hs (g 0) with h2 | h2 <;> rcases hs (g 1) with h3 | h3 <;>
      rw [h0, h1, h2, h3] <;> fin_cases x' <;> fin_cases y' <;> norm_num
  have heq : chshAt p x' y' = ∑ s, q s * ∑ x, ∑ y,
      (if x = x' ∧ y = y' then (-1 : ℝ) else 1) * (sign (s.1 x) * sign (s.2 y)) := by
    simp only [chshAt, hq.correlator_eq, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [heq]
  calc |∑ s, q s * _| ≤ ∑ s, q s * 2 :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun s _ => by
          rw [abs_mul, abs_of_nonneg (hq.nonneg s)]
          exact mul_le_mul_of_nonneg_left (hdet _ _) (hq.nonneg s)
    _ = 2 := by rw [← Finset.sum_mul, hq.sum_eq_one, one_mul]

/-- **CHSH inequality**: `|E(0,0) + E(0,1) + E(1,0) - E(1,1)| ≤ 2` for every local model. -/
theorem IsLocal.abs_chsh_le_two {p : Behaviour (Fin 2) (Fin 2) (Fin 2) (Fin 2)}
    (h : IsLocal p) : |chsh p| ≤ 2 := by
  rw [← chshAt_one_one]
  exact h.abs_chshAt_le_two 1 1

/-! ## Tsirelson's bound -/

/-- Tsirelson's operator inequality evaluated in a density operator. -/
theorem expectation_le_of_isCHSHTuple {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : DensityOperator H)
    {A₀ A₁ B₀ B₁ : H →L[ℂ] H} (h : IsCHSHTuple A₀ A₁ B₀ B₁) :
    ρ.expectation (A₀ * B₀) + ρ.expectation (A₀ * B₁) + ρ.expectation (A₁ * B₀)
      - ρ.expectation (A₁ * B₁) ≤ 2 * √2 := by
  have h2 := expectation_nonneg ρ (sub_nonneg.mpr (tsirelson_inequality _ _ _ _ h))
  have h3 : √2 ^ 3 = 2 * √2 := by
    rw [pow_succ, Real.sq_sqrt two_pos.le]
  have h4 : ρ.expectation (√2 ^ 3 • 1) = 2 * √2 := by
    rw [← Complex.coe_smul, expectation_smul, expectation_one, mul_one, h3]
  rw [expectation_sub, expectation_sub, expectation_add, expectation_add, h4] at h2
  linarith

variable {H₁ H₂ : Type*}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
  [CompleteSpace H₂]

/-- The `±1` observables of the two parts form a CHSH tuple in the sense of Mathlib. -/
theorem isCHSHTuple_of_involutions (S₀ S₁ : H₁ →L[ℂ] H₁) (T₀ T₁ : H₂ →L[ℂ] H₂)
    (hS₀ : IsSelfAdjoint S₀) (hS₁ : IsSelfAdjoint S₁) (hT₀ : IsSelfAdjoint T₀)
    (hT₁ : IsSelfAdjoint T₁) (hS₀' : S₀ * S₀ = 1) (hS₁' : S₁ * S₁ = 1) (hT₀' : T₀ * T₀ = 1)
    (hT₁' : T₁ * T₁ = 1) :
    IsCHSHTuple (S₀.rTensor H₂) (S₁.rTensor H₂) (T₀.lTensor H₁) (T₁.lTensor H₁) := by
  have hA : ∀ S : H₁ →L[ℂ] H₁, S * S = 1 → S.rTensor H₂ ^ 2 = 1 := fun S h => by
    rw [sq, ← ContinuousLinearMap.rTensor_mul, h, ContinuousLinearMap.rTensor_one]
  have hB : ∀ T : H₂ →L[ℂ] H₂, T * T = 1 → T.lTensor H₁ ^ 2 = 1 := fun T h => by
    rw [sq, ← ContinuousLinearMap.lTensor_mul, h, ContinuousLinearMap.lTensor_one]
  have sA : ∀ S : H₁ →L[ℂ] H₁, IsSelfAdjoint S → star (S.rTensor H₂) = S.rTensor H₂ :=
    fun S h => by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_rTensor,
        ← ContinuousLinearMap.star_eq_adjoint, h.star_eq]
  have sB : ∀ T : H₂ →L[ℂ] H₂, IsSelfAdjoint T → star (T.lTensor H₁) = T.lTensor H₁ :=
    fun T h => by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_lTensor,
        ← ContinuousLinearMap.star_eq_adjoint, h.star_eq]
  exact ⟨hA _ hS₀', hA _ hS₁', hB _ hT₀', hB _ hT₁', sA _ hS₀, sA _ hS₁, sB _ hT₀, sB _ hT₁,
    commute_rTensor_lTensor _ _, commute_rTensor_lTensor _ _, commute_rTensor_lTensor _ _,
    commute_rTensor_lTensor _ _⟩

/-- **Tsirelson's bound**: every quantum model, in every state of finite-dimensional systems, has
`|E(0,0) + E(0,1) + E(1,0) - E(1,1)| ≤ 2√2`. -/
theorem IsQuantumModel.abs_chsh_le_tsirelson {ρ : DensityOperator (H₁ ⊗[ℂ] H₂)}
    {M : Fin 2 → ProjectiveMeasurement H₁ (Fin 2)}
    {N : Fin 2 → ProjectiveMeasurement H₂ (Fin 2)}
    {p : Behaviour (Fin 2) (Fin 2) (Fin 2) (Fin 2)} (h : IsQuantumModel ρ M N p) :
    |chsh p| ≤ 2 * √2 := by
  have hcorr : ∀ x y, correlator p x y
      = ρ.expectation ((signed (M x)).rTensor H₂ * (signed (N y)).lTensor H₁) := fun x y => by
    rw [h.correlator_eq]
    congr 1
  have T := isCHSHTuple_of_involutions (signed (M 0)) (signed (M 1)) (signed (N 0))
    (signed (N 1)) (isSelfAdjoint_signed _) (isSelfAdjoint_signed _) (isSelfAdjoint_signed _)
    (isSelfAdjoint_signed _) (signed_mul_self _) (signed_mul_self _) (signed_mul_self _)
    (signed_mul_self _)
  -- The lower bound is the upper bound for the observables `-B`.
  have T' := isCHSHTuple_of_involutions (signed (M 0)) (signed (M 1)) (-signed (N 0))
    (-signed (N 1)) (isSelfAdjoint_signed _) (isSelfAdjoint_signed _)
    (isSelfAdjoint_signed _).neg (isSelfAdjoint_signed _).neg (signed_mul_self _)
    (signed_mul_self _) (by rw [neg_mul_neg, signed_mul_self])
    (by rw [neg_mul_neg, signed_mul_self])
  have hneg : ∀ (S : H₁ →L[ℂ] H₁) (T : H₂ →L[ℂ] H₂),
      ρ.expectation (S.rTensor H₂ * (-T).lTensor H₁)
        = -ρ.expectation (S.rTensor H₂ * T.lTensor H₁) := fun S T => by
    have : (-T).lTensor H₁ = ((-1 : ℝ) : ℂ) • T.lTensor H₁ := by
      refine ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' fun x y => ?_)
      simp
    rw [this, mul_smul_comm, expectation_smul, neg_one_mul]
  have up := expectation_le_of_isCHSHTuple ρ T
  have low := expectation_le_of_isCHSHTuple ρ T'
  simp only [hneg] at low
  rw [chsh, abs_le]
  simp only [hcorr]
  exact ⟨by linarith, up⟩

/-- Exchanging the names of the settings turns any of the CHSH expressions into `chsh`. -/
theorem chshAt_eq_chsh_relabel (p : Behaviour (Fin 2) (Fin 2) (Fin 2) (Fin 2))
    (x' y' : Fin 2) :
    chshAt p x' y' = chsh fun a b x y => p a b (x + x' + 1) (y + y' + 1) := by
  have h : ∀ x y, correlator (fun a b x y => p a b (x + x' + 1) (y + y' + 1)) x y
      = correlator p (x + x' + 1) (y + y' + 1) := fun _ _ => rfl
  simp only [chsh, h]
  fin_cases x' <;> fin_cases y' <;> simp [chshAt, Fin.sum_univ_two] <;> ring

/-- **Tsirelson's bound** for all eight CHSH expressions. -/
theorem IsQuantumModel.abs_chshAt_le_tsirelson {ρ : DensityOperator (H₁ ⊗[ℂ] H₂)}
    {M : Fin 2 → ProjectiveMeasurement H₁ (Fin 2)}
    {N : Fin 2 → ProjectiveMeasurement H₂ (Fin 2)}
    {p : Behaviour (Fin 2) (Fin 2) (Fin 2) (Fin 2)} (h : IsQuantumModel ρ M N p)
    (x' y' : Fin 2) : |chshAt p x' y'| ≤ 2 * √2 := by
  rw [chshAt_eq_chsh_relabel]
  have h' : IsQuantumModel ρ (fun x => M (x + x' + 1)) (fun y => N (y + y' + 1))
      (fun a b x y => p a b (x + x' + 1) (y + y' + 1)) := ⟨fun _ _ => h.born _ _⟩
  exact h'.abs_chsh_le_tsirelson

/-- **Tsirelson's bound**: `|CHSH| ≤ 2√2` for every quantum behaviour. -/
theorem IsQuantum.abs_chshAt_le_tsirelson {p : Behaviour (Fin 2) (Fin 2) (Fin 2) (Fin 2)}
    (h : IsQuantum p) (x' y' : Fin 2) : |chshAt p x' y'| ≤ 2 * √2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ρ, M, N, h⟩ := h
  exact h.abs_chshAt_le_tsirelson x' y'

end PhysicsMath.QuantumMechanics.Nonlocality
