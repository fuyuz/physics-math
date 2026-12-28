module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Dyson series

In a Banach algebra, the linear differential equation `Y' = A(t) Y`, `Y 0 = 1`, with a continuous
coefficient `A` has a solution for all times. It is given by the series of iterated integrals
`1 + ∫ A + ∫ A ∫ A + ⋯`. Pure analysis; no physical assumption is used.

## Main definitions
- `dysonTerm A n`: the `n`-th iterated integral
- `dysonSeries A`: the sum of the series

## Main results
- `norm_dysonTerm_le`: `‖Dₙ t‖ ≤ ‖1‖ (M |t|)ⁿ / n!` if `‖A s‖ ≤ M` between `0` and `t`
- `dysonSeries_zero`, `hasDerivAt_dysonSeries`: the series solves the equation
-/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped Nat Interval

namespace PhysicsMath.Mathematics

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- The `n`-th term of the Dyson series: `D₀ = 1`, `D_{n+1} t = ∫ s in 0..t, A s * Dₙ s`. -/
noncomputable def dysonTerm (A : ℝ → 𝔸) : ℕ → ℝ → 𝔸
  | 0 => fun _ => 1
  | n + 1 => fun t => ∫ s in (0 : ℝ)..t, A s * dysonTerm A n s

/-- The Dyson series `∑ Dₙ t`. -/
noncomputable def dysonSeries (A : ℝ → 𝔸) (t : ℝ) : 𝔸 := ∑' n, dysonTerm A n t

variable {A : ℝ → 𝔸}

omit [CompleteSpace 𝔸] in
/-- Every term is continuous. -/
theorem continuous_dysonTerm (hA : Continuous A) : ∀ n, Continuous (dysonTerm A n)
  | 0 => continuous_const
  | n + 1 => continuous_primitive
      (fun _ _ => (hA.mul (continuous_dysonTerm hA n)).intervalIntegrable _ _) 0

/-- `d D_{n+1} / dt = A Dₙ`. -/
theorem hasDerivAt_dysonTerm_succ (hA : Continuous A) (n : ℕ) (t : ℝ) :
    HasDerivAt (dysonTerm A (n + 1)) (A t * dysonTerm A n t) t :=
  (hA.mul (continuous_dysonTerm hA n)).integral_hasStrictDerivAt 0 t |>.hasDerivAt

omit [CompleteSpace 𝔸] in
/-- The terms decay like those of the exponential series. -/
theorem norm_dysonTerm_le {M T : ℝ} (hM : ∀ s ∈ Icc (-T) T, ‖A s‖ ≤ M)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc (-T) T) :
    ‖dysonTerm A n t‖ ≤ ‖(1 : 𝔸)‖ * (M * |t|) ^ n / n ! := by
  induction n generalizing t with
  | zero => simp [dysonTerm]
  | succ n ih =>
    have h0 : (0 : ℝ) ∈ Icc (-T) T := by
      constructor <;> linarith [ht.1, ht.2]
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 h0)
    set c : ℝ := M * (‖(1 : 𝔸)‖ * M ^ n / n !) with hc
    have hbound : ∀ᵐ s, s ∈ Ι (0 : ℝ) t → ‖A s * dysonTerm A n s‖ ≤ c * |s - 0| ^ n := by
      refine Filter.Eventually.of_forall fun s hs => ?_
      have hsT : s ∈ Icc (-T) T := uIcc_subset_Icc h0 ht (uIoc_subset_uIcc hs)
      refine (norm_mul_le _ _).trans ?_
      refine (mul_le_mul (hM s hsT) (ih hsT) (norm_nonneg _) hM0).trans (le_of_eq ?_)
      rw [hc, sub_zero, mul_pow]
      ring
    have hint : IntervalIntegrable (fun s : ℝ => c * |s - 0| ^ n) volume 0 t :=
      (by fun_prop : Continuous fun s : ℝ => c * |s - 0| ^ n).intervalIntegrable _ _
    have hpow : |∫ s in (0 : ℝ)..t, |s - 0| ^ n| = |t| ^ (n + 1) / (n + 1) := by
      rw [abs_integral_eq_abs_integral_uIoc, integral_pow_abs_sub_uIoc, sub_zero,
        abs_of_nonneg (by positivity)]
    refine (norm_integral_le_abs_of_norm_le ((ae_restrict_iff' measurableSet_uIoc).2 hbound)
      hint).trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul, abs_mul, hpow, abs_of_nonneg (by positivity : 0 ≤ c),
      hc, Nat.factorial_succ, mul_pow, pow_succ M n]
    push_cast
    field_simp

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
private theorem summable_bound (M T : ℝ) :
    Summable fun n : ℕ => ‖(1 : 𝔸)‖ * (M * T) ^ n / n ! := by
  simp only [mul_div_assoc]
  exact (Real.summable_pow_div_factorial (M * T)).mul_left _

omit [CompleteSpace 𝔸] in
/-- On a bounded time interval, the terms have a summable bound. -/
private theorem exists_bound (hA : Continuous A) (T : ℝ) :
    ∃ M, 0 ≤ M ∧ (∀ s ∈ Icc (-T) T, ‖A s‖ ≤ M) ∧
      ∀ n, ∀ t ∈ Icc (-T) T, ‖dysonTerm A n t‖ ≤ ‖(1 : 𝔸)‖ * (M * T) ^ n / n ! := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    hA.continuousOn
  have hM' : ∀ s ∈ Icc (-T) T, ‖A s‖ ≤ max M 0 := fun s hs => (hM s hs).trans (le_max_left _ _)
  refine ⟨max M 0, le_max_right _ _, hM', fun n t ht => ?_⟩
  refine (norm_dysonTerm_le hM' n ht).trans ?_
  have : |t| ≤ T := abs_le.2 ht
  gcongr

/-- The Dyson series converges absolutely. -/
theorem summable_dysonTerm (hA : Continuous A) (t : ℝ) : Summable fun n => dysonTerm A n t := by
  obtain ⟨M, -, -, h⟩ := exists_bound hA |t|
  exact Summable.of_norm_bounded (summable_bound (𝔸 := 𝔸) M |t|) fun n =>
    h n t (abs_le.1 le_rfl)

omit [CompleteSpace 𝔸] in
/-- The Dyson series equals `1` at time zero. -/
theorem dysonSeries_zero (A : ℝ → 𝔸) : dysonSeries A 0 = 1 := by
  rw [dysonSeries, tsum_eq_single 0 fun n hn => ?_]
  · simp [dysonTerm]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp [dysonTerm]

/-- **The Dyson series solves `Y' = A Y`.** -/
theorem hasDerivAt_dysonSeries (hA : Continuous A) (t : ℝ) :
    HasDerivAt (dysonSeries A) (A t * dysonSeries A t) t := by
  set T : ℝ := |t| + 1 with hT
  obtain ⟨M, hM0, hM, h⟩ := exists_bound hA T
  have ht : t ∈ Ioo (-T) T := abs_lt.1 (by simp [hT])
  have h0 : (0 : ℝ) ∈ Ioo (-T) T := by
    have : 0 < T := by positivity
    exact ⟨by linarith, this⟩
  have hsum : HasDerivAt (fun s => ∑' n, dysonTerm A (n + 1) s)
      (∑' n, A t * dysonTerm A n t) t := by
    refine hasDerivAt_tsum_of_isPreconnected (t := Ioo (-T) T)
      (u := fun n => M * (‖(1 : 𝔸)‖ * (M * T) ^ n / n !))
      ((summable_bound (𝔸 := 𝔸) M T).mul_left M) isOpen_Ioo isPreconnected_Ioo
      (fun n s _ => hasDerivAt_dysonTerm_succ hA n s) (fun n s hs => ?_) h0 ?_ ht
    · have hs' := Ioo_subset_Icc_self hs
      exact (norm_mul_le _ _).trans (mul_le_mul (hM s hs') (h n s hs') (norm_nonneg _) hM0)
    · simp only [dysonTerm, integral_same]
      exact summable_zero
  have heq : dysonSeries A = fun s => 1 + ∑' n, dysonTerm A (n + 1) s := by
    funext s
    rw [dysonSeries, (summable_dysonTerm hA s).tsum_eq_zero_add]
    rfl
  rw [(summable_dysonTerm hA t).tsum_mul_left] at hsum
  rw [heq]
  refine (hsum.const_add 1).congr_deriv ?_
  rw [show ∑' n, dysonTerm A n t = dysonSeries A t from rfl, heq]

end PhysicsMath.Mathematics
