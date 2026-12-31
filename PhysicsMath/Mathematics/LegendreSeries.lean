module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PhysicsMath.Mathematics.LegendreGenerating

/-!
# Series of Legendre polynomials with summable complex coefficients

For `∑ ‖c_l‖ < ∞` the series `∑ c_l P_l(x)` converges uniformly on `[-1, 1]`, and
`∫_{-1}^{1} |∑ c_l P_l|² = ∑ 2|c_l|²/(2l + 1)`. Pure mathematics; no physical assumption is used.

## Main results
- `continuousOn_tsum_legendrePoly`
- `integral_normSq_tsum_legendrePoly`: **Parseval's identity**

## References
- E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, ch. XV
-/

@[expose] public section

open Polynomial Complex Filter Set Finset MeasureTheory
open scoped ComplexConjugate Topology

namespace PhysicsMath.Mathematics

/-- Orthogonality for finite sums with complex coefficients. -/
theorem integral_normSq_sum_legendrePoly (c : ℕ → ℂ) (s : Finset ℕ) :
    ∫ x in (-1 : ℝ)..1, ‖∑ l ∈ s, c l * (((legendrePoly l).eval x : ℝ) : ℂ)‖ ^ 2
      = ∑ l ∈ s, 2 * ‖c l‖ ^ 2 / (2 * l + 1) := by
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℝ → ℝ, ∀ l x, (legendrePoly l).eval x = P l x := ⟨_, fun _ _ => rfl⟩
  simp only [hP]
  have hPc : ∀ l, Continuous (P l) := fun l => by
    rw [← funext (hP l)]
    exact Polynomial.continuous _
  apply ofReal_injective
  have e : ∀ x, ((‖∑ l ∈ s, c l * ((P l x : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ)
      = ∑ l ∈ s, ∑ m ∈ s, c l * conj (c m) * ((P l x * P m x : ℝ) : ℂ) := by
    intro x
    rw [ofReal_pow, ← mul_conj', map_sum, sum_mul_sum]
    refine sum_congr rfl fun l _ => sum_congr rfl fun m _ => ?_
    rw [map_mul, conj_ofReal, ofReal_mul]
    ring
  have hi : ∀ l m, IntervalIntegrable
      (fun x => c l * conj (c m) * ((P l x * P m x : ℝ) : ℂ)) volume (-1) 1 := fun l m =>
    (continuous_const.mul
      (continuous_ofReal.comp ((hPc l).mul (hPc m)))).intervalIntegrable _ _
  have term : ∀ l m, ∫ x in (-1 : ℝ)..1, c l * conj (c m) * ((P l x * P m x : ℝ) : ℂ)
      = c l * conj (c m) * ((if l = m then (2 : ℝ) / (2 * l + 1) else 0 : ℝ) : ℂ) := by
    intro l m
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      show ∫ x in (-1 : ℝ)..1, P l x * P m x = if l = m then (2 : ℝ) / (2 * l + 1) else 0 by
        simp only [← hP, integral_legendrePoly_mul]]
  rw [← intervalIntegral.integral_ofReal]
  simp only [e]
  rw [intervalIntegral.integral_finsetSum fun l _ => by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum s fun m _ => hi l m, ofReal_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [intervalIntegral.integral_finsetSum fun m _ => hi l m]
  simp only [term, apply_ite ((↑) : ℝ → ℂ), ofReal_zero, mul_ite, mul_zero, sum_ite_eq,
    ite_eq_left hl]
  rw [mul_conj']
  push_cast
  ring

private theorem norm_mul_eval_legendrePoly_le (c : ℂ) (l : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖c * (((legendrePoly l).eval x : ℝ) : ℂ)‖ ≤ ‖c‖ := by
  rw [norm_mul, norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg c) (abs_eval_legendrePoly_le_one (abs_le.2 hx) l)

theorem summable_mul_eval_legendrePoly {c : ℕ → ℂ} (hc : Summable fun l => ‖c l‖) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    Summable fun l => c l * (((legendrePoly l).eval x : ℝ) : ℂ) :=
  .of_norm_bounded hc fun l => norm_mul_eval_legendrePoly_le (c l) l hx

theorem continuousOn_tsum_legendrePoly {c : ℕ → ℂ} (hc : Summable fun l => ‖c l‖) :
    ContinuousOn (fun x => ∑' l, c l * (((legendrePoly l).eval x : ℝ) : ℂ)) (Icc (-1) 1) :=
  continuousOn_tsum (fun _ => (continuous_const.mul
    (continuous_ofReal.comp (Polynomial.continuous _))).continuousOn) hc
    fun l _ hx => norm_mul_eval_legendrePoly_le (c l) l hx

/-- **Parseval's identity**: `∫_{-1}^{1} |∑ c_l P_l|² = ∑ 2|c_l|²/(2l + 1)`. -/
theorem integral_normSq_tsum_legendrePoly {c : ℕ → ℂ} (hc : Summable fun l => ‖c l‖) :
    ∫ x in (-1 : ℝ)..1, ‖∑' l, c l * (((legendrePoly l).eval x : ℝ) : ℂ)‖ ^ 2
      = ∑' l, 2 * ‖c l‖ ^ 2 / (2 * l + 1) := by
  have hs : Summable fun l : ℕ => 2 * ‖c l‖ ^ 2 / (2 * l + 1) := by
    refine .of_nonneg_of_le (fun _ => by positivity) (fun l => ?_)
      (hc.mul_left (2 * ∑' l, ‖c l‖))
    have h1 : ‖c l‖ ≤ ∑' l, ‖c l‖ := hc.le_tsum l fun _ _ => norm_nonneg _
    refine (div_le_self (by positivity) (by
      have := Nat.cast_nonneg (α := ℝ) l
      linarith)).trans ?_
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  refine tendsto_nhds_unique ?_ hs.hasSum.tendsto_sum_nat
  simp only [← integral_normSq_sum_legendrePoly]
  have hI : uIoc (-1 : ℝ) 1 ⊆ Icc (-1) 1 := by
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Ioc_subset_Icc_self
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => (∑' l, ‖c l‖) ^ 2) (.of_forall fun n => ?_) (.of_forall fun n => ?_)
    intervalIntegrable_const (.of_forall fun x hx => ?_)
  · exact ((continuous_finsetSum _ fun l _ => continuous_const.mul
      (continuous_ofReal.comp (Polynomial.continuous _))).norm.pow 2).aestronglyMeasurable
  · refine .of_forall fun x hx => ?_
    rw [norm_pow, norm_norm]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    exact (norm_sum_le _ _).trans ((sum_le_sum fun l _ =>
      norm_mul_eval_legendrePoly_le (c l) l (hI hx)).trans
        (hc.sum_le_tsum _ fun _ _ => norm_nonneg _))
  · exact ((summable_mul_eval_legendrePoly hc (hI hx)).hasSum.tendsto_sum_nat.norm.pow 2)

end PhysicsMath.Mathematics
