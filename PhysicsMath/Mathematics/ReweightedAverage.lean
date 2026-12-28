module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# An observable with vanishing average over a family of symmetries of the measure

Let the maps `T g` preserve integrals, and let the average over `g` of `f (T g x)` vanish for every
`x`. If the weight `W` changes under `T g` by a factor `exp (t)` with `|t| ≤ m`, then the integral
of `f` with the weight `W` is at most `sup ‖f‖ (exp m - 1)` times the integral of `W`.

## Main results
- `norm_integral_smul_le_of_average_eq_zero`
-/

@[expose] public section

open MeasureTheory Real

namespace PhysicsMath.Mathematics

/-- `|exp t - 1| ≤ exp m - 1` for `|t| ≤ m`. -/
theorem abs_exp_sub_one_le_of_abs_le {t m : ℝ} (h : |t| ≤ m) : |exp t - 1| ≤ exp m - 1 := by
  refine abs_le.mpr ⟨?_, by gcongr; exact (abs_le.mp h).2⟩
  have h1 := exp_le_exp.mpr (abs_le.mp h).1
  have h2 := one_le_cosh m
  rw [cosh_eq] at h2
  linarith

variable {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {μ : Measure α} [SFinite μ] {ν : Measure β}
  [IsProbabilityMeasure ν]

theorem norm_integral_smul_le_of_average_eq_zero {T : β → α → α}
    (hT : ∀ g (k : α → F), ∫ x, k (T g x) ∂μ = ∫ x, k x ∂μ)
    {W : α → ℝ} (hW0 : ∀ x, 0 ≤ W x) (hW : Integrable W μ) {f : α → F} {M m : ℝ}
    (hM : ∀ x, ‖f x‖ ≤ M)
    (hint : Integrable (fun p : β × α => W (T p.1 p.2) • f (T p.1 p.2)) (ν.prod μ))
    (hfi : ∀ x, Integrable (fun g => f (T g x)) ν)
    (hWfi : ∀ x, Integrable (fun g => W (T g x) • f (T g x)) ν)
    (havg : ∀ x, ∫ g, f (T g x) ∂ν = 0) {t : β → α → ℝ}
    (hWT : ∀ g x, W (T g x) = W x * exp (t g x)) (ht : ∀ g x, |t g x| ≤ m) :
    ‖∫ x, W x • f x ∂μ‖ ≤ (∫ x, W x ∂μ) * (M * (exp m - 1)) := by
  have : Nonempty β := nonempty_of_isProbabilityMeasure ν
  have hswap : ∫ x, W x • f x ∂μ = ∫ x, ∫ g, W (T g x) • f (T g x) ∂ν ∂μ := by
    rw [← integral_integral_swap hint,
      integral_congr_ae (ae_of_all _ fun g => hT g fun x => W x • f x), integral_const,
      probReal_univ, one_smul]
  have hbound : ∀ x, ‖∫ g, W (T g x) • f (T g x) ∂ν‖ ≤ W x * (M * (exp m - 1)) := by
    intro x
    have hsub : ∫ g, W (T g x) • f (T g x) ∂ν = ∫ g, (W (T g x) - W x) • f (T g x) ∂ν := by
      have h2 : Integrable (fun g => W x • f (T g x)) ν := (hfi x).smul (W x)
      simp only [sub_smul]
      rw [integral_sub (hWfi x) h2, integral_smul, havg x, smul_zero, sub_zero]
    have hpt : ∀ g, ‖(W (T g x) - W x) • f (T g x)‖ ≤ W x * (M * (exp m - 1)) := fun g => by
      have h := abs_exp_sub_one_le_of_abs_le (ht g x)
      rw [norm_smul, hWT, ← mul_sub_one, norm_mul, norm_of_nonneg (hW0 x), norm_eq_abs,
        mul_assoc, mul_comm M]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul h (hM _) (norm_nonneg _) ((abs_nonneg _).trans h)) (hW0 x)
    rw [hsub]
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ hpt)).trans (by simp)
  rw [hswap, ← integral_mul_const]
  exact norm_integral_le_of_norm_le (hW.mul_const _) (ae_of_all _ hbound)

end PhysicsMath.Mathematics
