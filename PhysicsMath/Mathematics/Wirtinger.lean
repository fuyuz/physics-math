module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Wirtinger's inequality

For a continuously differentiable function that vanishes at both ends of `[0, d]`,
`(π/d)² ∫ φ² ≤ ∫ φ'²`. The proof completes a square with the solution `λ tan (λ (d/2 - x))` of
the Riccati equation `g' = -(λ² + g²)` for `λ < π/d`, and then lets `λ` tend to `π/d`. Pure
analysis; no physical assumption is used.

## Main results
- `wirtinger`

## References
- G. H. Hardy, J. E. Littlewood, G. Pólya, *Inequalities* (1934), Theorem 257
-/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace PhysicsMath.Mathematics

/-- **Wirtinger's inequality** for functions that vanish at both ends of an interval. -/
theorem wirtinger {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {d : ℝ} (hd : 0 < d) (h0 : φ 0 = 0)
    (h1 : φ d = 0) :
    (π / d) ^ 2 * ∫ x in (0 : ℝ)..d, φ x ^ 2 ≤ ∫ x in (0 : ℝ)..d, deriv φ x ^ 2 := by
  have hc : Continuous φ := hφ.continuous
  have hc' : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have key : ∀ l ∈ Ioo 0 (π / d),
      l ^ 2 * ∫ x in (0 : ℝ)..d, φ x ^ 2 ≤ ∫ x in (0 : ℝ)..d, deriv φ x ^ 2 := by
    intro l hl
    have hld : l * d < π := (lt_div_iff₀ hd).1 hl.2
    have hcos : ∀ x ∈ uIcc 0 d, 0 < cos (l * (d / 2 - x)) := by
      intro x hx
      rw [uIcc_of_le hd.le] at hx
      have h2 := mul_le_mul_of_nonneg_left hx.1 hl.1.le
      have h3 := mul_le_mul_of_nonneg_left hx.2 hl.1.le
      exact cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    set g : ℝ → ℝ := fun x => l * tan (l * (d / 2 - x)) with hg
    have hgd : ∀ x ∈ uIcc 0 d, HasDerivAt g (-(l ^ 2 + g x ^ 2)) x := by
      intro x hx
      have hu : HasDerivAt (fun y => l * (d / 2 - y)) (-l) x := by
        simpa using ((hasDerivAt_id x).const_sub (d / 2)).const_mul l
      have ht := ((hasDerivAt_tan (hcos x hx).ne').comp x hu).const_mul l
      refine ht.congr_deriv ?_
      have h2 := (hcos x hx).ne'
      simp only [hg, tan_eq_sin_div_cos]
      generalize l * (d / 2 - x) = u at h2 ⊢
      field_simp
      linear_combination l ^ 2 * sin_sq_add_cos_sq u
    have hgc : ContinuousOn g (uIcc 0 d) :=
      fun x hx => (hgd x hx).continuousAt.continuousWithinAt
    set F' : ℝ → ℝ := fun x => -(l ^ 2 + g x ^ 2) * φ x ^ 2 + g x * (2 * φ x * deriv φ x)
    have hF : ∀ x ∈ uIcc 0 d, HasDerivAt (fun y => g y * φ y ^ 2) (F' x) x := by
      intro x hx
      have h2 := ((hφ.differentiable one_ne_zero) x).hasDerivAt.pow 2
      exact ((hgd x hx).mul h2).congr_deriv (by simp only [F', Pi.pow_apply]; push_cast; ring)
    have hF'c : ContinuousOn F' (uIcc 0 d) :=
      ((continuousOn_const.add (hgc.pow 2)).neg.mul (hc.pow 2).continuousOn).add
        (hgc.mul ((continuous_const.mul hc).mul hc').continuousOn)
    have hF'i := hF'c.intervalIntegrable (μ := volume)
    have hint : ∫ x in (0 : ℝ)..d, F' x = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hF'i, h0, h1]
      ring
    have hi1 : IntervalIntegrable (fun x => deriv φ x ^ 2) volume 0 d :=
      (hc'.pow 2).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x => l ^ 2 * φ x ^ 2) volume 0 d :=
      (continuous_const.mul (hc.pow 2)).intervalIntegrable _ _
    have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..d, (deriv φ x ^ 2 - l ^ 2 * φ x ^ 2 - F' x) := by
      refine intervalIntegral.integral_nonneg hd.le fun x _ => ?_
      have : deriv φ x ^ 2 - l ^ 2 * φ x ^ 2 - F' x = (deriv φ x - g x * φ x) ^ 2 := by
        simp only [F']
        ring
      rw [this]
      exact sq_nonneg _
    rw [intervalIntegral.integral_sub (hi1.sub hi2) hF'i, intervalIntegral.integral_sub hi1 hi2,
      hint, intervalIntegral.integral_const_mul] at hnonneg
    linarith
  have hlim : Tendsto (fun l : ℝ => l ^ 2 * ∫ x in (0 : ℝ)..d, φ x ^ 2) (𝓝[<] (π / d))
      (𝓝 ((π / d) ^ 2 * ∫ x in (0 : ℝ)..d, φ x ^ 2)) :=
    (((continuous_pow 2).mul continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsLT (div_pos pi_pos hd)) key)

end PhysicsMath.Mathematics
