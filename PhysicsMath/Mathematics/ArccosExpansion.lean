module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# `arccos y - y √(1-y²)` for small `y`

`arccos y - y √(1-y²) = π/2 - 2y + ρ` with `0 ≤ ρ ≤ (2/3) y³`. No physical assumption is used.

## Main results
- `arccos_sub_mul_sqrt_bounds`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Real Set

/-- The remainder of the expansion of `arccos y - y √(1-y²)` at `0`. -/
theorem arccos_sub_mul_sqrt_bounds {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    π / 2 - 2 * y ≤ arccos y - y * √(1 - y ^ 2) ∧
      arccos y - y * √(1 - y ^ 2) ≤ π / 2 - 2 * y + 2 / 3 * y ^ 3 := by
  set f : ℝ → ℝ := fun u => 2 * u - arcsin u - u * √(1 - u ^ 2) with hf
  have hc : Continuous f :=
    ((continuous_const.mul continuous_id).sub continuous_arcsin).sub
      (continuous_id.mul (continuous_const.sub (continuous_id.pow 2)).sqrt)
  have df : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt f (2 - 2 * √(1 - u ^ 2)) u := by
    intro u hu
    have hpos : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hs : √(1 - u ^ 2) ^ 2 = 1 - u ^ 2 := sq_sqrt hpos.le
    have hs0 : √(1 - u ^ 2) ≠ 0 := (sqrt_pos.2 hpos).ne'
    have d1 : HasDerivAt (fun u => 1 - u ^ 2) (-(2 * u)) u := by
      simpa using (hasDerivAt_pow 2 u).const_sub 1
    refine ((((hasDerivAt_id u).const_mul 2).sub (hasDerivAt_arcsin
      (by linarith [hu.1]) hu.2.ne)).sub ((hasDerivAt_id u).mul (d1.sqrt hpos.ne'))).congr_deriv
      ?_
    simp only [id]
    field_simp
    linear_combination hs
  have mono : ∀ g g' : ℝ → ℝ, Continuous g → (∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' u) u) →
      (∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ g' u) → g 0 ≤ g y := by
    intro g g' hg hd hn
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1) hg.continuousOn
      (f' := g') (fun u hu => ?_) (fun u hu => ?_) ⟨le_rfl, zero_le_one⟩ ⟨h0, h1⟩ h0
    · rw [interior_Icc] at hu ⊢
      exact (hd u hu).hasDerivWithinAt
    · rw [interior_Icc] at hu
      exact hn u hu
  have root : ∀ u ∈ Ioo (0 : ℝ) 1, 1 - u ^ 2 ≤ √(1 - u ^ 2) ∧ √(1 - u ^ 2) ≤ 1 := by
    intro u hu
    have hpos : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hle : 1 - u ^ 2 ≤ 1 := by nlinarith
    have h1 : √(1 - u ^ 2) ≤ 1 := by simpa using sqrt_le_sqrt hle
    have := mul_le_of_le_one_right (sqrt_nonneg (1 - u ^ 2)) h1
    rw [mul_self_sqrt hpos] at this
    exact ⟨this, h1⟩
  have low := mono f _ hc df fun u hu => by linarith [(root u hu).2]
  have up := mono (fun u => 2 / 3 * u ^ 3 - f u)
    (fun u => 2 / 3 * (3 * u ^ 2) - (2 - 2 * √(1 - u ^ 2)))
    ((continuous_const.mul (continuous_pow 3)).sub hc)
    (fun u hu => by
      simpa using ((hasDerivAt_pow 3 u).const_mul (2 / 3)).fun_sub (df u hu))
    fun u hu => by linarith [(root u hu).1]
  have f0 : f 0 = 0 := by simp [hf]
  simp only [f0] at low up
  have e : arccos y - y * √(1 - y ^ 2) = π / 2 - 2 * y + f y := by
    simp only [hf, arccos]
    ring
  rw [e]
  exact ⟨by linarith, by
    have : 0 ≤ 2 / 3 * y ^ 3 - f y := by simpa using up
    linarith⟩

end PhysicsMath.Mathematics
