module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Jensen
public import PhysicsMath.Mathematics.Tanhc

/-!
# The hyperbolic tangent is concave for positive arguments

Pure mathematics; no physical assumption is used.

## Main results
- `concaveOn_tanh`: `tanh` is concave on `[0, ∞)`
- `sum_sub_div_add_le`: for positive numbers `f i ≥ g i`,
  `∑ (f i - g i) / (f i + g i) ≤ n tanh (∑ log (f i / g i) / 2n)`
-/

@[expose] public section

open Finset Real

namespace PhysicsMath.Mathematics

theorem concaveOn_tanh : ConcaveOn ℝ (Set.Ici 0) Real.tanh := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) continuous_tanh.continuousOn
    (fun x _ => (hasDerivAt_tanh x).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Ici]
  intro x hx y _ hxy
  rw [(hasDerivAt_tanh x).deriv, (hasDerivAt_tanh y).deriv]
  exact one_div_le_one_div_of_le (pow_pos (cosh_pos x) 2) (pow_le_pow_left₀ (cosh_pos x).le
    (cosh_le_cosh.2 (by rwa [abs_of_pos hx, abs_of_pos (lt_of_lt_of_le hx hxy)])) 2)

/-- `(f - g) / (f + g) = tanh (log (f / g) / 2)`. -/
theorem sub_div_add_eq_tanh {f g : ℝ} (hf : 0 < f) (hg : 0 < g) :
    (f - g) / (f + g) = tanh (log (f / g) / 2) := by
  have h1 : exp (log (f / g) / 2) ^ 2 = f / g := by
    rw [← exp_natCast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, exp_log (div_pos hf hg)]
  have h2 := exp_pos (log (f / g) / 2)
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg]
  generalize exp (log (f / g) / 2) = y at *
  rw [show f = g * y ^ 2 by rw [h1]; field_simp]
  field_simp

/-- **Jensen's inequality for `tanh`**: for positive numbers `f i ≥ g i`,
`∑ (f i - g i) / (f i + g i) ≤ n tanh (∑ log (f i / g i) / 2n)`. -/
theorem sum_sub_div_add_le {ι : Type*} [Fintype ι] [Nonempty ι] {f g : ι → ℝ}
    (hg : ∀ i, 0 < g i) (h : ∀ i, g i ≤ f i) :
    ∑ i, (f i - g i) / (f i + g i)
      ≤ Fintype.card ι * tanh ((∑ i, log (f i / g i)) / (2 * Fintype.card ι)) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have h1 := concaveOn_tanh.le_map_sum (t := univ) (w := fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
    (p := fun i => log (f i / g i) / 2) (fun _ _ => by positivity)
    (by rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn.ne'])
    fun i _ => div_nonneg (log_nonneg ((one_le_div (hg i)).2 (h i))) two_pos.le
  simp only [smul_eq_mul, ← mul_sum, ← sum_div] at h1
  rw [inv_mul_le_iff₀ hn] at h1
  rw [sum_congr rfl fun i _ => sub_div_add_eq_tanh ((hg i).trans_le (h i)) (hg i)]
  refine h1.trans_eq ?_
  congr 2
  field_simp

end PhysicsMath.Mathematics
