module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Products of Schwartz functions in separate variables

For Schwartz functions `f`, `g` on the line, `(x, y) ↦ f(x) g(y)` is a Schwartz function on the
plane. Pure analysis; no physical assumption is used.

## Main definitions
- `schwartzTensor f g`
-/

@[expose] public section

open SchwartzMap Finset
open scoped ContDiff SchwartzMap

namespace PhysicsMath.Mathematics

private theorem norm_iteratedFDeriv_comp_le_of_norm_le_one (f : 𝓢(ℝ, ℂ))
    (L : ℝ × ℝ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (i : ℕ) (r : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ i (⇑f ∘ ⇑L) r‖ ≤ ‖iteratedFDeriv ℝ i f (L r)‖ := by
  rw [L.iteratedFDeriv_comp_right (f.smooth ⊤) r (mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hL

/-- The decay of `f(x) g(y)` and of its derivatives. -/
theorem exists_norm_pow_mul_tensor_le (f g : 𝓢(ℝ, ℂ)) (k n : ℕ) :
    ∃ C : ℝ, ∀ r : ℝ × ℝ,
      ‖r‖ ^ k * ‖iteratedFDeriv ℝ n (fun r : ℝ × ℝ => f r.1 * g r.2) r‖ ≤ C := by
  refine ⟨∑ i ∈ range (n + 1), (n.choose i : ℝ)
    * (SchwartzMap.seminorm ℝ k i f * SchwartzMap.seminorm ℝ 0 (n - i) g
      + SchwartzMap.seminorm ℝ 0 i f * SchwartzMap.seminorm ℝ k (n - i) g), fun r => ?_⟩
  have h := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ∞)
    ((f.smooth ⊤).comp (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff)
    ((g.smooth ⊤).comp (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff) r (n := n) (mod_cast le_top)
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h1 := norm_iteratedFDeriv_comp_le_of_norm_le_one f _
    (ContinuousLinearMap.norm_fst_le ..) i r
  have h2 := norm_iteratedFDeriv_comp_le_of_norm_le_one g _
    (ContinuousLinearMap.norm_snd_le ..) (n - i) r
  have hk : ‖r‖ ^ k ≤ ‖r.1‖ ^ k + ‖r.2‖ ^ k := by
    rw [Prod.norm_def]
    rcases le_total ‖r.1‖ ‖r.2‖ with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
  calc ‖r‖ ^ k * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑f ∘ Prod.fst) r‖
          * ‖iteratedFDeriv ℝ (n - i) (⇑g ∘ Prod.snd) r‖)
      ≤ (‖r.1‖ ^ k + ‖r.2‖ ^ k) * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f r.1‖
          * ‖iteratedFDeriv ℝ (n - i) g r.2‖) := by
        gcongr
        · exact h1
        · exact h2
    _ = (n.choose i : ℝ) * ((‖r.1‖ ^ k * ‖iteratedFDeriv ℝ i f r.1‖)
          * (‖r.2‖ ^ 0 * ‖iteratedFDeriv ℝ (n - i) g r.2‖)
        + (‖r.1‖ ^ 0 * ‖iteratedFDeriv ℝ i f r.1‖)
          * (‖r.2‖ ^ k * ‖iteratedFDeriv ℝ (n - i) g r.2‖)) := by ring
    _ ≤ _ := by
        gcongr <;> exact le_seminorm ℝ _ _ _ _

/-- **The product `f(x) g(y)`** of two Schwartz functions, a Schwartz function on the plane. -/
noncomputable def schwartzTensor (f g : 𝓢(ℝ, ℂ)) : 𝓢(ℝ × ℝ, ℂ) where
  toFun r := f r.1 * g r.2
  smooth' := ((f.smooth ⊤).comp contDiff_fst).mul ((g.smooth ⊤).comp contDiff_snd)
  decay' := exists_norm_pow_mul_tensor_le f g

@[simp]
theorem schwartzTensor_apply (f g : 𝓢(ℝ, ℂ)) (r : ℝ × ℝ) :
    schwartzTensor f g r = f r.1 * g r.2 := rfl

end PhysicsMath.Mathematics
