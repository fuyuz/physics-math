module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Comparison of two functions from their limits at zero

If `|f'| ≤ g'` on `(0, ∞)` and `f → a`, `g → b` at `0+`, then `|f t - a| ≤ g t - b`. Pure
analysis; no physical assumption is used.

## Main results
- `abs_sub_le_of_abs_deriv_le`
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- A function on `(0, ∞)` with a derivative `≥ 0` is at least its limit at `0+`. -/
theorem le_of_tendsto_zero_of_deriv_nonneg {f f' : ℝ → ℝ} {a t : ℝ}
    (hf : ∀ s, 0 < s → HasDerivAt f (f' s) s) (h : ∀ s, 0 < s → 0 ≤ f' s)
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 a)) (ht : 0 < t) : a ≤ f t := by
  have hm : MonotoneOn f (Ioi 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
      (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hf s (by rwa [interior_Ioi] at hs)).hasDerivWithinAt)
      fun s hs => h s (by rwa [interior_Ioi] at hs)
  refine le_of_tendsto h0 ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with s hs
  exact hm hs.1 ht hs.2.le

/-- If `|f'| ≤ g'` on `(0, ∞)`, then `f` moves away from its limit at `0+` at most as far as `g`
does. -/
theorem abs_sub_le_of_abs_deriv_le {f f' g g' : ℝ → ℝ} {a b t : ℝ}
    (hf : ∀ s, 0 < s → HasDerivAt f (f' s) s) (hg : ∀ s, 0 < s → HasDerivAt g (g' s) s)
    (h : ∀ s, 0 < s → |f' s| ≤ g' s) (ha : Tendsto f (𝓝[>] 0) (𝓝 a))
    (hb : Tendsto g (𝓝[>] 0) (𝓝 b)) (ht : 0 < t) : |f t - a| ≤ g t - b := by
  have h1 := le_of_tendsto_zero_of_deriv_nonneg (f := fun s => g s - f s)
    (fun s hs => (hg s hs).sub (hf s hs))
    (fun s hs => sub_nonneg.2 ((le_abs_self _).trans (h s hs))) (hb.sub ha) ht
  have h2 := le_of_tendsto_zero_of_deriv_nonneg (f := fun s => g s + f s)
    (fun s hs => (hg s hs).add (hf s hs))
    (fun s hs => by linarith [(neg_le_abs (f' s)).trans (h s hs)]) (hb.add ha) ht
  rw [abs_le]
  constructor <;> linarith

end PhysicsMath.Mathematics
