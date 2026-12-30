module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# The second order remainder of Lagrange

`f c - f a - f' a (c - a) = f'' ξ (c - a)² / 2` for a point `ξ` between `a` and `c`, in either
order and also for `a = c`. Pure analysis; no physical assumption is used.

## Main results
- `exists_lagrange_remainder_two`
-/

@[expose] public section

open Set

namespace PhysicsMath.Mathematics

/-- **The second order remainder of Lagrange**, for `a` and `c` in either order. -/
theorem exists_lagrange_remainder_two {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (a c : ℝ) :
    ∃ ξ ∈ uIcc a c, f c - f a - f' a * (c - a) = f'' ξ * (c - a) ^ 2 / 2 := by
  rcases eq_or_ne a c with rfl | hac
  · exact ⟨a, left_mem_uIcc, by ring⟩
  set K := (f c - f a - f' a * (c - a)) / (c - a) ^ 2 with hK
  set h : ℝ → ℝ := fun t => f c - f t - f' t * (c - t) - K * (c - t) ^ 2 with hh
  have hd : ∀ t, HasDerivAt h ((2 * K - f'' t) * (c - t)) t := by
    intro t
    have h1 : HasDerivAt (fun u => c - u) (-1) t := (hasDerivAt_id t).const_sub c
    refine ((((hasDerivAt_const t (f c)).sub (hf t)).sub ((hf' t).mul h1)).sub
      ((h1.pow 2).const_mul K)).congr_deriv ?_
    push_cast
    ring
  have hca : (c - a) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hac.symm)
  have ha : h a = 0 := by
    simp only [hh, hK, div_mul_cancel₀ _ hca, sub_self]
  have hc : h c = 0 := by simp [hh]
  have hend : h (min a c) = h (max a c) := by
    rcases le_total a c with hle | hle
    · rw [min_eq_left hle, max_eq_right hle, ha, hc]
    · rw [min_eq_right hle, max_eq_left hle, ha, hc]
  obtain ⟨ξ, hξ, h0⟩ := exists_hasDerivAt_eq_zero (min_lt_max.mpr hac)
    (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn hend
    fun t _ => hd t
  refine ⟨ξ, Ioo_subset_Icc_self hξ, ?_⟩
  have hξc : c - ξ ≠ 0 := by
    refine sub_ne_zero.mpr fun h1 => ?_
    rcases le_total a c with hle | hle
    · rw [max_eq_right hle] at hξ
      exact hξ.2.ne h1.symm
    · rw [min_eq_right hle] at hξ
      exact hξ.1.ne h1
  have h2 : f'' ξ = 2 * K := by
    linarith [(mul_eq_zero.mp h0).resolve_right hξc]
  rw [h2, hK, mul_assoc, div_mul_cancel₀ _ hca]
  ring

end PhysicsMath.Mathematics
