module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.Deriv

/-!
# Uniqueness for `u'' = f` with `u u'' ≥ 0` from the convexity of the square

If `w w'' ≥ 0`, then `w²` is convex. A convex function that is bounded above cannot increase along
a ray, and a convex function that vanishes at both ends of an interval is not positive. This gives
the uniqueness of bounded solutions of equations such as `u'' = u/L²`. Pure analysis; no physical
assumption is used.
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Set Filter
open scoped Topology

variable {s : Set ℝ} {w w' g : ℝ → ℝ}

/-- If `w w'' ≥ 0` on a convex set, then `w²` is convex there. -/
theorem convexOn_sq_of_mul_deriv2_nonneg (hs : Convex ℝ s)
    (hw : ∀ x ∈ s, HasDerivWithinAt w (w' x) s x)
    (hw' : ∀ x ∈ s, HasDerivWithinAt w' (g x) s x) (h : ∀ x ∈ s, 0 ≤ w x * g x) :
    ConvexOn ℝ s fun x => w x ^ 2 := by
  refine convexOn_of_hasDerivWithinAt2_nonneg hs
    (f' := fun x => 2 * (w x * w' x)) (f'' := fun x => 2 * (w' x ^ 2 + w x * g x))
    (fun x hx => ((hw x hx).continuousWithinAt).pow 2) (fun x hx => ?_) (fun x hx => ?_)
    (fun x hx => ?_)
  · exact (((hw x (interior_subset hx)).mono interior_subset).pow 2).congr_deriv (by
      push_cast; ring)
  · exact ((((hw x (interior_subset hx)).mono interior_subset).mul
      ((hw' x (interior_subset hx)).mono interior_subset)).const_mul 2).congr_deriv (by ring)
  · exact mul_nonneg zero_le_two (add_nonneg (sq_nonneg _) (h x (interior_subset hx)))

/-- A convex function that is bounded above does not increase along a ray. -/
theorem ConvexOn.le_of_bounded_of_ray {f : ℝ → ℝ} (hf : ConvexOn ℝ s f) {M : ℝ}
    (hM : ∀ x ∈ s, f x ≤ M) {x z : ℝ} (hx : x ∈ s) (ray : ∀ t : ℝ, 1 ≤ t → x + t * (z - x) ∈ s) :
    f z ≤ f x := by
  have lim : Tendsto (fun t : ℝ => f x + (M - f x) * t⁻¹) atTop (𝓝 (f x + (M - f x) * 0)) :=
    (tendsto_inv_atTop_zero.const_mul _).const_add _
  rw [mul_zero, add_zero] at lim
  refine ge_of_tendsto lim ((eventually_ge_atTop 1).mono fun t ht => ?_)
  have t0 : 0 < t := one_pos.trans_le ht
  have h := hf.2 hx (ray t ht) (sub_nonneg.2 (inv_le_one_of_one_le₀ ht)) (inv_nonneg.2 t0.le)
    (sub_add_cancel 1 t⁻¹)
  have e : (1 - t⁻¹) • x + t⁻¹ • (x + t * (z - x)) = z := by
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [e] at h
  have := mul_le_mul_of_nonneg_left (hM _ (ray t ht)) (inv_nonneg.2 t0.le)
  simp only [smul_eq_mul] at h
  linarith

/-- **A bounded solution of `w w'' ≥ a w²` on the line vanishes**, `a > 0`. -/
theorem eq_zero_of_bounded_of_mul_sq_le {a M : ℝ} (ha : 0 < a) (hw : ∀ x, HasDerivAt w (w' x) x)
    (hw' : ∀ x, HasDerivAt w' (g x) x) (h : ∀ x, a * w x ^ 2 ≤ w x * g x)
    (hM : ∀ x, |w x| ≤ M) (x : ℝ) : w x = 0 := by
  have nonneg : ∀ y, 0 ≤ w y * g y := fun y => (mul_nonneg ha.le (sq_nonneg _)).trans (h y)
  have conv := convexOn_sq_of_mul_deriv2_nonneg (w := w) (w' := w') (g := g) convex_univ
    (fun y _ => (hw y).hasDerivWithinAt) (fun y _ => (hw' y).hasDerivWithinAt)
    fun y _ => nonneg y
  have const : ∀ y z, w z ^ 2 ≤ w y ^ 2 := fun y z =>
    ConvexOn.le_of_bounded_of_ray conv (M := M ^ 2)
      (fun t _ => sq_le_sq' (abs_le.1 (hM t)).1 (abs_le.1 (hM t)).2) (mem_univ y)
      fun _ _ => mem_univ _
  have d1 : ∀ y, w y * w' y = 0 := fun y => by
    have h1 : HasDerivAt (fun t => w t ^ 2) (2 * (w y * w' y)) y :=
      ((hw y).pow 2).congr_deriv (by push_cast; ring)
    have h2 : HasDerivAt (fun t => w t ^ 2) 0 y := by
      have e : (fun t => w t ^ 2) = fun _ => w 0 ^ 2 :=
        funext fun t => le_antisymm (const 0 t) (const t 0)
      rw [e]
      exact hasDerivAt_const _ _
    linarith [h1.unique h2]
  have d2 : w' x ^ 2 + w x * g x = 0 := by
    have h1 : HasDerivAt (fun t => w t * w' t) (w' x * w' x + w x * g x) x := (hw x).mul (hw' x)
    have h2 : HasDerivAt (fun t => w t * w' t) 0 x := by
      rw [show (fun t => w t * w' t) = fun _ => 0 from funext d1]
      exact hasDerivAt_const _ _
    rw [sq]
    exact h1.unique h2
  have : a * w x ^ 2 ≤ 0 := by linarith [h x, sq_nonneg (w' x)]
  have : w x ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right this ha) (sq_nonneg _)
  exact pow_eq_zero_iff two_ne_zero |>.1 this

/-- A bounded solution on the half line `x ≥ 0` with `w w'' ≥ 0` and `w 0 = 0` vanishes. -/
theorem eq_zero_of_bounded_of_mul_nonneg_Ici {M : ℝ}
    (hw : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt w (w' x) (Ici 0) x)
    (hw' : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt w' (g x) (Ici 0) x)
    (h : ∀ x ∈ Ici (0 : ℝ), 0 ≤ w x * g x) (hM : ∀ x ∈ Ici (0 : ℝ), |w x| ≤ M) (h0 : w 0 = 0)
    {x : ℝ} (hx : 0 ≤ x) : w x = 0 := by
  have conv := convexOn_sq_of_mul_deriv2_nonneg (convex_Ici _) hw hw' h
  have := ConvexOn.le_of_bounded_of_ray conv (M := M ^ 2)
    (fun t ht => sq_le_sq' (abs_le.1 (hM t ht)).1 (abs_le.1 (hM t ht)).2)
    (self_mem_Ici : (0 : ℝ) ∈ Ici 0) (z := x) fun t ht => by
    rw [mem_Ici, zero_add, sub_zero]
    exact mul_nonneg (zero_le_one.trans ht) hx
  rw [h0, zero_pow two_ne_zero] at this
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))

/-- A solution on `[0, d]` with `w w'' ≥ 0` that vanishes at both ends vanishes. -/
theorem eq_zero_of_mul_nonneg_Icc {d : ℝ}
    (hw : ∀ x ∈ Icc 0 d, HasDerivWithinAt w (w' x) (Icc 0 d) x)
    (hw' : ∀ x ∈ Icc 0 d, HasDerivWithinAt w' (g x) (Icc 0 d) x)
    (h : ∀ x ∈ Icc 0 d, 0 ≤ w x * g x) (h0 : w 0 = 0) (hd : w d = 0) {x : ℝ} (hx : x ∈ Icc 0 d) :
    w x = 0 := by
  have conv := convexOn_sq_of_mul_deriv2_nonneg (convex_Icc _ _) hw hw' h
  have d0 : 0 ≤ d := hx.1.trans hx.2
  have := conv.le_on_segment (left_mem_Icc.2 d0) (right_mem_Icc.2 d0)
    (show x ∈ segment ℝ 0 d by rwa [segment_eq_Icc d0])
  rw [h0, hd, zero_pow two_ne_zero, max_self] at this
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))

end PhysicsMath.Mathematics
