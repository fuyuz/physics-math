module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import PhysicsMath.Mathematics.CyclicSums
public import PhysicsMath.Mathematics.IsotropicShadow

/-!
# The shortest closed curve with an isotropic distribution of mass

A distribution of mass with the total mass `1` is isotropic if its centre is the origin and its
variance is `1/2` in every direction of the plane. If it lies on the corners of a closed polygon,
the length of the polygon is at least

  **`3√3`**,

the perimeter of the equilateral triangle in the unit circle, which with equal masses in its corners
is an example of equality. The order in which the polygon visits its corners and the number of its
turns do not matter. For an arbitrary distribution with the covariance matrix `C` the length `L`
satisfies `L⁴ ≥ 729 · 4 det C`.

The length of a curve is a quarter of the integral of the lengths of its projections over all
directions, and on a line a closed tour is at least twice as long as the distance of any two points
that it visits. So the theorem follows from the one on the mean width (`IsotropicShadow.lean`). For
smooth curves see `IsotropicCurve.lean`. The statement was not found in the literature in a search
in January 2027. Pure mathematics; no physical assumption is used.

## Main results
- `integral_abs_component`: `∫₀^{2π} |x · e^{iθ}| dθ = 4 |x|`
- `three_sqrt_three_mul_le_of_shadow`: the bound in terms of the projections
- `two_mul_sub_le_sum_abs`: a closed tour on a line
- `covarianceDet_le_length`: **`729 · 4 det C ≤ L⁴`**
- `IsIsotropicWeight.three_sqrt_three_le_length`: **the length is at least `3√3`**
- `isIsotropicWeight_triangle`, `length_triangle`: **equality for the equilateral triangle**
-/

@[expose] public section

open Complex Finset

namespace PhysicsMath.Mathematics

/-- **The mean length of the projections of a vector**: `∫₀^{2π} |x · e^{iθ}| dθ = 4 |x|`. -/
theorem integral_abs_component (x : ℂ) :
    ∫ θ in 0..2 * Real.pi, |x.re * Real.cos θ + x.im * Real.sin θ| = 4 * ‖x‖ := by
  have hπ := Real.pi_pos
  have h1 : ∀ θ, |x.re * Real.cos θ + x.im * Real.sin θ| = ‖x‖ * |Real.cos (θ - arg x)| :=
    fun θ => by
      have h2 := norm_mul_cos_arg x
      have h3 := norm_mul_sin_arg x
      have h4 : x.re * Real.cos θ + x.im * Real.sin θ = ‖x‖ * Real.cos (θ - arg x) := by
        rw [Real.cos_sub]
        linear_combination (-Real.cos θ) * h2 - Real.sin θ * h3
      rw [h4, abs_mul, abs_norm]
  have hi : ∀ u w, IntervalIntegrable (fun θ => |Real.cos θ|) MeasureTheory.volume u w :=
    fun u w => (Real.continuous_cos.abs).intervalIntegrable u w
  have hper : Function.Periodic (fun θ => |Real.cos θ|) Real.pi := fun θ => by
    simp only [Real.cos_add_pi, abs_neg]
  have h2 : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), |Real.cos θ| = 2 := by
    rw [intervalIntegral.integral_congr (g := Real.cos) fun θ hθ => ?_, integral_cos,
      Real.sin_neg, Real.sin_pi_div_two]
    · norm_num
    · rw [Set.uIcc_of_le (by linarith)] at hθ
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hθ)
  have h3 : ∀ t, ∫ θ in t..(t + Real.pi), |Real.cos θ| = 2 := fun t => by
    have h4 := hper.intervalIntegral_add_eq t (-(Real.pi / 2))
    rw [show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring] at h4
    exact h4.trans h2
  simp only [h1]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun θ => |Real.cos θ|) (arg x),
    ← intervalIntegral.integral_add_adjacent_intervals (hi _ (0 - arg x + Real.pi)) (hi _ _), h3,
    show 2 * Real.pi - arg x = 0 - arg x + Real.pi + Real.pi by ring, h3]
  ring

section shadow

variable {ι : Type*} [Fintype ι] {v : ι → ℂ} {μ : ι → ℝ}

/-- **The bound in terms of the projections.** If `W(θ)` is at least twice the distance of any two
points in the projection to the direction `e^{iθ}`, then `∫₀^{2π} W ≥ 12√3 (4 det C)^{1/4}`. -/
theorem three_sqrt_three_mul_le_of_shadow (h0 : ∀ k, 0 ≤ μ k) (h1 : ∑ k, μ k = 1)
    (hD : 0 < covarianceDet v μ) {W : ℝ → ℝ}
    (hW : IntervalIntegrable W MeasureTheory.volume 0 (2 * Real.pi))
    (hle : ∀ i j θ, 2 * ((v i - v j).re * Real.cos θ + (v i - v j).im * Real.sin θ) ≤ W θ) :
    4 * (3 * √3 * √√(covarianceDet v μ)) ≤ ∫ θ in 0..2 * Real.pi, W θ := by
  have hne : (univ : Finset ι).Nonempty := by
    by_contra h2
    rw [not_nonempty_iff_eq_empty] at h2
    simp [h2] at h1
  -- the support function
  set H : ℝ → ℝ := fun θ => univ.sup' hne fun k => (v k).re * Real.cos θ + (v k).im * Real.sin θ
    with hH
  have hHc : Continuous H := Continuous.finset_sup'_apply hne fun k _ => by fun_prop
  have hHper : Function.Periodic H (2 * Real.pi) := fun θ => by
    simp only [hH, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have h2 := three_sqrt_three_mul_sqrt_covarianceDet_le h0 h1 hD hHc hHper fun k θ =>
    le_sup' (fun k => (v k).re * Real.cos θ + (v k).im * Real.sin θ) (mem_univ k)
  have hπ : ∫ θ in 0..2 * Real.pi, H (θ + Real.pi) = ∫ θ in 0..2 * Real.pi, H θ := by
    have h3 := hHper.intervalIntegral_add_eq Real.pi 0
    rw [zero_add] at h3
    rw [intervalIntegral.integral_comp_add_right H, ← h3]
    congr 1 <;> ring
  have h3 : ∫ θ in 0..2 * Real.pi, 2 * (H θ + H (θ + Real.pi)) ≤ ∫ θ in 0..2 * Real.pi, W θ := by
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (Continuous.intervalIntegrable (by fun_prop) _ _) hW fun θ _ => ?_
    obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' hne
      fun k => (v k).re * Real.cos θ + (v k).im * Real.sin θ
    obtain ⟨j, -, hj⟩ := exists_mem_eq_sup' hne
      fun k => (v k).re * Real.cos (θ + Real.pi) + (v k).im * Real.sin (θ + Real.pi)
    have h4 := hle i j θ
    simp only [hH]
    rw [hi, hj, Real.cos_add_pi, Real.sin_add_pi]
    rw [sub_re, sub_im] at h4
    linarith
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (hHc.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), hπ] at h3
  linarith

/-- The bound in terms of the projections without roots: if `W` has the integral `4L`, then
`729 · 4 det C ≤ L⁴`. -/
theorem covarianceDet_le_of_shadow (h0 : ∀ k, 0 ≤ μ k) (h1 : ∑ k, μ k = 1) {L : ℝ} {W : ℝ → ℝ}
    (hW : IntervalIntegrable W MeasureTheory.volume 0 (2 * Real.pi))
    (hWL : ∫ θ in 0..2 * Real.pi, W θ = 4 * L)
    (hle : ∀ i j θ, 2 * ((v i - v j).re * Real.cos θ + (v i - v j).im * Real.sin θ) ≤ W θ) :
    729 * covarianceDet v μ ≤ L ^ 4 := by
  rcases le_or_gt (covarianceDet v μ) 0 with hD | hD
  · exact (by linarith : _ ≤ (0 : ℝ)).trans (by positivity)
  have h2 := three_sqrt_three_mul_le_of_shadow h0 h1 hD hW hle
  rw [hWL] at h2
  refine le_of_eq_of_le ?_ (pow_le_pow_left₀ (by positivity) (le_of_mul_le_mul_left h2 four_pos) 4)
  have e1 : √3 ^ 4 = 9 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  have e2 : √√(covarianceDet v μ) ^ 4 = covarianceDet v μ := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hD.le]
  rw [mul_pow, mul_pow, e1, e2]
  norm_num

end shadow

section polygon

variable {N : ℕ} [NeZero N]

/-- **A closed tour on a line** is at least twice as long as the distance of any two points that it
visits. -/
theorem two_mul_sub_le_sum_abs (x : ZMod N → ℝ) (i j : ZMod N) :
    2 * (x i - x j) ≤ ∑ k, |x (k + 1) - x k| := by
  have h1 : ∀ k, 0 ≤ (|x (k + 1) - x k| - (x (k + 1) - x k)) / 2 := fun k =>
    div_nonneg (sub_nonneg.2 (le_abs_self _)) two_pos.le
  have h2 := cyclic_sub_le (x := x) h1 (fun k => by
    have := neg_abs_le (x (k + 1) - x k)
    linarith) (i - 1) j
  have h3 := h1 (i - 1)
  rw [sub_add_cancel, ← sum_div, sum_sub_distrib, sum_sub_distrib, sum_cyclic_succ x, sub_self,
    sub_zero] at h2
  rw [sub_add_cancel] at h3
  linarith

/-- **The length of a closed polygon and the covariance of a distribution on its corners**: with the
weights `μ` and their covariance matrix `C`, `729 · 4 det C ≤ L⁴`. -/
theorem covarianceDet_le_length {v : ZMod N → ℂ} {μ : ZMod N → ℝ} (h0 : ∀ k, 0 ≤ μ k)
    (h1 : ∑ k, μ k = 1) : 729 * covarianceDet v μ ≤ (∑ k, ‖v (k + 1) - v k‖) ^ 4 := by
  refine covarianceDet_le_of_shadow h0 h1
    (W := fun θ => ∑ k, |(v (k + 1) - v k).re * Real.cos θ + (v (k + 1) - v k).im * Real.sin θ|)
    (Continuous.intervalIntegrable (by fun_prop) _ _) ?_ fun i j θ => ?_
  · rw [intervalIntegral.integral_finsetSum fun k _ =>
      Continuous.intervalIntegrable (by fun_prop) _ _]
    simp only [integral_abs_component, ← mul_sum]
  · have h3 := two_mul_sub_le_sum_abs
      (fun k => (v k).re * Real.cos θ + (v k).im * Real.sin θ) i j
    refine le_of_eq_of_le ?_ (h3.trans_eq (sum_congr rfl fun k _ => congrArg _ ?_)) <;>
    · rw [sub_re, sub_im]
      ring

/-- The bound without powers, if the determinant is one. -/
theorem three_sqrt_three_le_of_pow {L : ℝ} (hL : 0 ≤ L) (h : 729 ≤ L ^ 4) : 3 * √3 ≤ L := by
  refine le_of_pow_le_pow_left₀ four_ne_zero hL (le_of_eq_of_le ?_ h)
  rw [mul_pow, show 4 = 2 * 2 from rfl, pow_mul, pow_mul, Real.sq_sqrt (by norm_num)]
  norm_num

/-- **The shortest closed polygon with an isotropic distribution of mass**: if isotropic weights lie
on the corners of a closed polygon, its length is at least `3√3`. -/
theorem IsIsotropicWeight.three_sqrt_three_le_length {v : ZMod N → ℂ} {μ : ZMod N → ℝ}
    (h : IsIsotropicWeight v μ) : 3 * √3 ≤ ∑ k, ‖v (k + 1) - v k‖ := by
  have h1 := covarianceDet_le_length (v := v) h.nonneg h.sum_eq_one
  rw [h.covarianceDet_eq, mul_one] at h1
  exact three_sqrt_three_le_of_pow (sum_nonneg fun _ _ => norm_nonneg _) h1

/-- The corners of an equilateral triangle in the unit circle. -/
noncomputable def equilateralTriangle : ZMod 3 → ℂ := ![1, ⟨-1 / 2, √3 / 2⟩, ⟨-1 / 2, -(√3 / 2)⟩]

private theorem triangle_values : equilateralTriangle 0 = 1
    ∧ equilateralTriangle 1 = ⟨-1 / 2, √3 / 2⟩ ∧ equilateralTriangle 2 = ⟨-1 / 2, -(√3 / 2)⟩ :=
  ⟨rfl, rfl, rfl⟩

private theorem sum_three {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 := Fin.sum_univ_three f

/-- Equal masses in the corners of the equilateral triangle are isotropic. -/
theorem isIsotropicWeight_triangle : IsIsotropicWeight equilateralTriangle fun _ => 1 / 3 := by
  obtain ⟨h0, h1, h2⟩ := triangle_values
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine isIsotropicWeight_iff.2 ⟨fun _ => by norm_num, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    rw [sum_three]
  · norm_num
  all_goals simp only [h0, h1, h2, one_re, one_im]
  · norm_num
  · ring
  · norm_num
  · linear_combination h3 / 6
  · ring

/-- **Equality for the equilateral triangle**: its perimeter is `3√3`. -/
theorem length_triangle :
    ∑ k, ‖equilateralTriangle (k + 1) - equilateralTriangle k‖ = 3 * √3 := by
  obtain ⟨h0, h1, h2⟩ := triangle_values
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have key : ∀ x : ℂ, normSq x = 3 → ‖x‖ = √3 := fun x hx => by
    rw [← hx, normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg x)]
  rw [sum_three, show (0 : ZMod 3) + 1 = 1 by decide, show (1 : ZMod 3) + 1 = 2 by decide,
    show (2 : ZMod 3) + 1 = 0 by decide, h0, h1, h2, key _ ?_, key _ ?_, key _ ?_]
  · ring
  all_goals
    simp only [normSq_apply, sub_re, sub_im, one_re, one_im]
    linarith

end polygon

end PhysicsMath.Mathematics
