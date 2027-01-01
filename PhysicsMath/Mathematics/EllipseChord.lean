module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.Linarith

/-!
# Chords of an ellipse and arcs of a circle

Let `a cos φ + i b sin φ` be the points of an ellipse with the semi-axes `a ≥ b > 0`, and let `H(θ)`
be at least the scalar product of two of these points, `φ = x` and `φ = y`, with the direction
`e^{iθ}`. If `0 ≤ y - x ≤ 2π/3`, then

  `∫_x^y H ≥ k √(ab) (y - x) + c (sin 2y - sin 2x)`,

where `k = 3√3/(2π)` is the ratio of the perimeters of an equilateral triangle and its circumscribed
circle, and `c` depends only on `a` and `b`. In the sum over the gaps between points that go once
around the ellipse the last term cancels, so the integral of `H` over all directions is at least
`3√3 √(ab)`, the value for a circle of the same area and an equilateral triangle. This is used in
`IsotropicShadow.lean`. Pure mathematics; no physical assumption is used.

The inequality is bilinear in `cos (x + y)` and `cos ((y - x)/2)`. At one of its four corners it is
`a + 2b ≥ (2 + k) √(ab)`, which is true because `2 + k < 2√2`; the numbers are `2.827` and `2.828`.

## Main definitions
- `trianglePerimeterRatio`: the number `3√3/(2π)`

## Main results
- `trianglePerimeterRatio_mul_le`: a lower bound for the sine on `[0, π/3]`
- `ellipse_chord_le`: the inequality for the chord
- `ellipse_gap_le`: **the inequality for the integral over a gap**
-/

@[expose] public section

open Real Set

namespace PhysicsMath.Mathematics

/-- The ratio `3√3/(2π)` of the perimeters of an equilateral triangle and its circumscribed
circle. -/
noncomputable def trianglePerimeterRatio : ℝ := 3 * √3 / (2 * π)

theorem trianglePerimeterRatio_mul_two_pi : trianglePerimeterRatio * (2 * π) = 3 * √3 :=
  div_mul_cancel₀ _ two_pi_pos.ne'

theorem trianglePerimeterRatio_pos : 0 < trianglePerimeterRatio := by
  unfold trianglePerimeterRatio
  positivity

/-- `2 + 3√3/(2π) < 2√2`; the difference is about `0.0014`. -/
theorem two_add_trianglePerimeterRatio_lt : 2 + trianglePerimeterRatio < 2 * √2 := by
  have h1 : √3 < 1.73206 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have h2 : 1.41421 < √2 := (lt_sqrt (by norm_num)).2 (by norm_num)
  have h3 := pi_gt_d6
  have h4 : trianglePerimeterRatio < 0.8284 := by
    rw [trianglePerimeterRatio, div_lt_iff₀ two_pi_pos]
    linarith
  linarith

theorem trianglePerimeterRatio_lt_one : trianglePerimeterRatio < 1 := by
  have h1 := two_add_trianglePerimeterRatio_lt
  have h2 : √2 < 1.5 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  linarith

/-- **A lower bound for the sine**: `k x ≤ sin x (1 - (1 - k) (2 cos x - 1))` on `[0, π/3]` with
`k = 3√3/(2π)`. There is equality at both ends. -/
theorem trianglePerimeterRatio_mul_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 3) :
    trianglePerimeterRatio * x
      ≤ sin x * (1 - (1 - trianglePerimeterRatio) * (2 * cos x - 1)) := by
  set k := trianglePerimeterRatio with hk
  have hk1 : 0 < 1 - k := sub_pos.2 trianglePerimeterRatio_lt_one
  have hπ := pi_pos
  set f : ℝ → ℝ := fun x => sin x * (1 - (1 - k) * (2 * cos x - 1)) - k * x with hf
  have hd : ∀ x, HasDerivAt f ((1 - cos x) * (4 * (1 - k) * cos x - (3 * k - 2))) x := fun x => by
    refine (((hasDerivAt_sin x).mul ((((hasDerivAt_cos x).const_mul 2).sub_const 1).const_mul
      (1 - k) |>.const_sub 1)).sub ((hasDerivAt_id x).const_mul k)).congr_deriv ?_
    linear_combination (2 * (1 - k)) * sin_sq_add_cos_sq x
  have hc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have f0 : f 0 = 0 := by simp [hf]
  have f1 : f (π / 3) = 0 := by
    have : k * (π / 3) = √3 / 2 := by
      rw [hk, trianglePerimeterRatio]
      field_simp
    simp only [hf, this, sin_pi_div_three, cos_pi_div_three]
    ring
  refine sub_nonneg.1 (show 0 ≤ f x from ?_)
  rcases le_total (3 * k - 2) (4 * (1 - k) * cos x) with h2 | h2
  · rw [← f0]
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hc.continuousOn
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) (fun y hy => ?_)
      (left_mem_Icc.2 h0) (right_mem_Icc.2 h0) h0
    rw [interior_Icc] at hy
    rw [(hd y).deriv]
    have h3 : cos x ≤ cos y := cos_le_cos_of_nonneg_of_le_pi hy.1.le (by linarith) hy.2.le
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 4 * (1 - k))
    exact mul_nonneg (sub_nonneg.2 (cos_le_one y)) (by linarith)
  · rw [← f1]
    refine antitoneOn_of_deriv_nonpos (convex_Icc x (π / 3)) hc.continuousOn
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) (fun y hy => ?_)
      (left_mem_Icc.2 h1) (right_mem_Icc.2 h1) h1
    rw [interior_Icc] at hy
    rw [(hd y).deriv]
    have h3 : cos y ≤ cos x := cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [hy.2]) hy.1.le
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 4 * (1 - k))
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (cos_le_one y)) (by linarith)

variable {a b : ℝ}

/-- An affine function that is not negative at `0` and `1` is not negative between them. -/
private theorem affine_nonneg {p q t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ (1 - t) * p + t * q :=
  add_nonneg (mul_nonneg (sub_nonneg.2 h1) hp) (mul_nonneg h0 hq)

/-- **The inequality for a chord of the ellipse**, whose ends have the parameters `m - x` and
`m + x`. The number `M` stands for `sin² m`. -/
theorem ellipse_chord_le (hb : 0 < b) (hab : b ≤ a) {x M : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 3)
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1) :
    trianglePerimeterRatio * √(a * b) * x
      ≤ sin x * (a * M + b * (1 - M) + 2 * (√(a * b) - b) * (1 - 2 * M) * cos x) := by
  set k := trianglePerimeterRatio with hk
  set g := √(a * b) with hg
  have ha := hb.trans_le hab
  have hgg : g * g = a * b := mul_self_sqrt (mul_pos ha hb).le
  have hg0 : 0 ≤ g := sqrt_nonneg _
  have hgb : b ≤ g := le_sqrt_of_sq_le (by nlinarith)
  have hk1 := trianglePerimeterRatio_lt_one
  have hk2 := two_add_trianglePerimeterRatio_lt
  rw [← hk] at hk1 hk2
  have hs : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have hC0 : 0 ≤ 2 * cos x - 1 := by
    have := cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [pi_pos]) h1
    rw [cos_pi_div_three] at this
    linarith
  have hC1 : 2 * cos x - 1 ≤ 1 := by linarith [cos_le_one x]
  -- two of the corners
  have h2 : 0 ≤ a + b - 2 * g := by nlinarith [sq_nonneg (a - b), add_pos ha hb]
  have h3 : 0 ≤ a + 2 * b - (2 + k) * g := by
    have h4 : 2 * √2 * g ≤ a + 2 * b := by
      refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
      have : (2 * √2 * g) ^ 2 = 8 * (a * b) := by
        rw [mul_pow, mul_pow, sq_sqrt (by norm_num), pow_two g, hgg]
        norm_num
      rw [this]
      nlinarith [sq_nonneg (a - 2 * b)]
    nlinarith
  have h4 : 0 ≤ (2 - k) * g - b := by nlinarith
  refine (by linear_combination g * trianglePerimeterRatio_mul_le h0 h1 :
    k * g * x ≤ sin x * (g * (1 - (1 - k) * (2 * cos x - 1)))).trans
      (mul_le_mul_of_nonneg_left ?_ hs)
  have h5 := affine_nonneg hC0 hC1
    (affine_nonneg hM0 hM1 le_rfl h2) (affine_nonneg hM0 hM1 h4 h3)
  linear_combination h5

/-- **The inequality for a gap**: if `H` is at least the scalar product of the points of the ellipse
with the parameters `x` and `y` with every direction, and `0 ≤ y - x ≤ 2π/3`, then the integral of
`H` from `x` to `y` is at least `k √(ab) (y - x) + c (sin 2y - sin 2x)`. -/
theorem ellipse_gap_le (hb : 0 < b) (hab : b ≤ a) {H : ℝ → ℝ} (hH : Continuous H) {x y : ℝ}
    (hxy : x ≤ y) (hyx : y - x ≤ 2 * π / 3)
    (hx : ∀ θ, a * cos x * cos θ + b * sin x * sin θ ≤ H θ)
    (hy : ∀ θ, a * cos y * cos θ + b * sin y * sin θ ≤ H θ) :
    trianglePerimeterRatio * √(a * b) * (y - x)
      + ((a + b) / 2 - √(a * b)) * (sin (2 * y) - sin (2 * x)) ≤ ∫ θ in x..y, H θ := by
  have hint : ∀ p q u w : ℝ, ∫ θ in u..w, (p * cos θ + q * sin θ)
      = p * (sin w - sin u) + q * (cos u - cos w) := fun p q u w => by
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cos, integral_sin]
  obtain ⟨m, d, rfl, rfl⟩ : ∃ m d, x = m - d ∧ y = m + d :=
    ⟨(x + y) / 2, (y - x) / 2, by ring, by ring⟩
  have hi : ∀ u w, IntervalIntegrable H MeasureTheory.volume u w := fun u w =>
    hH.intervalIntegrable u w
  have h1 : ∫ θ in (m - d)..m, (a * cos (m - d) * cos θ + b * sin (m - d) * sin θ)
      ≤ ∫ θ in (m - d)..m, H θ := intervalIntegral.integral_mono_on (by linarith)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (hi _ _) fun θ _ => hx θ
  have h2 : ∫ θ in m..(m + d), (a * cos (m + d) * cos θ + b * sin (m + d) * sin θ)
      ≤ ∫ θ in m..(m + d), H θ := intervalIntegral.integral_mono_on (by linarith)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (hi _ _) fun θ _ => hy θ
  rw [hint] at h1 h2
  have h3 := ellipse_chord_le hb hab (x := d) (M := sin m ^ 2) (by linarith) (by linarith)
    (sq_nonneg _) (sin_sq_le_one m)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ m) (hi _ _)]
  refine le_trans ?_ (add_le_add h1 h2)
  have e1 : cos (m - d) - cos (m + d) = 2 * sin m * sin d := by
    rw [cos_add, cos_sub]
    ring
  have e2 : sin (m + d) - sin (m - d) = 2 * cos m * sin d := by
    rw [sin_add, sin_sub]
    ring
  have e3 : sin (2 * (m + d)) - sin (2 * (m - d)) = 4 * (1 - 2 * sin m ^ 2) * sin d * cos d := by
    rw [mul_add, mul_sub, sin_add, sin_sub, sin_two_mul d,
      cos_two_mul_eq_one_sub m]
    ring
  have e4 := sin_two_mul (m + d)
  have e5 := sin_two_mul (m - d)
  rw [e3]
  linear_combination 2 * h3 - a * sin m * e1 - b * cos m * e2 + (a - b) / 2 * (e4 - e5 - e3)
    - 2 * b * sin d * sin_sq_add_cos_sq m

end PhysicsMath.Mathematics
