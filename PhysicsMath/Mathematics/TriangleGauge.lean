module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Logic.Equiv.Fin.Rotate
public import PhysicsMath.Mathematics.ConvexGauge
public import PhysicsMath.Mathematics.SoftMaximum

/-!
# Smooth convex curves that approach an equilateral triangle

The equilateral triangle with the sides at the distance `1` from the origin is the curve
`e^{ix}/g(x)` for the maximum `g(x)` of the three functions `cos (x - θᵢ)`, where the `θᵢ` are the
directions of the normals of the sides. With the smooth maximum `g_n` of `SoftMaximum.lean` in its
place the curve is smooth and strictly convex, and for `n → ∞` it approaches the triangle. The
directions are `π/3`, `π` and `-π/3`, so that `0` and `2π/3` are corners. Pure mathematics; no
physical assumption is used.

## Main definitions
- `triangleGauge n`

## Main results
- `isConvexGauge_triangleGauge`, `periodic_triangleGauge`: the period is `2π/3`
- `abs_deriv_triangleGauge_lt`: **`|g_n'| < √3 g_n`** for every `n > 0`
- `triangleGauge_add_pos`: `g_n + ε g_n' > 0` for `0 ≤ ε ≤ 1/√3`
- `tendsto_triangleGauge`, `tendsto_deriv_triangleGauge`: `g_n → cos (x - π/3)` and
  `g_n' → -sin (x - π/3)` between two corners
-/

@[expose] public section

open Filter Function Real Set
open scoped Topology

namespace PhysicsMath.Mathematics

variable {n x : ℝ}

/-- The directions of the normals of the sides of the triangle. -/
noncomputable def triangleAngle : Fin 3 → ℝ := ![π / 3, π, -(π / 3)]

/-- **The gauge of a smooth curve near the triangle**: the smooth maximum of `cos (x - θᵢ)`. -/
noncomputable def triangleGauge (n x : ℝ) : ℝ := softMax n fun i => cos (x - triangleAngle i)

private theorem angle_zero : triangleAngle 0 = π / 3 := by simp [triangleAngle]

private theorem angle_one : triangleAngle 1 = π := by simp [triangleAngle]

private theorem angle_two : triangleAngle 2 = -(π / 3) := by simp [triangleAngle]

private theorem cos_zero (x : ℝ) : cos (x - triangleAngle 0) = cos x / 2 + √3 / 2 * sin x := by
  rw [angle_zero, cos_sub, cos_pi_div_three, sin_pi_div_three]
  ring

private theorem cos_one (x : ℝ) : cos (x - triangleAngle 1) = -cos x := by
  rw [angle_one, cos_sub_pi]

private theorem cos_two (x : ℝ) : cos (x - triangleAngle 2) = cos x / 2 - √3 / 2 * sin x := by
  rw [angle_two, sub_neg_eq_add, cos_add, cos_pi_div_three, sin_pi_div_three]
  ring

private theorem sin_zero' (x : ℝ) : sin (x - triangleAngle 0) = sin x / 2 - √3 / 2 * cos x := by
  rw [angle_zero, sin_sub, cos_pi_div_three, sin_pi_div_three]
  ring

private theorem sin_one (x : ℝ) : sin (x - triangleAngle 1) = -sin x := by
  rw [angle_one, sin_sub_pi]

private theorem sin_two (x : ℝ) : sin (x - triangleAngle 2) = sin x / 2 + √3 / 2 * cos x := by
  rw [angle_two, sub_neg_eq_add, sin_add, cos_pi_div_three, sin_pi_div_three]
  ring

private theorem hasDerivAt_cos_sub (θ x : ℝ) :
    HasDerivAt (fun x => cos (x - θ)) (-sin (x - θ)) x :=
  (((hasDerivAt_id' x).sub_const θ).cos).congr_deriv (mul_one _)

private theorem hasDerivAt_neg_sin_sub (θ x : ℝ) :
    HasDerivAt (fun x => -sin (x - θ)) (-cos (x - θ)) x :=
  (((hasDerivAt_id' x).sub_const θ).sin).neg.congr_deriv (by rw [mul_one])

theorem deriv_triangleGauge (hn : n ≠ 0) : deriv (triangleGauge n) = fun x =>
    softMean n (fun i => cos (x - triangleAngle i)) fun i => -sin (x - triangleAngle i) :=
  funext fun x => (hasDerivAt_softMax (a := fun i x => cos (x - triangleAngle i))
    (b := fun i x => -sin (x - triangleAngle i)) hn
    fun i => hasDerivAt_cos_sub (triangleAngle i) x).deriv

theorem le_triangleGauge (hn : 0 < n) (x : ℝ) : cos (x - π / 3) ≤ triangleGauge n x := by
  have h := le_softMax hn (fun i => cos (x - triangleAngle i)) 0
  rwa [angle_zero] at h

theorem triangleGauge_le (hn : 1 ≤ n) (x : ℝ) : triangleGauge n x ≤ 3 := by
  have h1 := softMax_le (zero_lt_one.trans_le hn) fun i => cos_le_one (x - triangleAngle i)
  rw [Fintype.card_fin] at h1
  have h2 := log_le_sub_one_of_pos (Nat.cast_pos.2 three_pos : (0 : ℝ) < (3 : ℕ))
  have h3 := div_le_self (log_nonneg (by norm_num : (1 : ℝ) ≤ (3 : ℕ))) hn
  rw [triangleGauge]
  push_cast at h1 h2 h3
  linarith

/-- **The period of the gauge is `2π/3`.** -/
theorem periodic_triangleGauge (n : ℝ) : Periodic (triangleGauge n) (2 * π / 3) := fun x => by
  have e0 : cos (x + 2 * π / 3 - triangleAngle 0) = cos (x - triangleAngle 2) := by
    congr 1
    rw [angle_zero, angle_two]
    ring
  have e1 : cos (x + 2 * π / 3 - triangleAngle 1) = cos (x - triangleAngle 0) := by
    congr 1
    rw [angle_one, angle_zero]
    ring
  have e2 : cos (x + 2 * π / 3 - triangleAngle 2) = cos (x - triangleAngle 1) := by
    rw [← cos_sub_two_pi]
    congr 1
    rw [angle_two, angle_one]
    ring
  simp only [triangleGauge, softMax, Fin.sum_univ_three, e0, e1, e2]
  congr 2
  ring

/-- **The slope of the gauge is bounded** by `√3 g_n`, for every `n`. -/
theorem abs_deriv_triangleGauge_lt (hn : 0 < n) (x : ℝ) :
    |deriv (triangleGauge n) x| < √3 * triangleGauge n x := by
  have h3 : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
  have h0 : 0 < √3 := sqrt_pos.2 (by norm_num)
  set y : Fin 3 → ℝ := fun i => cos (x - triangleAngle i) with hy
  have h1 := softMean_comp_perm_le hn y (finRotate 3)
  have h2 := softMean_comp_perm_le hn y (finRotate 3).symm
  have hS := sum_exp_mul_pos n y
  rw [softMean, softMean, div_le_div_iff_of_pos_right hS, Fin.sum_univ_three,
    Fin.sum_univ_three] at h1 h2
  have h4 : |√3 * deriv (triangleGauge n) x| ≤ 3 * softMean n y y := by
    simp only [deriv_triangleGauge hn.ne', softMean]
    rw [← mul_div_assoc, ← mul_div_assoc, abs_div, abs_of_pos hS, div_le_div_iff_of_pos_right hS,
      Fin.sum_univ_three, Fin.sum_univ_three, abs_le]
    have r0 : (finRotate 3) 0 = 1 := rfl
    have r1 : (finRotate 3) 1 = 2 := rfl
    have r2 : (finRotate 3) 2 = 0 := rfl
    have s0 : (finRotate 3).symm 0 = 2 := rfl
    have s1 : (finRotate 3).symm 1 = 0 := rfl
    have s2 : (finRotate 3).symm 2 = 1 := rfl
    rw [r0, r1, r2] at h1
    rw [s0, s1, s2] at h2
    generalize exp (n * y 0) = p0 at *
    generalize exp (n * y 1) = p1 at *
    generalize exp (n * y 2) = p2 at *
    simp only [hy, cos_zero, cos_one, cos_two] at h1 h2
    simp only [hy, cos_zero, cos_one, cos_two, sin_zero', sin_one, sin_two]
    constructor
    · linear_combination 2 * h1 + (p2 - p0) * cos x / 2 * h3
    · linear_combination 2 * h2 + (p0 - p2) * cos x / 2 * h3
  have h5 := softMean_lt_softMax hn y
  rw [abs_mul, abs_of_pos h0] at h4
  refine lt_of_mul_lt_mul_left ?_ h0.le
  rw [← mul_assoc, h3]
  exact h4.trans_lt (mul_lt_mul_of_pos_left h5 three_pos)

/-- `g_n + ε g_n' > 0` for `0 ≤ ε ≤ 1/√3`. -/
theorem triangleGauge_add_pos (hn : 0 < n) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : √3 * ε ≤ 1) (x : ℝ) :
    0 < triangleGauge n x + ε * deriv (triangleGauge n) x := by
  have h2 := abs_deriv_triangleGauge_lt hn x
  have h3 := pos_of_mul_pos_right ((abs_nonneg _).trans_lt h2) (sqrt_nonneg 3)
  rcases h0.eq_or_lt with rfl | h0
  · rwa [zero_mul, add_zero]
  have h4 := mul_lt_mul_of_pos_left (neg_lt_of_abs_lt h2) h0
  have h5 := mul_le_mul_of_nonneg_right h1 h3.le
  linarith

/-- **The curve with this gauge is smooth and strictly convex.** -/
theorem isConvexGauge_triangleGauge (hn : 0 < n) : IsConvexGauge (triangleGauge n) where
  contDiff := by
    refine (ContDiff.log (ContDiff.sum fun i _ => ?_) fun x =>
      (sum_exp_mul_pos n _).ne').div_const n
    exact (contDiff_const.mul (contDiff_cos.comp (contDiff_id.sub contDiff_const))).exp
  periodic := by
    have h := (periodic_triangleGauge n).nat_mul 3
    have e : ((3 : ℕ) : ℝ) * (2 * π / 3) = 2 * π := by
      push_cast
      ring
    rwa [e] at h
  pos x := pos_of_mul_pos_right
    ((abs_nonneg _).trans_lt (abs_deriv_triangleGauge_lt hn x)) (sqrt_nonneg 3)
  curvature_pos x := by
    rw [deriv_triangleGauge hn.ne',
      (hasDerivAt_softMean (fun i => hasDerivAt_cos_sub (triangleAngle i) x)
        fun i => hasDerivAt_neg_sin_sub (triangleAngle i) x).deriv]
    exact softMax_add_second_deriv_pos hn _ _

/-- At a corner the slope is zero, by symmetry. -/
theorem deriv_triangleGauge_zero (hn : n ≠ 0) : deriv (triangleGauge n) 0 = 0 := by
  simp only [deriv_triangleGauge hn, softMean, Fin.sum_univ_three, cos_zero, cos_one, cos_two,
    sin_zero', sin_one, sin_two, sin_zero]
  ring_nf

private theorem cos_zero_sub_one (x : ℝ) :
    cos (x - triangleAngle 0) - cos (x - triangleAngle 1) = √3 * cos (x - π / 6) := by
  rw [cos_zero, cos_one, cos_sub, cos_pi_div_six, sin_pi_div_six]
  linear_combination -cos x / 2 * mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)

private theorem cos_zero_sub_two (x : ℝ) :
    cos (x - triangleAngle 0) - cos (x - triangleAngle 2) = √3 * sin x := by
  rw [cos_zero, cos_two]
  ring

private theorem cos_sub_le (hx : x ∈ Icc 0 (2 * π / 3)) (j : Fin 3) :
    cos (x - triangleAngle j) ≤ cos (x - triangleAngle 0) :=
  match j with
  | 0 => le_rfl
  | 1 => sub_nonneg.1 (cos_zero_sub_one x ▸ mul_nonneg (sqrt_nonneg 3)
      (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hx.1, pi_pos])
        (by linarith [hx.2, pi_pos])))
  | 2 => sub_nonneg.1 (cos_zero_sub_two x ▸ mul_nonneg (sqrt_nonneg 3)
      (sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, pi_pos])))

private theorem cos_sub_lt (hx : x ∈ Ioo 0 (2 * π / 3)) (j : Fin 3) (hj : j ≠ 0) :
    cos (x - triangleAngle j) < cos (x - triangleAngle 0) := by
  have h0 : 0 < √3 := sqrt_pos.2 (by norm_num)
  match j with
  | 0 => exact absurd rfl hj
  | 1 => exact sub_pos.1 (cos_zero_sub_one x ▸ mul_pos h0 (cos_pos_of_mem_Ioo
      ⟨by linarith [hx.1, pi_pos], by linarith [hx.2, pi_pos]⟩))
  | 2 => exact sub_pos.1 (cos_zero_sub_two x ▸ mul_pos h0
      (sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, pi_pos])))

/-- **The limit of the gauge** is that of the side of the triangle. -/
theorem tendsto_triangleGauge (hx : x ∈ Icc 0 (2 * π / 3)) :
    Tendsto (fun n => triangleGauge n x) atTop (𝓝 (cos (x - π / 3))) := by
  have h := tendsto_softMax (i := (0 : Fin 3)) (cos_sub_le hx)
  rwa [angle_zero] at h

/-- **The limit of the slope** between two corners. -/
theorem tendsto_deriv_triangleGauge (hx : x ∈ Ioo 0 (2 * π / 3)) :
    Tendsto (fun n => deriv (triangleGauge n) x) atTop (𝓝 (-sin (x - π / 3))) := by
  have h := tendsto_softMean (i := (0 : Fin 3)) (y := fun i => cos (x - triangleAngle i))
    (cos_sub_lt hx) fun i => -sin (x - triangleAngle i)
  rw [angle_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [deriv_triangleGauge hn]

end PhysicsMath.Mathematics
