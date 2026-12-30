module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
public import PhysicsMath.ClassicalMechanics.RotatingFrames.Frame

/-!
# A falling body on the rotating earth

`r'' = g - 2Ω × r'` with a constant acceleration of gravity `g` and a constant angular velocity
`Ω`: the exact solution, and the deflection to the east.

## Physical assumptions
Newton's equation in the frame of the earth (`Frame.lean`). Approximations, inputs: `g` is
constant (it includes the centrifugal acceleration at the place), and there is no air. In the
coordinates used at the end the axes are east, north and up at the latitude `λ`.

## Main definitions
- `IsFallingMotion Ω g r w`, `fallPosition`, `fallVelocity`

## Main results
- `IsFallingMotion.position_unique`: initial position and velocity determine the motion
- `isFallingMotion_fallPosition`: **the exact solution**, for all initial values
- `east_deflection`: released at rest, the body is displaced to the east by
  `(1/3) Ω g cos λ t³`, with an error of at most `g |cos λ| Ω³ t⁵/15`
- `north_deflection_le`: the displacement to the south is of the order `g Ω² t⁴`
- `east_fall_100m`: after a fall of 100 m at the equator, between `2.1` and `2.3` cm

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §39, problem
-/

@[expose] public section

open Real PhysicsMath.ClassicalMechanics.Kepler PhysicsMath.ClassicalMechanics.RigidBodies
open scoped InnerProductSpace

namespace PhysicsMath.ClassicalMechanics.RotatingFrames

/-- A motion with `r'' = g - 2Ω × r'`: position `r`, velocity `w`. -/
structure IsFallingMotion (Ω g : Space) (r w : ℝ → Space) : Prop where
  /-- `w` is the velocity. -/
  hasDerivAt_position : ∀ t, HasDerivAt r (w t) t
  /-- Gravity and the Coriolis acceleration. -/
  hasDerivAt_velocity : ∀ t, HasDerivAt w (g - (2 : ℝ) • cross Ω (w t)) t

variable {Ω g : Space} {r w r' w' : ℝ → Space}

/-- **Determinism**: initial position and velocity determine the motion. -/
theorem IsFallingMotion.position_unique (h : IsFallingMotion Ω g r w)
    (h' : IsFallingMotion Ω g r' w') (hr : r 0 = r' 0) (hw : w 0 = w' 0) : r = r' := by
  have hd : ∀ t, HasDerivAt (fun s => w s - w' s) (-((2 : ℝ) • cross Ω (w t - w' t))) t :=
    fun t => by
      refine ((h.hasDerivAt_velocity t).sub (h'.hasDerivAt_velocity t)).congr_deriv ?_
      rw [sub_eq_add_neg (w t), ← neg_one_smul ℝ (w' t), cross_add_right, cross_smul_right]
      module
  have hn : ∀ t, HasDerivAt (fun s => ‖w s - w' s‖ ^ 2) 0 t := fun t => by
    refine (hd t).norm_sq.congr_deriv ?_
    rw [inner_neg_right, real_inner_smul_right, inner_cross_cycle, RigidBodies.cross_self,
      inner_zero_right]
    ring
  have hww : ∀ t, w t = w' t := fun t => by
    have := is_const_of_deriv_eq_zero (fun t => (hn t).differentiableAt) (fun t => (hn t).deriv)
      t 0
    rw [hw, sub_self, norm_zero, zero_pow two_ne_zero, pow_eq_zero_iff two_ne_zero,
      norm_eq_zero, sub_eq_zero] at this
    exact this
  have hz : ∀ t, HasDerivAt (fun s => r s - r' s) 0 t := fun t =>
    ((h.hasDerivAt_position t).sub (h'.hasDerivAt_position t)).congr_deriv
      (by rw [hww, sub_self])
  funext t
  have := is_const_of_deriv_eq_zero (fun t => (hz t).differentiableAt) (fun t => (hz t).deriv) t 0
  rwa [hr, sub_self, sub_eq_zero] at this

/-- `c₀ v + c₁ Ω × v + c₂ Ω × (Ω × v)`. -/
noncomputable def crossPolynomial (Ω : Space) (c₀ c₁ c₂ : ℝ) (v : Space) : Space :=
  c₀ • v + c₁ • cross Ω v + c₂ • cross Ω (cross Ω v)

private theorem cross_crossPolynomial (Ω v : Space) (c₀ c₁ c₂ : ℝ) :
    cross Ω (crossPolynomial Ω c₀ c₁ c₂ v)
      = crossPolynomial Ω 0 (c₀ - c₂ * ‖Ω‖ ^ 2) c₁ v := by
  have h3 : cross Ω (cross Ω (cross Ω v)) = -(‖Ω‖ ^ 2) • cross Ω v := by
    rw [cross_cross, ← inner_cross_left, RigidBodies.cross_self, inner_zero_left, zero_smul,
      zero_sub, real_inner_self_eq_norm_sq, neg_smul]
  simp only [crossPolynomial, cross_add_right, cross_smul_right, h3]
  module

private theorem hasDerivAt_crossPolynomial (Ω v : Space) {c₀ c₁ c₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ}
    (h₀ : HasDerivAt c₀ d₀ t) (h₁ : HasDerivAt c₁ d₁ t) (h₂ : HasDerivAt c₂ d₂ t) :
    HasDerivAt (fun s => crossPolynomial Ω (c₀ s) (c₁ s) (c₂ s) v)
      (crossPolynomial Ω d₀ d₁ d₂ v) t :=
  ((h₀.smul_const v).add (h₁.smul_const _)).add (h₂.smul_const _)

/-- The coefficient of `-Ω × g` in the position, `(2Ωt - sin 2Ωt)/(4Ω³)`. -/
noncomputable def fallCoeffOne (ω t : ℝ) : ℝ := (2 * ω * t - sin (2 * ω * t)) / (4 * ω ^ 3)

/-- The coefficient of `Ω × (Ω × g)` in the position,
`(2Ω²t² - 1 + cos 2Ωt)/(4Ω⁴)`. -/
noncomputable def fallCoeffTwo (ω t : ℝ) : ℝ :=
  (2 * ω ^ 2 * t ^ 2 - 1 + cos (2 * ω * t)) / (4 * ω ^ 4)

/-- The exact velocity with the initial velocity `w₀`. -/
noncomputable def fallVelocity (Ω g w₀ : Space) (t : ℝ) : Space :=
  crossPolynomial Ω 1 (-(sin (2 * ‖Ω‖ * t) / ‖Ω‖)) ((1 - cos (2 * ‖Ω‖ * t)) / ‖Ω‖ ^ 2) w₀
    + crossPolynomial Ω t (-((1 - cos (2 * ‖Ω‖ * t)) / (2 * ‖Ω‖ ^ 2)))
      ((t - sin (2 * ‖Ω‖ * t) / (2 * ‖Ω‖)) / ‖Ω‖ ^ 2) g

/-- The exact position with the initial position `r₀` and the initial velocity `w₀`. -/
noncomputable def fallPosition (Ω g r₀ w₀ : Space) (t : ℝ) : Space :=
  r₀ + crossPolynomial Ω t (-((1 - cos (2 * ‖Ω‖ * t)) / (2 * ‖Ω‖ ^ 2)))
      ((t - sin (2 * ‖Ω‖ * t) / (2 * ‖Ω‖)) / ‖Ω‖ ^ 2) w₀
    + crossPolynomial Ω (t ^ 2 / 2) (-fallCoeffOne ‖Ω‖ t) (fallCoeffTwo ‖Ω‖ t) g

@[simp]
theorem fallPosition_zero (Ω g r₀ w₀ : Space) : fallPosition Ω g r₀ w₀ 0 = r₀ := by
  simp [fallPosition, crossPolynomial, fallCoeffOne, fallCoeffTwo]

@[simp]
theorem fallVelocity_zero (Ω g w₀ : Space) : fallVelocity Ω g w₀ 0 = w₀ := by
  simp [fallVelocity, crossPolynomial]

/-- **The exact solution** of `r'' = g - 2Ω × r'`. -/
theorem isFallingMotion_fallPosition (hΩ : Ω ≠ 0) (g r₀ w₀ : Space) :
    IsFallingMotion Ω g (fallPosition Ω g r₀ w₀) (fallVelocity Ω g w₀) := by
  have hn : ‖Ω‖ ≠ 0 := norm_ne_zero_iff.2 hΩ
  have hs : ∀ t, HasDerivAt (fun s => sin (2 * ‖Ω‖ * s))
      (cos (2 * ‖Ω‖ * t) * (2 * ‖Ω‖)) t := fun t => by
    simpa using ((hasDerivAt_id' t).const_mul (2 * ‖Ω‖)).sin
  have hc : ∀ t, HasDerivAt (fun s => cos (2 * ‖Ω‖ * s))
      (-sin (2 * ‖Ω‖ * t) * (2 * ‖Ω‖)) t := fun t => by
    simpa using ((hasDerivAt_id' t).const_mul (2 * ‖Ω‖)).cos
  have c1 : ∀ t, HasDerivAt (fun s => -((1 - cos (2 * ‖Ω‖ * s)) / (2 * ‖Ω‖ ^ 2)))
      (-(sin (2 * ‖Ω‖ * t) / ‖Ω‖)) t := fun t => by
    refine ((((hc t).const_sub 1).div_const (2 * ‖Ω‖ ^ 2)).fun_neg).congr_deriv ?_
    field_simp
  have c2 : ∀ t, HasDerivAt (fun s => (s - sin (2 * ‖Ω‖ * s) / (2 * ‖Ω‖)) / ‖Ω‖ ^ 2)
      ((1 - cos (2 * ‖Ω‖ * t)) / ‖Ω‖ ^ 2) t := fun t => by
    refine (((hasDerivAt_id' t).sub ((hs t).div_const (2 * ‖Ω‖))).div_const _).congr_deriv ?_
    field_simp
  refine ⟨fun t => ?_, fun t => ?_⟩
  · have a1 : HasDerivAt (fun s => -fallCoeffOne ‖Ω‖ s)
        (-((1 - cos (2 * ‖Ω‖ * t)) / (2 * ‖Ω‖ ^ 2))) t := by
      refine (((((hasDerivAt_id' t).const_mul (2 * ‖Ω‖)).sub (hs t)).div_const
        (4 * ‖Ω‖ ^ 3)).fun_neg).congr_deriv ?_
      field_simp
      ring
    have a2 : HasDerivAt (fallCoeffTwo ‖Ω‖)
        ((t - sin (2 * ‖Ω‖ * t) / (2 * ‖Ω‖)) / ‖Ω‖ ^ 2) t := by
      refine (((((hasDerivAt_pow 2 t).const_mul (2 * ‖Ω‖ ^ 2)).sub_const 1).add (hc t)).div_const
        (4 * ‖Ω‖ ^ 4)).congr_deriv ?_
      push_cast
      field_simp
      ring
    have a0 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      refine ((hasDerivAt_pow 2 t).div_const 2).congr_deriv ?_
      push_cast
      ring
    refine (((hasDerivAt_crossPolynomial Ω w₀ (hasDerivAt_id' t) (c1 t) (c2 t)).const_add r₀).add
      (hasDerivAt_crossPolynomial Ω g a0 a1 a2)).congr_deriv ?_
    rfl
  · have e1 : HasDerivAt (fun s => -(sin (2 * ‖Ω‖ * s) / ‖Ω‖)) (-2 * cos (2 * ‖Ω‖ * t)) t := by
      refine ((hs t).div_const ‖Ω‖).fun_neg.congr_deriv ?_
      field_simp
    have e2 : HasDerivAt (fun s => (1 - cos (2 * ‖Ω‖ * s)) / ‖Ω‖ ^ 2)
        (2 * sin (2 * ‖Ω‖ * t) / ‖Ω‖) t := by
      refine (((hc t).const_sub 1).div_const _).congr_deriv ?_
      field_simp
    refine ((hasDerivAt_crossPolynomial Ω w₀ (hasDerivAt_const t (1 : ℝ)) e1 e2).add
      (hasDerivAt_crossPolynomial Ω g (hasDerivAt_id' t) (c1 t) (c2 t))).congr_deriv ?_
    simp only [fallVelocity, cross_add_right, cross_crossPolynomial]
    unfold crossPolynomial
    match_scalars <;> field_simp <;> ring

/-! ### East, north and up -/

/-- The angular velocity of the earth at the latitude `lat`, in the directions east, north, up. -/
noncomputable def earthAngularVelocity (ω lat : ℝ) : Space := !₂[0, ω * cos lat, ω * sin lat]

/-- The acceleration of gravity, downwards. -/
noncomputable def gravity (g : ℝ) : Space := !₂[0, 0, -g]

theorem norm_earthAngularVelocity {ω : ℝ} (hω : 0 ≤ ω) (lat : ℝ) :
    ‖earthAngularVelocity ω lat‖ = ω := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [earthAngularVelocity, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, norm_zero, Real.norm_eq_abs, sq_abs]
  rw [show (0 : ℝ) ^ 2 + (ω * cos lat) ^ 2 + (ω * sin lat) ^ 2 = ω ^ 2 by
    linear_combination ω ^ 2 * sin_sq_add_cos_sq lat, sqrt_sq hω]

/-- The three coordinates of the motion released at rest at the origin. -/
theorem fall_coordinates {ω : ℝ} (hω : 0 < ω) (lat g : ℝ) {r w : ℝ → Space}
    (h : IsFallingMotion (earthAngularVelocity ω lat) (gravity g) r w) (hr : r 0 = 0)
    (hw : w 0 = 0) (t : ℝ) :
    r t 0 = fallCoeffOne ω t * (ω * g * cos lat)
      ∧ r t 1 = -(fallCoeffTwo ω t * (ω ^ 2 * g * sin lat * cos lat))
      ∧ r t 2 = -(g * t ^ 2 / 2) + fallCoeffTwo ω t * (ω ^ 2 * g * cos lat ^ 2) := by
  have hΩ : earthAngularVelocity ω lat ≠ 0 :=
    norm_ne_zero_iff.1 (by rw [norm_earthAngularVelocity hω.le]; exact hω.ne')
  have hr' := h.position_unique (isFallingMotion_fallPosition hΩ (gravity g) 0 0)
    (by rw [hr, fallPosition_zero]) (by rw [hw, fallVelocity_zero])
  have e : r t = crossPolynomial (earthAngularVelocity ω lat) (t ^ 2 / 2)
      (-fallCoeffOne ω t) (fallCoeffTwo ω t) (gravity g) := by
    rw [congrFun hr' t, fallPosition, norm_earthAngularVelocity hω.le]
    simp [crossPolynomial]
  refine ⟨?_, ?_, ?_⟩ <;> rw [e] <;>
    simp only [crossPolynomial, PiLp.add_apply, PiLp.smul_apply, cross_apply_zero,
      cross_apply_one, cross_apply_two, earthAngularVelocity, gravity, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      smul_eq_mul] <;> ring

/-- `t³/3 - Ω²t⁵/15 ≤ (2Ωt - sin 2Ωt)/(4Ω³) ≤ t³/3`. -/
theorem fallCoeffOne_bounds {ω t : ℝ} (hω : 0 < ω) (ht : 0 ≤ t) :
    t ^ 3 / 3 - ω ^ 2 * t ^ 5 / 15 ≤ fallCoeffOne ω t ∧ fallCoeffOne ω t ≤ t ^ 3 / 3 := by
  have hx : 0 ≤ 2 * ω * t := by positivity
  have h1 := sin_le_sub_cube_add_pow_five hx
  have h2 : 2 * ω * t - (2 * ω * t) ^ 3 / 6 ≤ sin (2 * ω * t) := by
    rcases hx.eq_or_lt with h | h
    · simp [← h]
    · exact (sin_gt_sub_cube h).le
  unfold fallCoeffOne
  have h4 : 0 < 4 * ω ^ 3 := by positivity
  rw [le_div_iff₀ h4, div_le_iff₀ h4]
  constructor
  · linear_combination h1
  · linear_combination h2

/-- **The deflection to the east**: a body released at rest is displaced by `(1/3) Ω g cos λ t³`,
up to an error of at most `g |cos λ| Ω³ t⁵/15`. -/
theorem east_deflection {ω g lat : ℝ} (hω : 0 < ω) (hg : 0 ≤ g) {r w : ℝ → Space}
    (h : IsFallingMotion (earthAngularVelocity ω lat) (gravity g) r w) (hr : r 0 = 0)
    (hw : w 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    |r t 0 - ω * g * cos lat * t ^ 3 / 3| ≤ g * |cos lat| * ω ^ 3 * t ^ 5 / 15 := by
  obtain ⟨h1, h2⟩ := fallCoeffOne_bounds hω ht
  rw [(fall_coordinates hω lat g h hr hw t).1,
    show fallCoeffOne ω t * (ω * g * cos lat) - ω * g * cos lat * t ^ 3 / 3
      = (fallCoeffOne ω t - t ^ 3 / 3) * (ω * g * cos lat) by ring,
    abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hω.le hg)]
  have : |fallCoeffOne ω t - t ^ 3 / 3| ≤ ω ^ 2 * t ^ 5 / 15 :=
    abs_le.2 ⟨by linarith, (sub_nonpos.2 h2).trans (by positivity)⟩
  refine (mul_le_mul_of_nonneg_right this (by positivity)).trans_eq ?_
  ring

/-- The displacement in the north–south direction is at most `g Ω² t⁴ |sin λ cos λ|/6`. -/
theorem north_deflection_le {ω g lat : ℝ} (hω : 0 < ω) (hg : 0 ≤ g) {r w : ℝ → Space}
    (h : IsFallingMotion (earthAngularVelocity ω lat) (gravity g) r w) (hr : r 0 = 0)
    (hw : w 0 = 0) (t : ℝ) : |r t 1| ≤ g * ω ^ 2 * t ^ 4 * |sin lat * cos lat| / 6 := by
  have h4 : 0 < 4 * ω ^ 4 := by positivity
  have h0 : 0 ≤ fallCoeffTwo ω t := by
    refine div_nonneg ?_ h4.le
    have := one_sub_sq_div_two_le_cos (x := 2 * ω * t)
    linear_combination this
  have h1 : fallCoeffTwo ω t ≤ t ^ 4 / 6 := by
    have := cos_le_one_sub_sq_div_two_add_pow_four (2 * ω * t)
    rw [fallCoeffTwo, div_le_iff₀ h4]
    linear_combination this
  rw [(fall_coordinates hω lat g h hr hw t).2.1, abs_neg, abs_mul, abs_of_nonneg h0,
    show ω ^ 2 * g * sin lat * cos lat = ω ^ 2 * g * (sin lat * cos lat) by ring, abs_mul,
    abs_of_nonneg (mul_nonneg (sq_nonneg ω) hg)]
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
  ring

/-- **A fall of 100 m at the equator** (`g = 9.81 m/s²`, `Ω = 7.2921·10⁻⁵ /s`): when the body has
fallen 100 m, within the first ten seconds, it has moved between `2.1` and `2.3` cm to the
east. -/
theorem east_fall_100m {r w : ℝ → Space}
    (h : IsFallingMotion (earthAngularVelocity 7.2921e-5 0) (gravity 9.81) r w) (hr : r 0 = 0)
    (hw : w 0 = 0) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 10) (hz : r t 2 = -100) :
    0.021 < r t 0 ∧ r t 0 < 0.023 := by
  set ω : ℝ := 7.2921e-5 with hωv
  have hω : 0 < ω := by norm_num [hωv]
  obtain ⟨h0, -, h2⟩ := fall_coordinates hω 0 9.81 h hr hw t
  have esin : fallCoeffTwo ω t * ω ^ 2 = t ^ 2 / 2 - sin (ω * t) ^ 2 / (2 * ω ^ 2) := by
    rw [fallCoeffTwo, sin_sq_eq_half_sub, mul_assoc 2 ω t]
    field_simp
    ring
  have hsin : sin (ω * t) ^ 2 = 200 * ω ^ 2 / 9.81 := by
    rw [hz, cos_zero, one_pow, mul_one, ← mul_assoc, esin] at h2
    field_simp at h2 ⊢
    linarith
  set u := ω * t with hu
  have hu0 : 0 ≤ u := mul_nonneg hω.le ht
  have hu1 : u ≤ 0.00073 := by
    refine (mul_le_mul_of_nonneg_left ht' hω.le).trans ?_
    norm_num [hωv]
  have hu2 : u ^ 2 ≤ 0.000001 := by nlinarith
  have s1 : sin u ≤ u := sin_le hu0
  have s2 : u * (1 - 0.000001) ≤ sin u := by
    have : u - u ^ 3 / 6 ≤ sin u := by
      rcases hu0.eq_or_lt with h | h
      · simp [← h]
      · exact (sin_gt_sub_cube h).le
    have h3 : u ^ 3 ≤ u * 0.000001 := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left hu2 hu0
    linarith
  have l1 : 200 * ω ^ 2 / 9.81 ≤ u ^ 2 := by
    rw [← hsin]
    exact pow_le_pow_left₀ (le_trans (mul_nonneg hu0 (by norm_num)) s2) s1 2
  have l2 : (u * (1 - 0.000001)) ^ 2 ≤ 200 * ω ^ 2 / 9.81 := by
    rw [← hsin]
    exact pow_le_pow_left₀ (mul_nonneg hu0 (by norm_num)) s2 2
  have tl : 4.515 < t := by
    by_contra hc
    rw [not_lt] at hc
    have := pow_le_pow_left₀ ht hc 2
    rw [hu, mul_pow] at l1
    have h5 : 200 / 9.81 ≤ t ^ 2 := by
      refine le_of_mul_le_mul_left ?_ (pow_pos hω 2)
      linear_combination l1
    norm_num at h5 this
    linarith
  have th : t < 4.516 := by
    by_contra hc
    rw [not_lt] at hc
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4.516) hc 2
    rw [hu, mul_pow, mul_pow] at l2
    have h5 : t ^ 2 * (1 - 0.000001) ^ 2 ≤ 200 / 9.81 := by
      refine le_of_mul_le_mul_left ?_ (pow_pos hω 2)
      linear_combination l2
    norm_num at h5 this
    linarith
  obtain ⟨b1, b2⟩ := fallCoeffOne_bounds hω ht
  have t3l := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4.515) tl.le 3
  have t3h := pow_le_pow_left₀ ht th.le 3
  have t5 := pow_le_pow_left₀ ht th.le 5
  have e5 : ω ^ 2 * t ^ 5 ≤ ω ^ 2 * 4.516 ^ 5 := mul_le_mul_of_nonneg_left t5 (sq_nonneg _)
  have hlo : (30.6 : ℝ) < fallCoeffOne ω t := by
    have : ω ^ 2 * 4.516 ^ 5 ≤ 0.001 := by norm_num [hωv]
    have : (30.67 : ℝ) ≤ 4.515 ^ 3 / 3 := by norm_num
    linarith
  have hhi : fallCoeffOne ω t < 30.71 := by
    have : (4.516 : ℝ) ^ 3 / 3 < 30.71 := by norm_num
    linarith
  rw [h0, cos_zero, mul_one]
  have k : 0.000715 < ω * 9.81 ∧ ω * 9.81 < 0.000716 := by norm_num [hωv]
  constructor
  · calc (0.021 : ℝ) < 30.6 * 0.000715 := by norm_num
      _ ≤ fallCoeffOne ω t * (ω * 9.81) :=
        mul_le_mul hlo.le k.1.le (by norm_num) (le_trans (by norm_num) hlo.le)
  · calc fallCoeffOne ω t * (ω * 9.81) ≤ 30.71 * 0.000716 :=
        mul_le_mul hhi.le k.2.le (mul_nonneg hω.le (by norm_num)) (by norm_num)
      _ < 0.023 := by norm_num

end PhysicsMath.ClassicalMechanics.RotatingFrames
