module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.LinearOscillator

/-!
# The cycloidal pendulum

A bead slides without friction on the cycloid `x = r(φ + sin φ)`, `y = r(1 - cos φ)`, lowest at the
origin. Its arc length `s = 4r sin(φ/2)`, measured from the lowest point, obeys
`s'' = -(g/4r) s`, so that the period is the same for every amplitude (Huygens).

## Physical assumptions
Newton's second law for a point mass in a uniform field of gravity `g`. The wire is an input: it
exerts a force normal to itself (no friction), so that `x'' + g ŷ` has no component along the
tangent.

## Main definitions
- `IsCycloidMotion r g φ`, `cycloidArc r φ`

## Main results
- `IsCycloidMotion.arc_length_eq`: `s = 4r sin(φ/2)` is the arc length from the lowest point
- `IsCycloidMotion.arc_eq`: **isochrony**: `s(t) = s(0) cos ωt + s'(0) sin(ωt)/ω` with
  `ω² = g/(4r)`, hence the period `4π√(r/g)` for every amplitude
- `isCycloidMotion_released`: such motions exist for every amplitude `|φ₀| < π`
-/

@[expose] public section

open Real Set PhysicsMath.Mathematics

namespace PhysicsMath.ClassicalMechanics.Pendulum

/-- The point of the cycloid with the parameter `φ`. -/
noncomputable def cycloidPoint (r φ : ℝ) : ℝ × ℝ := (r * (φ + sin φ), r * (1 - cos φ))

/-- A bead on the cycloid with the parameter `φ(t)` between the two cusps: the acceleration plus
`g ŷ` is normal to the wire. -/
structure IsCycloidMotion (r g : ℝ) (φ : ℝ → ℝ) : Prop where
  /-- The parameter of the bead has a velocity and an acceleration. -/
  contDiff : ContDiff ℝ 2 φ
  /-- The bead stays between the cusps. -/
  mem : ∀ t, φ t ∈ Ioo (-π) π
  /-- The wire exerts no force along itself: `(x'' + g ŷ) · ∂γ/∂φ = 0`. -/
  tangential : ∀ t,
    deriv (deriv fun s => (cycloidPoint r (φ s)).1) t * (r * (1 + cos (φ t)))
      + (deriv (deriv fun s => (cycloidPoint r (φ s)).2) t + g) * (r * sin (φ t)) = 0

/-- The arc length `4r sin(φ/2)` from the lowest point. -/
noncomputable def cycloidArc (r φ : ℝ) : ℝ := 4 * r * sin (φ / 2)

variable {r g : ℝ} {φ : ℝ → ℝ}

/-- `4r sin(φ/2)` is the length of the cycloid from the lowest point. -/
theorem cycloidArc_eq_length (hr : 0 ≤ r) {a : ℝ} (ha : a ∈ Icc (-π) π) :
    ∫ u in (0 : ℝ)..a, √(deriv (fun u => (cycloidPoint r u).1) u ^ 2
      + deriv (fun u => (cycloidPoint r u).2) u ^ 2) = cycloidArc r a := by
  have hx : ∀ u : ℝ, deriv (fun u => (cycloidPoint r u).1) u = r * (1 + cos u) := fun u =>
    (((hasDerivAt_id' u).add (hasDerivAt_sin u)).const_mul r).deriv
  have hy : ∀ u : ℝ, deriv (fun u => (cycloidPoint r u).2) u = r * sin u := fun u => by
    have := ((hasDerivAt_cos u).const_sub 1).const_mul r
    rw [neg_neg] at this
    exact this.deriv
  have e : EqOn (fun u => √(deriv (fun u => (cycloidPoint r u).1) u ^ 2
      + deriv (fun u => (cycloidPoint r u).2) u ^ 2)) (fun u => 2 * r * cos (u / 2))
      (uIcc 0 a) := by
    intro u hu
    have hu' : u ∈ Icc (-π) π := by
      have h0 : (0 : ℝ) ∈ Icc (-π) π := ⟨by linarith [pi_pos], pi_pos.le⟩
      exact ordConnected_Icc.uIcc_subset h0 ha hu
    have hc : 0 ≤ cos (u / 2) :=
      cos_nonneg_of_mem_Icc ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
    have c : cos u = 2 * cos (u / 2) ^ 2 - 1 := by
      rw [← cos_two_mul]
      congr 1
      ring
    dsimp only
    rw [hx, hy, show (r * (1 + cos u)) ^ 2 + (r * sin u) ^ 2 = (2 * r * cos (u / 2)) ^ 2 by
      rw [mul_pow r (sin u), sin_sq, c]
      ring]
    exact sqrt_sq (mul_nonneg (by positivity) hc)
  rw [intervalIntegral.integral_congr e]
  have hd : ∀ u : ℝ, HasDerivAt (cycloidArc r) (2 * r * cos (u / 2)) u := fun u => by
    refine ((((hasDerivAt_id' u).div_const 2).sin).const_mul (4 * r)).congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [cycloidArc]

/-- The arc length of a bead obeys `s'' = -(g/4r) s`. -/
theorem IsCycloidMotion.arc_hasDerivAt (h : IsCycloidMotion r g φ) (hr : r ≠ 0) (t : ℝ) :
    HasDerivAt (fun s => cycloidArc r (φ s)) (2 * r * cos (φ t / 2) * deriv φ t) t ∧
      HasDerivAt (fun s => 2 * r * cos (φ s / 2) * deriv φ s)
        (-(g / (4 * r)) * cycloidArc r (φ t)) t := by
  have h1 : ∀ t, HasDerivAt φ (deriv φ t) t := fun t =>
    (h.contDiff.differentiable two_ne_zero t).hasDerivAt
  have h2 : ∀ t, HasDerivAt (deriv φ) (deriv (deriv φ) t) t := fun t =>
    ((contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) φ by
      rw [one_add_one_eq_two]; exact h.contDiff)).2.2.differentiable one_ne_zero t).hasDerivAt
  have hx : deriv (fun s => (cycloidPoint r (φ s)).1)
      = fun s => r * (deriv φ s + cos (φ s) * deriv φ s) := funext fun s =>
    (((h1 s).add (h1 s).sin).const_mul r).deriv
  have hy : deriv (fun s => (cycloidPoint r (φ s)).2)
      = fun s => r * (sin (φ s) * deriv φ s) := funext fun s => by
    have := ((h1 s).cos.const_sub 1).const_mul r
    rw [show -(-sin (φ s) * deriv φ s) = sin (φ s) * deriv φ s by ring] at this
    exact this.deriv
  have hxx : deriv (deriv fun s => (cycloidPoint r (φ s)).1) t
      = r * (deriv (deriv φ) t + (-sin (φ t) * deriv φ t * deriv φ t
        + cos (φ t) * deriv (deriv φ) t)) := by
    rw [hx]
    exact (((h2 t).add ((h1 t).cos.mul (h2 t))).const_mul r).deriv
  have hyy : deriv (deriv fun s => (cycloidPoint r (φ s)).2) t
      = r * (cos (φ t) * deriv φ t * deriv φ t + sin (φ t) * deriv (deriv φ) t) := by
    rw [hy]
    exact (((h1 t).sin.mul (h2 t)).const_mul r).deriv
  have hc : 0 < cos (φ t / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [(h.mem t).1], by linarith [(h.mem t).2]⟩
  have c : cos (φ t) = 2 * cos (φ t / 2) ^ 2 - 1 := by
    rw [← cos_two_mul]
    congr 1
    ring
  have s : sin (φ t) = 2 * sin (φ t / 2) * cos (φ t / 2) := by
    rw [← sin_two_mul]
    congr 1
    ring
  -- the tangential equation is `2 cos(φ/2) (s'' + g sin(φ/2)) = 0`
  have key : 2 * r * cos (φ t / 2) * deriv (deriv φ) t - r * sin (φ t / 2) * deriv φ t ^ 2
      + g * sin (φ t / 2) = 0 := by
    have e := h.tangential t
    rw [hxx, hyy] at e
    have : (2 * r * cos (φ t / 2)) * (2 * r * cos (φ t / 2) * deriv (deriv φ) t
        - r * sin (φ t / 2) * deriv φ t ^ 2 + g * sin (φ t / 2)) = 0 := by
      have p := sin_sq_add_cos_sq (φ t)
      have q : r ^ 2 * (2 + 2 * cos (φ t)) * deriv (deriv φ) t
          - r ^ 2 * sin (φ t) * deriv φ t ^ 2 + g * r * sin (φ t) = 0 := by
        linear_combination e - r ^ 2 * deriv (deriv φ) t * p
      rw [c, s] at q
      linear_combination q
    exact (mul_eq_zero.1 this).resolve_left
      (mul_ne_zero (mul_ne_zero two_ne_zero hr) hc.ne')
  constructor
  · refine ((((h1 t).div_const 2).sin).const_mul (4 * r)).congr_deriv ?_
    ring
  · refine (((((h1 t).div_const 2).cos).const_mul (2 * r)).mul (h2 t)).congr_deriv ?_
    rw [cycloidArc]
    field_simp
    linear_combination key

/-- **Isochrony** (Huygens): the arc length of a bead on the cycloid is a harmonic oscillation with
`ω² = g/(4r)`, whatever the amplitude is. -/
theorem IsCycloidMotion.arc_eq (h : IsCycloidMotion r g φ) (hr : 0 < r) (hg : 0 < g) (t : ℝ) :
    cycloidArc r (φ t) = cycloidArc r (φ 0) * cos (√(g / (4 * r)) * t)
      + 2 * r * cos (φ 0 / 2) * deriv φ 0 * (sin (√(g / (4 * r)) * t) / √(g / (4 * r))) := by
  have hμ : 0 < g / (4 * r) := by positivity
  have := eq_cosMode_add_sinMode (μ := g / (4 * r))
    (fun t => (h.arc_hasDerivAt hr.ne' t).1) (fun t => (h.arc_hasDerivAt hr.ne' t).2) t
  rwa [cosMode_of_pos hμ, sinMode_of_pos hμ] at this

/-- Released at rest, the bead returns after `4π√(r/g)`, the same time for every amplitude. -/
theorem IsCycloidMotion.periodic_arc (h : IsCycloidMotion r g φ) (hr : 0 < r) (hg : 0 < g) :
    Function.Periodic (fun t => cycloidArc r (φ t)) (4 * π * √(r / g)) := fun t => by
  have hω : √(g / (4 * r)) * (4 * π * √(r / g)) = 2 * π := by
    have e : √(g / (4 * r)) * √(r / g) = 1 / 2 := by
      rw [← sqrt_mul (by positivity),
        show g / (4 * r) * (r / g) = (1 / 2) ^ 2 by field_simp; ring, sqrt_sq (by norm_num)]
    linear_combination 4 * π * e
  dsimp only
  rw [h.arc_eq hr hg (t + _), h.arc_eq hr hg t, mul_add, hω, cos_add_two_pi, sin_add_two_pi]

/-- **Motions of every amplitude exist**: `φ = 2 arcsin (sin(φ₀/2) cos ωt)`. -/
theorem isCycloidMotion_released (r g : ℝ) (hr : 0 < r) (hg : 0 < g) {φ₀ : ℝ}
    (hφ : φ₀ ∈ Ioo (-π) π) :
    IsCycloidMotion r g
      (fun t => 2 * arcsin (sin (φ₀ / 2) * cos (√(g / (4 * r)) * t))) := by
  set ω := √(g / (4 * r)) with hω
  set k := sin (φ₀ / 2) with hk
  have hk1 : |k| < 1 := by
    have hc : 0 < cos (φ₀ / 2) :=
      cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
    rw [← sq_lt_one_iff_abs_lt_one, hk, sin_sq]
    linarith [pow_pos hc 2]
  have hb : ∀ t, |k * cos (ω * t)| < 1 := fun t => by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans_lt hk1
  set φ : ℝ → ℝ := fun t => 2 * arcsin (k * cos (ω * t)) with hφd
  have hC : ContDiff ℝ 2 φ := by
    refine contDiff_const.mul (contDiff_iff_contDiffAt.2 fun t => ?_)
    have h := abs_lt.1 (hb t)
    have hi : ContDiffAt ℝ 2 (fun t => k * cos (ω * t)) t := by fun_prop
    exact ContDiffAt.comp (g := arcsin) t (contDiffAt_arcsin h.1.ne' h.2.ne) hi
  have hmem : ∀ t, φ t ∈ Ioo (-π) π := fun t => by
    have h := abs_lt.1 (hb t)
    have h1 := neg_pi_div_two_lt_arcsin.2 h.1
    have h2 := arcsin_lt_pi_div_two.2 h.2
    exact ⟨by simp only [hφd]; linarith, by simp only [hφd]; linarith⟩
  have hs : ∀ t, sin (φ t / 2) = k * cos (ω * t) := fun t => by
    have h := abs_lt.1 (hb t)
    simp only [hφd]
    rw [mul_div_cancel_left₀ _ two_ne_zero, sin_arcsin h.1.le h.2.le]
  refine ⟨hC, hmem, fun t => ?_⟩
  -- differentiate `sin(φ/2) = k cos ωt` twice
  have h1 : ∀ t, HasDerivAt φ (deriv φ t) t := fun t =>
    (hC.differentiable two_ne_zero t).hasDerivAt
  have h2 : ∀ t, HasDerivAt (deriv φ) (deriv (deriv φ) t) t := fun t =>
    ((contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) φ by
      rw [one_add_one_eq_two]; exact hC)).2.2.differentiable one_ne_zero t).hasDerivAt
  have d1 : ∀ t, cos (φ t / 2) * (deriv φ t / 2) = -(k * ω * sin (ω * t)) := fun t => by
    have a := ((h1 t).div_const 2).sin
    have b : HasDerivAt (fun s => k * cos (ω * s)) (-(k * ω * sin (ω * t))) t := by
      refine ((((hasDerivAt_id' t).const_mul ω).cos).const_mul k).congr_deriv ?_
      ring
    exact a.unique (b.congr_of_eventuallyEq (Filter.Eventually.of_forall hs))
  have d2 : -sin (φ t / 2) * (deriv φ t / 2) * (deriv φ t / 2)
      + cos (φ t / 2) * (deriv (deriv φ) t / 2) = -(k * ω ^ 2 * cos (ω * t)) := by
    have a := (((h1 t).div_const 2).cos).mul ((h2 t).div_const 2)
    have b : HasDerivAt (fun s => -(k * ω * sin (ω * s))) (-(k * ω ^ 2 * cos (ω * t))) t := by
      refine ((((hasDerivAt_id' t).const_mul ω).sin).const_mul (k * ω)).fun_neg.congr_deriv ?_
      ring
    exact a.unique (b.congr_of_eventuallyEq (Filter.Eventually.of_forall d1))
  have hx : deriv (fun s => (cycloidPoint r (φ s)).1)
      = fun s => r * (deriv φ s + cos (φ s) * deriv φ s) := funext fun s =>
    (((h1 s).add (h1 s).sin).const_mul r).deriv
  have hy : deriv (fun s => (cycloidPoint r (φ s)).2)
      = fun s => r * (sin (φ s) * deriv φ s) := funext fun s => by
    have := ((h1 s).cos.const_sub 1).const_mul r
    rw [show -(-sin (φ s) * deriv φ s) = sin (φ s) * deriv φ s by ring] at this
    exact this.deriv
  have hxx : deriv (deriv fun s => (cycloidPoint r (φ s)).1) t
      = r * (deriv (deriv φ) t + (-sin (φ t) * deriv φ t * deriv φ t
        + cos (φ t) * deriv (deriv φ) t)) := by
    rw [hx]
    exact (((h2 t).add ((h1 t).cos.mul (h2 t))).const_mul r).deriv
  have hyy : deriv (deriv fun s => (cycloidPoint r (φ s)).2) t
      = r * (cos (φ t) * deriv φ t * deriv φ t + sin (φ t) * deriv (deriv φ) t) := by
    rw [hy]
    exact (((h1 t).sin.mul (h2 t)).const_mul r).deriv
  have c : cos (φ t) = 2 * cos (φ t / 2) ^ 2 - 1 := by
    rw [← cos_two_mul]
    congr 1
    ring
  have s : sin (φ t) = 2 * sin (φ t / 2) * cos (φ t / 2) := by
    rw [← sin_two_mul]
    congr 1
    ring
  have hg' : g = 4 * r * ω ^ 2 := by
    rw [hω, sq_sqrt (by positivity : 0 ≤ g / (4 * r))]
    field_simp
  have p := sin_sq_add_cos_sq (φ t)
  have key : 2 * r * cos (φ t / 2) * deriv (deriv φ) t - r * sin (φ t / 2) * deriv φ t ^ 2
      + g * sin (φ t / 2) = 0 := by
    rw [hg', hs t]
    have d2' := d2
    rw [hs t] at d2'
    linear_combination (4 * r) * d2'
  have q : r ^ 2 * (2 + 2 * cos (φ t)) * deriv (deriv φ) t
      - r ^ 2 * sin (φ t) * deriv φ t ^ 2 + g * r * sin (φ t) = 0 := by
    rw [c, s]
    linear_combination (2 * r * cos (φ t / 2)) * key
  rw [hxx, hyy]
  linear_combination q + r ^ 2 * deriv (deriv φ) t * p

end PhysicsMath.ClassicalMechanics.Pendulum
