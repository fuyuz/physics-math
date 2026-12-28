module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import PhysicsMath.ClassicalMechanics.Scattering.Unbound

/-!
# The asymptotes of the hyperbolic motion

The limits of the velocity and of the component of the position perpendicular to it, for the
explicit hyperbolic motion in the potential `-k/‖x‖`. They are used in `Asymptotics.lean`.

## Physical assumptions
None: these are statements about the explicit solution of `HyperbolicMotion.lean`.

## Main definitions
- `perp v x`: the component of `x` perpendicular to `v`
- `HasIncomingData x v b`: incoming velocity `v` and impact vector `b`
- `outDirection n c σ b`: the direction after the encounter

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §18, §19
-/

@[expose] public section

open Real Set Filter
open scoped InnerProductSpace Topology

open PhysicsMath.Mathematics

namespace PhysicsMath.ClassicalMechanics.Scattering

open Newtonian Lagrangian Kepler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The component of `x` perpendicular to `v`. -/
noncomputable def perp (v x : E) : E := x - (⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v

/-- A multiple of `v` has no component perpendicular to `v`. -/
theorem perp_smul_self (v : E) (r : ℝ) : perp v (r • v) = 0 := by
  by_cases hv : v = 0
  · simp [perp, hv]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  rw [perp, real_inner_smul_right, real_inner_self_eq_norm_sq,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 hn), sub_self]

/-- `perp v x` is perpendicular to `v`. -/
theorem inner_perp (v x : E) : ⟪v, perp v x⟫_ℝ = 0 := by
  by_cases hv : v = 0
  · simp [hv]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  rw [perp, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- The path `x` has the **incoming velocity** `v` and the **impact vector** `b`: as `t → -∞` the
velocity tends to `v` and the component of the position perpendicular to `v` tends to `b`. -/
structure HasIncomingData (x : ℝ → E) (v b : E) : Prop where
  /-- The incoming velocity. -/
  tendsto_velocity : Tendsto (deriv x) atBot (𝓝 v)
  /-- The impact vector. -/
  tendsto_perp : Tendsto (fun t => perp v (x t)) atBot (𝓝 b)

/-- The **outgoing direction**: the inverse stereographic projection
`((‖b‖² - c²) n + 2 σ c b)/(‖b‖² + c²)` of the impact vector `b`, with `n` the incoming direction,
`c = |κ|/(2E)` and `σ` the sign of the potential. -/
noncomputable def outDirection (n : E) (c σ : ℝ) (b : E) : E :=
  (‖b‖ ^ 2 + c ^ 2)⁻¹ • ((‖b‖ ^ 2 - c ^ 2) • n + (2 * σ * c) • b)

/-- The outgoing direction is a unit vector. -/
theorem norm_outDirection {n b : E} {c σ : ℝ} (hn : ‖n‖ = 1) (hnb : ⟪n, b⟫_ℝ = 0) (hc : c ≠ 0)
    (hσ : σ ^ 2 = 1) : ‖outDirection n c σ b‖ = 1 := by
  have hpos : 0 < ‖b‖ ^ 2 + c ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
  have h : ‖(‖b‖ ^ 2 - c ^ 2) • n + (2 * σ * c) • b‖ ^ 2 = (‖b‖ ^ 2 + c ^ 2) ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hnb, norm_smul, norm_smul,
      hn, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    linear_combination (4 * c ^ 2 * ‖b‖ ^ 2) * hσ
  rw [sq_eq_sq₀ (norm_nonneg _) hpos.le] at h
  rw [outDirection, norm_smul, h, norm_inv, Real.norm_eq_abs, abs_of_pos hpos,
    inv_mul_cancel₀ hpos.ne']

/-- `⟪n, w⟫ = (‖b‖² - c²)/(‖b‖² + c²)` for the outgoing direction `w`. -/
theorem inner_outDirection {n b : E} {c σ : ℝ} (hn : ‖n‖ = 1) (hnb : ⟪n, b⟫_ℝ = 0) :
    ⟪n, outDirection n c σ b⟫_ℝ = (‖b‖ ^ 2 - c ^ 2) / (‖b‖ ^ 2 + c ^ 2) := by
  rw [outDirection, real_inner_smul_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hn, hnb, div_eq_inv_mul]
  ring

/-- **The scattering angle** is `2 arctan(c/‖b‖)`. -/
theorem angle_outDirection {n b : E} {c σ : ℝ} (hn : ‖n‖ = 1) (hnb : ⟪n, b⟫_ℝ = 0) (hc : 0 < c)
    (hσ : σ ^ 2 = 1) (hb : b ≠ 0) :
    InnerProductGeometry.angle n (outDirection n c σ b) = 2 * arctan (c / ‖b‖) := by
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 hb
  have hy : 0 < c / ‖b‖ := div_pos hc hb0
  have h0 : 0 ≤ 2 * arctan (c / ‖b‖) := by
    have := arctan_nonneg.2 hy.le
    linarith
  have hπ : 2 * arctan (c / ‖b‖) ≤ π := by
    have := arctan_lt_pi_div_two (c / ‖b‖)
    linarith
  have hcos : cos (2 * arctan (c / ‖b‖)) = (‖b‖ ^ 2 - c ^ 2) / (‖b‖ ^ 2 + c ^ 2) := by
    have hd : ‖b‖ ^ 2 + c ^ 2 ≠ 0 := by positivity
    rw [cos_two_mul, cos_sq_arctan]
    field_simp
    ring
  rw [InnerProductGeometry.angle, inner_outDirection hn hnb,
    norm_outDirection hn hnb hc.ne' hσ, hn, one_mul, div_one, ← hcos, arccos_cos h0 hπ]

/-- **The scattering angle** `θ` satisfies `tan(θ/2) = c/‖b‖`, with `c = |κ|/(2E)`. -/
theorem tan_half_angle {n b : E} {c σ : ℝ} (hn : ‖n‖ = 1) (hnb : ⟪n, b⟫_ℝ = 0) (hc : 0 < c)
    (hσ : σ ^ 2 = 1) (hb : b ≠ 0) :
    tan (InnerProductGeometry.angle n (outDirection n c σ b) / 2) = c / ‖b‖ := by
  rw [angle_outDirection hn hnb hc hσ hb, mul_div_cancel_left₀ _ two_ne_zero, tan_arctan]

/-! ### The asymptotes of the hyperbolic motion -/

variable {a e σ ω t₀ : ℝ} {P Q : E}

namespace IsHyperbolaData

variable (h : IsHyperbolaData a e σ ω P Q)
include h

theorem e_ne_zero : e ≠ 0 := (zero_lt_one.trans h.one_lt_e).ne'

/-- The hyperbolic anomaly tends to `-∞` with the time. -/
theorem tendsto_anomaly_atBot (t₀ : ℝ) :
    Tendsto (fun t => hyperbolicAnomaly e σ (ω * (t - t₀))) atBot atBot :=
  (tendsto_hyperbolicAnomaly_atBot h.one_lt_e h.abs_sigma_le).comp
    ((tendsto_atBot_add_const_right _ (-t₀) tendsto_id).const_mul_atBot h.ω_pos)

theorem tendsto_anomaly_atTop (t₀ : ℝ) :
    Tendsto (fun t => hyperbolicAnomaly e σ (ω * (t - t₀))) atTop atTop :=
  (tendsto_hyperbolicAnomaly_atTop h.one_lt_e h.abs_sigma_le).comp
    ((tendsto_atTop_add_const_right _ (-t₀) tendsto_id).const_mul_atTop h.ω_pos)

/-- The velocity in terms of `tanh u` and `1/cosh u`. -/
theorem hyperbolicVelocity_eq (t : ℝ) :
    hyperbolicVelocity a e σ ω t₀ P Q t
      = (a * ω / (e + σ * (cosh (hyperbolicAnomaly e σ (ω * (t - t₀))))⁻¹)) •
        ((σ * tanh (hyperbolicAnomaly e σ (ω * (t - t₀)))) • P + √(e ^ 2 - 1) • Q) := by
  have hD := (h.denom_pos (hyperbolicAnomaly e σ (ω * (t - t₀)))).ne'
  rw [hyperbolicVelocity]
  set u := hyperbolicAnomaly e σ (ω * (t - t₀))
  have hc := (cosh_pos u).ne'
  have hD' : e + σ * (cosh u)⁻¹ ≠ 0 := by
    have : e + σ * (cosh u)⁻¹ = (e * cosh u + σ) / cosh u := by field_simp
    rw [this]
    exact div_ne_zero hD hc
  rw [tanh_eq_sinh_div_cosh]
  match_scalars <;> field_simp

/-- The velocity tends to `(a ω/e)(σ s P + √(e²-1) Q)` where `tanh u → s`. -/
private theorem tendsto_velocity_aux {l : Filter ℝ} {s : ℝ}
    (ht : Tendsto (fun t => tanh (hyperbolicAnomaly e σ (ω * (t - t₀)))) l (𝓝 s))
    (hc : Tendsto (fun t => (cosh (hyperbolicAnomaly e σ (ω * (t - t₀))))⁻¹) l (𝓝 0)) :
    Tendsto (hyperbolicVelocity a e σ ω t₀ P Q) l
      (𝓝 ((a * ω / e) • ((σ * s) • P + √(e ^ 2 - 1) • Q))) := by
  have hf : Tendsto
      (fun t => a * ω / (e + σ * (cosh (hyperbolicAnomaly e σ (ω * (t - t₀))))⁻¹)) l
      (𝓝 (a * ω / e)) := by
    have hd := (hc.const_mul σ).const_add e
    rw [mul_zero, add_zero] at hd
    exact tendsto_const_nhds.div hd h.e_ne_zero
  exact (hf.smul (((ht.const_mul σ).smul_const P).add_const _)).congr fun t =>
    (h.hyperbolicVelocity_eq t).symm

/-- **The incoming velocity** `v₋ = (a ω/e)(-σ P + √(e²-1) Q)`. -/
theorem tendsto_hyperbolicVelocity_atBot (t₀ : ℝ) :
    Tendsto (hyperbolicVelocity a e σ ω t₀ P Q) atBot
      (𝓝 ((a * ω / e) • ((-σ) • P + √(e ^ 2 - 1) • Q))) := by
  have h' := h.tendsto_velocity_aux (t₀ := t₀)
    (tendsto_tanh_atBot.comp (h.tendsto_anomaly_atBot t₀))
    (tendsto_inv_cosh_atBot.comp (h.tendsto_anomaly_atBot t₀))
  rwa [mul_neg_one] at h'

/-- **The outgoing velocity** `v₊ = (a ω/e)(σ P + √(e²-1) Q)`. -/
theorem tendsto_hyperbolicVelocity_atTop (t₀ : ℝ) :
    Tendsto (hyperbolicVelocity a e σ ω t₀ P Q) atTop
      (𝓝 ((a * ω / e) • (σ • P + √(e ^ 2 - 1) • Q))) := by
  have h' := h.tendsto_velocity_aux (t₀ := t₀)
    (tendsto_tanh_atTop.comp (h.tendsto_anomaly_atTop t₀))
    (tendsto_inv_cosh_atTop.comp (h.tendsto_anomaly_atTop t₀))
  rwa [mul_one] at h'

/-- A vector `(c/e)(s P + √(e²-1) Q)` with `s² = 1` has the length `|c|`. -/
theorem norm_asymptote (c : ℝ) {s : ℝ} (hs : s ^ 2 = 1) :
    ‖(c / e) • (s • P + √(e ^ 2 - 1) • Q)‖ = |c| := by
  have he := h.e_ne_zero
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs, ← real_inner_self_eq_norm_sq,
    real_inner_smul_left, real_inner_smul_right, h.inner_comb]
  field_simp
  linear_combination (c ^ 2) * hs + (c ^ 2) * h.sq_sqrt_sq_sub_one

/-- The distance from the centre tends to infinity. -/
theorem tendsto_norm_hyperbolicPosition {l : Filter ℝ}
    (hc : Tendsto (fun t => cosh (hyperbolicAnomaly e σ (ω * (t - t₀)))) l atTop) :
    Tendsto (fun t => ‖hyperbolicPosition a e σ ω t₀ P Q t‖) l atTop := by
  have h1 := tendsto_atTop_add_const_right _ σ (hc.const_mul_atTop (zero_lt_one.trans h.one_lt_e))
  exact (h1.const_mul_atTop h.a_pos).congr fun t => (h.norm_hyperbolicPosition t).symm

theorem tendsto_norm_atTop (t₀ : ℝ) :
    Tendsto (fun t => ‖hyperbolicPosition a e σ ω t₀ P Q t‖) atTop atTop :=
  h.tendsto_norm_hyperbolicPosition (tendsto_cosh_atTop.comp (h.tendsto_anomaly_atTop t₀))

theorem tendsto_norm_atBot (t₀ : ℝ) :
    Tendsto (fun t => ‖hyperbolicPosition a e σ ω t₀ P Q t‖) atBot atTop := by
  refine h.tendsto_norm_hyperbolicPosition ?_
  have h1 := tendsto_cosh_atTop.comp (tendsto_neg_atBot_atTop.comp (h.tendsto_anomaly_atBot t₀))
  simpa only [Function.comp_def, cosh_neg] using h1

/-- The component of the position perpendicular to the incoming velocity. -/
theorem perp_hyperbolicPosition (t : ℝ) :
    perp ((a * ω / e) • ((-σ) • P + √(e ^ 2 - 1) • Q)) (hyperbolicPosition a e σ ω t₀ P Q t)
      = (a * √(e ^ 2 - 1) / e ^ 2 *
          (e + σ * exp (hyperbolicAnomaly e σ (ω * (t - t₀))))) •
        (√(e ^ 2 - 1) • P + σ • Q) := by
  have he := h.e_ne_zero
  have haω : a * ω ≠ 0 := (mul_pos h.a_pos h.ω_pos).ne'
  have hnorm : ‖(a * ω / e) • ((-σ) • P + √(e ^ 2 - 1) • Q)‖ ^ 2 = (a * ω) ^ 2 := by
    rw [h.norm_asymptote _ (by rw [neg_sq, h.sigma_sq]), sq_abs]
  rw [perp, hnorm, hyperbolicPosition, real_inner_smul_left, h.inner_comb, ← cosh_add_sinh]
  set u := hyperbolicAnomaly e σ (ω * (t - t₀))
  have hb := h.sq_sqrt_sq_sub_one
  have hs := h.sigma_sq
  set b := √(e ^ 2 - 1)
  have ha := h.a_pos.ne'
  have hω' := h.ω_pos.ne'
  match_scalars
  · field_simp
    linear_combination (-(e + σ * cosh u)) * hb - (e + σ * cosh u) * hs
  · field_simp
    linear_combination (-(b * sinh u)) * hb - (b * sinh u) * hs

/-- **The impact vector** `b = (a √(e²-1)/e)(√(e²-1) P + σ Q)`. -/
theorem tendsto_perp_hyperbolicPosition_atBot (t₀ : ℝ) :
    Tendsto (fun t => perp ((a * ω / e) • ((-σ) • P + √(e ^ 2 - 1) • Q))
        (hyperbolicPosition a e σ ω t₀ P Q t)) atBot
      (𝓝 ((a * √(e ^ 2 - 1) / e) • (√(e ^ 2 - 1) • P + σ • Q))) := by
  have he := h.e_ne_zero
  have hexp := tendsto_exp_atBot.comp (h.tendsto_anomaly_atBot t₀)
  have hf := (((hexp.const_mul σ).const_add e).const_mul (a * √(e ^ 2 - 1) / e ^ 2))
  have hlim : a * √(e ^ 2 - 1) / e ^ 2 * (e + σ * 0) = a * √(e ^ 2 - 1) / e := by
    field_simp
    ring
  rw [hlim] at hf
  exact (hf.smul_const _).congr fun t => (h.perp_hyperbolicPosition t).symm

/-- **The deviation from uniform motion is logarithmic**: with `n = v₋/‖v₋‖` and `u` the
hyperbolic anomaly, `⟪n, x⟫ - ‖v₋‖ (t - t₀) + σ a (1 + u) → 0` as `t → -∞`. -/
theorem tendsto_log_deviation (t₀ : ℝ) :
    Tendsto (fun t => ⟪e⁻¹ • ((-σ) • P + √(e ^ 2 - 1) • Q), hyperbolicPosition a e σ ω t₀ P Q t⟫_ℝ
        - a * ω * (t - t₀) + σ * a * (1 + hyperbolicAnomaly e σ (ω * (t - t₀)))) atBot (𝓝 0) := by
  have he := h.e_ne_zero
  have hexp := (tendsto_exp_atBot.comp (h.tendsto_anomaly_atBot t₀)).const_mul (-(a / e))
  rw [mul_zero] at hexp
  refine hexp.congr fun t => ?_
  have hk := hyperbolicAnomaly_kepler h.one_lt_e h.abs_sigma_le (ω * (t - t₀))
  set u := hyperbolicAnomaly e σ (ω * (t - t₀)) with hu
  rw [Function.comp_apply, ← hu, mul_assoc a ω, ← hk, hyperbolicPosition, ← hu,
    real_inner_smul_left, h.inner_comb, ← cosh_add_sinh]
  have hb := h.sq_sqrt_sq_sub_one
  have hs := h.sigma_sq
  set b := √(e ^ 2 - 1)
  field_simp
  linear_combination (-(a * sinh u)) * hb + (a * cosh u) * hs

/-- Hence the motion does not approach a uniform motion along the incoming asymptote:
`|⟪n, x⟫ - ‖v₋‖ (t - t₀)| → ∞`. -/
theorem tendsto_abs_deviation_atTop (t₀ : ℝ) :
    Tendsto (fun t => |⟪e⁻¹ • ((-σ) • P + √(e ^ 2 - 1) • Q), hyperbolicPosition a e σ ω t₀ P Q t⟫_ℝ
        - a * ω * (t - t₀)|) atBot atTop := by
  have h1 : Tendsto (fun t => -σ * a * (1 + hyperbolicAnomaly e σ (ω * (t - t₀)))) atBot
      (if σ = 1 then atTop else atBot) := by
    have hu := tendsto_atBot_add_const_left _ 1 (h.tendsto_anomaly_atBot t₀)
    rcases h.sign with hs | hs
    · rw [ite_eq_left hs]
      refine hu.const_mul_atBot_of_neg ?_
      rw [hs]
      linarith [h.a_pos]
    · rw [ite_eq_right (by rw [hs]; norm_num)]
      refine hu.const_mul_atBot ?_
      rw [hs]
      linarith [h.a_pos]
  have h2 : Tendsto (fun t => |-σ * a * (1 + hyperbolicAnomaly e σ (ω * (t - t₀)))|) atBot
      atTop := by
    split_ifs at h1 with hs
    · exact tendsto_abs_atTop_atTop.comp h1
    · exact tendsto_abs_atBot_atTop.comp h1
  have h0 := (h.tendsto_log_deviation t₀).abs
  refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_right_of_le' atBot (-1) h2
    ((h0.eventually (eventually_le_nhds (show |(0 : ℝ)| < 1 by norm_num))).mono
      fun t ht => neg_le_neg ht))
  have := abs_sub_abs_le_abs_sub (-σ * a * (1 + hyperbolicAnomaly e σ (ω * (t - t₀))))
    (⟪e⁻¹ • ((-σ) • P + √(e ^ 2 - 1) • Q), hyperbolicPosition a e σ ω t₀ P Q t⟫_ℝ
      - a * ω * (t - t₀))
  have e1 : -σ * a * (1 + hyperbolicAnomaly e σ (ω * (t - t₀)))
      - (⟪e⁻¹ • ((-σ) • P + √(e ^ 2 - 1) • Q), hyperbolicPosition a e σ ω t₀ P Q t⟫_ℝ
        - a * ω * (t - t₀))
      = -(⟪e⁻¹ • ((-σ) • P + √(e ^ 2 - 1) • Q), hyperbolicPosition a e σ ω t₀ P Q t⟫_ℝ
        - a * ω * (t - t₀) + σ * a * (1 + hyperbolicAnomaly e σ (ω * (t - t₀)))) := by ring
  rw [e1, abs_neg] at this
  linarith

end IsHyperbolaData

end PhysicsMath.ClassicalMechanics.Scattering
