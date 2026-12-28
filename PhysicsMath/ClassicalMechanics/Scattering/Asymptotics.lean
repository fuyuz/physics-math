module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import PhysicsMath.ClassicalMechanics.Scattering.Unbound

/-!
# Asymptotic velocities, the impact vector and the scattering angle

A particle of mass `m` in the potential `-k/‖x‖`, `k ≠ 0` (potential energy `κ/‖x‖` with `κ = -k`,
repulsive for `k < 0`, attractive for `k > 0`), with positive energy `E` and nonzero angular
momentum. Long before and long after the encounter the velocity tends to vectors `v₋` and `v₊`
of the same length `√(2E/m)`, and the distance to the centre tends to infinity. The component of
the position perpendicular to `v₋` tends, as `t → -∞`, to the **impact vector** `b`; the angular
momentum is `ℓ = m ‖v₋‖ ‖b‖`.

The particle does **not** approach a uniform motion `b + v₋ (t - t₀)`: the component of the
position along `v₋` differs from `‖v₋‖ (t - t₀)` by a term of the size `(|κ|/(2E)) log |t|`,
because the force falls off only like `1/r²`. Only the perpendicular component and the velocity
have limits.

For every `v₋ ≠ 0` and every `b ≠ 0` perpendicular to `v₋` there is a motion with these data,
unique up to a shift of time, and
`v₊/‖v₊‖ = ((‖b‖² - c²) n + σ 2 c b)/(‖b‖² + c²)` with `c = |κ|/(2E)`, `n = v₋/‖v₋‖` and
`σ = sign κ`: an inverse stereographic projection. The **scattering angle** `θ` between `v₋` and
`v₊` satisfies `tan(θ/2) = |κ|/(2 E ‖b‖)`.

## Physical assumptions
- The principle of stationary action, `IsStationary` (from `Lagrangian/Postulates.lean`).

The system itself is an input: a particle of mass `m` in the potential `-k/‖x‖` with a fixed
centre. No screening of the charge by electrons, no quantum mechanics (which happens to give the
same cross-section for a pure Coulomb potential), no recoil of the centre (see
`Scattering/TwoBody.lean`), no radiation, no relativity.

## Main results
- `tendsto_hyperbolicVelocity_atBot`, `tendsto_perp_hyperbolicPosition_atBot`: asymptotic data
- `exists_isStationary_incoming`, `eq_shift_of_incoming`: the motion with given `v₋` and `b`
- `tendsto_deriv_atTop_of_incoming`: the outgoing velocity
- `angle_outDirection`, `tan_half_angle`: the scattering angle
- `exists_incoming_of_energy_pos`: every unbound motion has asymptotic data
- `tendsto_log_deviation`, `tendsto_abs_deviation_atTop`: the logarithmic deviation from uniform
  motion

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §18, §19
- E. Rutherford, *The scattering of α and β particles by matter and the structure of the atom*,
  Phil. Mag. 21, 669 (1911)
-/

@[expose] public section

open Real Set Filter
open scoped InnerProductSpace Topology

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

/-! ### The motion with given incoming velocity and impact vector -/

variable {m k : ℝ} {v b : E}

/-- `c = |κ|/(2E)` for the incoming velocity `v`, where `E = m‖v‖²/2`. -/
noncomputable def halfAxis (m k : ℝ) (v : E) : ℝ := |k| / (m * ‖v‖ ^ 2)

/-- The eccentricity of the orbit with the data `v`, `b`. -/
noncomputable def incomingEcc (m k : ℝ) (v b : E) : ℝ := √(1 + (‖b‖ / halfAxis m k v) ^ 2)

/-- The direction of the point nearest to the centre for the data `v`, `b`. -/
noncomputable def incomingP (m k : ℝ) (v b : E) : E :=
  (incomingEcc m k v b)⁻¹ •
    ((-potentialSign k) • ‖v‖⁻¹ • v + (‖b‖ / halfAxis m k v) • ‖b‖⁻¹ • b)

/-- The second direction of the plane of the orbit for the data `v`, `b`. -/
noncomputable def incomingQ (m k : ℝ) (v b : E) : E :=
  (incomingEcc m k v b)⁻¹ •
    ((‖b‖ / halfAxis m k v) • ‖v‖⁻¹ • v + potentialSign k • ‖b‖⁻¹ • b)

/-- The motion with the incoming velocity `v` and the impact vector `b`, at the point nearest to
the centre at the time `0`. -/
noncomputable def incomingPath (m k : ℝ) (v b : E) : ℝ → E :=
  hyperbolicPosition (halfAxis m k v) (incomingEcc m k v b) (potentialSign k)
    (‖v‖ / halfAxis m k v) 0 (incomingP m k v b) (incomingQ m k v b)

omit [InnerProductSpace ℝ E] in
theorem halfAxis_pos (hm : 0 < m) (hk : k ≠ 0) (hv : v ≠ 0) : 0 < halfAxis m k v :=
  div_pos (abs_pos.2 hk) (mul_pos hm (pow_pos (norm_pos_iff.2 hv) 2))

theorem potentialSign_sq (k : ℝ) : potentialSign k ^ 2 = 1 := by
  rcases potentialSign_eq k with h | h <;> rw [h] <;> norm_num

private theorem incoming_aux (hm : 0 < m) (hk : k ≠ 0) (hv : v ≠ 0) (hb : b ≠ 0)
    (hvb : ⟪v, b⟫_ℝ = 0) :
    IsHyperbolaData (halfAxis m k v) (incomingEcc m k v b) (potentialSign k)
        (‖v‖ / halfAxis m k v) (incomingP m k v b) (incomingQ m k v b)
      ∧ √(incomingEcc m k v b ^ 2 - 1) = ‖b‖ / halfAxis m k v := by
  set c := halfAxis m k v with hc
  set σ := potentialSign k with hσ
  set β := ‖b‖ / c with hβ
  set e := incomingEcc m k v b with he
  have hc0 : 0 < c := halfAxis_pos hm hk hv
  have hσ2 : σ ^ 2 = 1 := potentialSign_sq k
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 hb
  have hβ0 : 0 < β := div_pos hb0 hc0
  have he2 : e ^ 2 = 1 + β ^ 2 := by
    rw [he, incomingEcc, ← hc, ← hβ, sq_sqrt (by positivity)]
  have he0 : 0 < e := by
    rw [he, incomingEcc, ← hc, ← hβ]
    exact sqrt_pos.2 (by positivity)
  have he1 : 1 < e := by
    have : 1 ^ 2 < e ^ 2 := by
      rw [he2]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 he0.le this
  have hsq : √(e ^ 2 - 1) = β := by
    rw [he2, add_sub_cancel_left, sqrt_sq hβ0.le]
  set n := ‖v‖⁻¹ • v with hn
  set ν := ‖b‖⁻¹ • b with hν
  have hn1 : ‖n‖ = 1 := norm_smul_inv_norm hv
  have hν1 : ‖ν‖ = 1 := norm_smul_inv_norm hb
  have hnν : ⟪n, ν⟫_ℝ = 0 := by
    rw [hn, hν, real_inner_smul_left, real_inner_smul_right, hvb, mul_zero, mul_zero]
  have hcomb : ∀ p q r s : ℝ, ⟪p • n + q • ν, r • n + s • ν⟫_ℝ = p * r + q * s := by
    intro p q r s
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hn1, hν1, hnν, real_inner_comm n ν]
    ring
  have hP : incomingP m k v b = e⁻¹ • ((-σ) • n + β • ν) := rfl
  have hQ : incomingQ m k v b = e⁻¹ • (β • n + σ • ν) := rfl
  have hinner : ∀ p q r s : ℝ, ⟪e⁻¹ • (p • n + q • ν), e⁻¹ • (r • n + s • ν)⟫_ℝ
      = (p * r + q * s) / e ^ 2 := by
    intro p q r s
    rw [real_inner_smul_left, real_inner_smul_right, hcomb]
    field_simp
  have hone : ∀ w : E, ⟪w, w⟫_ℝ = 1 → ‖w‖ = 1 := fun w hw => by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, hw, one_pow]
  refine ⟨⟨hc0, he1, potentialSign_eq k, div_pos hv0 hc0, ?_, ?_, ?_⟩, hsq⟩
  · refine hone _ ?_
    rw [hP, hinner, div_eq_one_iff_eq (pow_ne_zero 2 he0.ne'), he2]
    linear_combination hσ2
  · refine hone _ ?_
    rw [hQ, hinner, div_eq_one_iff_eq (pow_ne_zero 2 he0.ne'), he2]
    linear_combination hσ2
  · rw [hP, hQ, hinner]
    ring

/-- The data of the motion with the incoming velocity `v` and the impact vector `b` are those of a
hyperbola. -/
theorem isHyperbolaData_incoming (hm : 0 < m) (hk : k ≠ 0) (hv : v ≠ 0) (hb : b ≠ 0)
    (hvb : ⟪v, b⟫_ℝ = 0) :
    IsHyperbolaData (halfAxis m k v) (incomingEcc m k v b) (potentialSign k)
      (‖v‖ / halfAxis m k v) (incomingP m k v b) (incomingQ m k v b) :=
  (incoming_aux hm hk hv hb hvb).1

omit [InnerProductSpace ℝ E] in
/-- `ω² a³ = -σ k/m` for these data. -/
theorem third_law_incoming (hm : 0 < m) (hk : k ≠ 0) (hv : v ≠ 0) :
    (‖v‖ / halfAxis m k v) ^ 2 * halfAxis m k v ^ 3 = -potentialSign k * k / m := by
  have hc := (halfAxis_pos hm hk hv).ne'
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hm' := hm.ne'
  have h : (‖v‖ / halfAxis m k v) ^ 2 * halfAxis m k v ^ 3 = ‖v‖ ^ 2 * halfAxis m k v := by
    field_simp
  rw [h, neg_potentialSign_mul, halfAxis]
  field_simp

/-- The three asymptotic vectors of the hyperbola with these data: the incoming velocity is `v`,
the impact vector is `b` and the outgoing velocity is `‖v‖` times the outgoing direction. -/
private theorem asymptotes_incoming (hm : 0 < m) (hk : k ≠ 0) (hv : v ≠ 0) (hb : b ≠ 0)
    (hvb : ⟪v, b⟫_ℝ = 0) :
    let a := halfAxis m k v
    let e := incomingEcc m k v b
    let σ := potentialSign k
    let ω := ‖v‖ / halfAxis m k v
    let P := incomingP m k v b
    let Q := incomingQ m k v b
    (a * ω / e) • ((-σ) • P + √(e ^ 2 - 1) • Q) = v
      ∧ (a * √(e ^ 2 - 1) / e) • (√(e ^ 2 - 1) • P + σ • Q) = b
      ∧ (a * ω / e) • (σ • P + √(e ^ 2 - 1) • Q)
        = ‖v‖ • outDirection (‖v‖⁻¹ • v) a σ b := by
  intro a e σ ω P Q
  obtain ⟨hdata, hsq⟩ := incoming_aux hm hk hv hb hvb
  have he0 := hdata.e_ne_zero
  have hc0 : 0 < a := halfAxis_pos hm hk hv
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hb0 : ‖b‖ ≠ 0 := norm_ne_zero_iff.2 hb
  have hσ2 : σ ^ 2 = 1 := potentialSign_sq k
  have haω : a * ω = ‖v‖ := mul_div_cancel₀ _ hc0.ne'
  have hsq' : √(e ^ 2 - 1) = ‖b‖ / a := hsq
  have he2 : e ^ 2 = 1 + (‖b‖ / a) ^ 2 := by
    change √(1 + (‖b‖ / a) ^ 2) ^ 2 = _
    exact sq_sqrt (by positivity)
  have hP : P = e⁻¹ • ((-σ) • ‖v‖⁻¹ • v + (‖b‖ / a) • ‖b‖⁻¹ • b) := rfl
  have hQ : Q = e⁻¹ • ((‖b‖ / a) • ‖v‖⁻¹ • v + σ • ‖b‖⁻¹ • b) := rfl
  have hB : ‖b‖ ^ 2 + a ^ 2 = a ^ 2 * e ^ 2 := by
    rw [he2]
    field_simp
    ring
  have ha' := hc0.ne'
  rw [haω, hsq', hP, hQ]
  refine ⟨?_, ?_, ?_⟩
  · match_scalars
    · field_simp
      rw [he2]
      field_simp
      linear_combination a ^ 2 * hσ2
    · field_simp
      ring
  · match_scalars
    · field_simp
      ring
    · field_simp
      rw [he2]
      field_simp
      linear_combination a ^ 2 * hσ2
  · rw [outDirection, hB]
    match_scalars
    · field_simp
      linear_combination (-(a ^ 2 * e⁻¹ ^ 2)) * hσ2
    · field_simp
      ring

/-- The motion with given data has these data and the outgoing velocity of the formula. -/
theorem hasIncomingData_incomingPath (hm : 0 < m) (hk : k ≠ 0) (hv : v ≠ 0) (hb : b ≠ 0)
    (hvb : ⟪v, b⟫_ℝ = 0) :
    HasIncomingData (incomingPath m k v b) v b
      ∧ Tendsto (deriv (incomingPath m k v b)) atTop
        (𝓝 (‖v‖ • outDirection (‖v‖⁻¹ • v) (halfAxis m k v) (potentialSign k) b)) := by
  have hdata := isHyperbolaData_incoming hm hk hv hb hvb
  obtain ⟨h1, h2, h3⟩ := asymptotes_incoming hm hk hv hb hvb
  have hd : deriv (incomingPath m k v b) = hyperbolicVelocity (halfAxis m k v)
      (incomingEcc m k v b) (potentialSign k) (‖v‖ / halfAxis m k v) 0 (incomingP m k v b)
      (incomingQ m k v b) :=
    funext fun t => (hdata.hasDerivAt_hyperbolicPosition t).deriv
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hd]
    have h := hdata.tendsto_hyperbolicVelocity_atBot 0
    rwa [h1] at h
  · have h := hdata.tendsto_perp_hyperbolicPosition_atBot 0
    rwa [h1, h2] at h
  · rw [hd]
    have h := hdata.tendsto_hyperbolicVelocity_atTop 0
    rwa [h3] at h

variable [CompleteSpace E] {hm : 0 < m} {x : ℝ → E}

/-- **Existence**: for every incoming velocity `v ≠ 0` and every impact vector `b ≠ 0`
perpendicular to it there is a motion with these data. -/
theorem exists_isStationary_incoming (hk : k ≠ 0) (hv : v ≠ 0) (hb : b ≠ 0)
    (hvb : ⟪v, b⟫_ℝ = 0) :
    IsStationary (keplerLagrangian E m k hm) (incomingPath m k v b)
      ∧ HasIncomingData (incomingPath m k v b) v b :=
  ⟨isStationary_hyperbolicPosition (isHyperbolaData_incoming hm hk hv hb hvb) 0
      (third_law_incoming hm hk hv), (hasIncomingData_incomingPath hm hk hv hb hvb).1⟩

/-- A motion with the incoming velocity `v ≠ 0` goes to infinity as `t → -∞`, in the direction
`-v`. -/
private theorem tendsto_inner_atBot (hx : IsStationary (keplerLagrangian E m k hm) x)
    (hv : v ≠ 0) (h : Tendsto (deriv x) atBot (𝓝 v)) :
    Tendsto (fun t => ⟪x t, v⟫_ℝ) atBot atBot := by
  have hd : ∀ t, HasDerivAt x (deriv x t) t := fun t =>
    (newton_kepler (isStationary_iff_isStationaryOn_univ.1 hx) (mem_univ t)).2.1
  have hf : ∀ t, HasDerivAt (fun t => ⟪x t, v⟫_ℝ) ⟪deriv x t, v⟫_ℝ t := fun t => by
    simpa using (hd t).inner ℝ (hasDerivAt_const t v)
  have hv2 : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv) 2
  have hlim : Tendsto (fun t => ⟪deriv x t, v⟫_ℝ) atBot (𝓝 (‖v‖ ^ 2)) := by
    rw [← real_inner_self_eq_norm_sq]
    exact h.inner tendsto_const_nhds
  obtain ⟨T, hT⟩ := eventually_atBot.1 (hlim.eventually (eventually_ge_nhds (half_lt_self hv2)))
  have hbound : ∀ t ≤ T, ⟪x t, v⟫_ℝ ≤ ‖v‖ ^ 2 / 2 * t + (⟪x T, v⟫_ℝ - ‖v‖ ^ 2 / 2 * T) := by
    intro t ht
    have h1 := (convex_Iic T).mul_sub_le_image_sub_of_le_deriv
      (f := fun t => ⟪x t, v⟫_ℝ) (C := ‖v‖ ^ 2 / 2)
      (fun s _ => (hf s).continuousAt.continuousWithinAt)
      (fun s _ => (hf s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hf s).deriv]
        rw [interior_Iic] at hs
        exact hT s hs.le) t ht T self_mem_Iic ht
    linarith
  refine tendsto_atBot_mono' _ (eventually_atBot.2 ⟨T, hbound⟩) ?_
  exact tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atBot (half_pos hv2))

theorem tendsto_norm_atBot_of_incoming (hx : IsStationary (keplerLagrangian E m k hm) x)
    (hv : v ≠ 0) (h : Tendsto (deriv x) atBot (𝓝 v)) :
    Tendsto (fun t => ‖x t‖) atBot atTop := by
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h1 := (tendsto_neg_atBot_atTop.comp (tendsto_inner_atBot hx hv h)).atTop_div_const hv0
  refine tendsto_atTop_mono (fun t => ?_) h1
  rw [Function.comp_apply, div_le_iff₀ hv0]
  exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)

/-- The energy of a motion with the incoming velocity `v ≠ 0` is `m‖v‖²/2`. -/
theorem energy_of_incoming (hx : IsStationary (keplerLagrangian E m k hm) x) (hv : v ≠ 0)
    (h : Tendsto (deriv x) atBot (𝓝 v)) (t : ℝ) :
    energy m k (x t) (deriv x t) = m / 2 * ‖v‖ ^ 2 := by
  have hx' := isStationary_iff_isStationaryOn_univ.1 hx
  have h1 : Tendsto (fun s => energy m k (x s) (deriv x s)) atBot (𝓝 (m / 2 * ‖v‖ ^ 2 - 0)) :=
    ((h.norm.pow 2).const_mul (m / 2)).sub
      (tendsto_const_nhds.div_atTop (tendsto_norm_atBot_of_incoming hx hv h))
  rw [sub_zero] at h1
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun s => ?_) h1
  exact energy_eq hx' isPreconnected_univ (mem_univ t) (mem_univ s)

/-- A motion with the incoming velocity `v ≠ 0` and an impact vector `b ≠ 0` has a nonzero angular
momentum. -/
theorem angularMomentumNorm_ne_zero_of_incoming (hm0 : 0 < m)
    (hx : IsStationary (keplerLagrangian E m k hm) x) (hv : v ≠ 0) (hb : b ≠ 0)
    (h : HasIncomingData x v b) (t₁ : ℝ) :
    angularMomentumNorm m (x t₁) (deriv x t₁) ≠ 0 := by
  intro h0
  have hx' := isStationary_iff_isStationaryOn_univ.1 hx
  have hD0 : arealSq (x t₁) (deriv x t₁) = 0 := by
    rw [angularMomentumNorm, mul_eq_zero, sqrt_eq_zero (arealSq_nonneg _ _)] at h0
    exact h0.resolve_left hm0.ne'
  have hr : ∀ t, ‖x t‖ ≠ 0 := fun t => norm_ne_zero_iff.2 (newton_kepler hx' (mem_univ t)).1
  -- the velocity is parallel to the position
  have hpar : ∀ t, ‖x t‖ ^ 2 • deriv x t = ⟪x t, deriv x t⟫_ℝ • x t := by
    intro t
    have hDt : arealSq (x t) (deriv x t) = 0 := by
      rw [arealSq_eq isCentral_kepler hx' isPreconnected_univ (mem_univ t) (mem_univ t₁), hD0]
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
    have : ⟪‖x t‖ ^ 2 • deriv x t - ⟪x t, deriv x t⟫_ℝ • x t,
        ‖x t‖ ^ 2 • deriv x t - ⟪x t, deriv x t⟫_ℝ • x t⟫_ℝ
        = ‖x t‖ ^ 2 * arealSq (x t) (deriv x t) := by
      simp only [arealSq, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm (x t) (deriv x t)]
      ring
    rw [this, hDt, mul_zero]
  have hv' : ∀ t, deriv x t = (⟪x t, deriv x t⟫_ℝ / ‖x t‖ ^ 2) • x t := fun t => by
    rw [div_eq_inv_mul, mul_smul, ← hpar t, inv_smul_smul₀ (pow_ne_zero 2 (hr t))]
  -- so the direction of the position is constant
  have hdir : ∀ t, HasDerivAt (fun r => ‖x r‖⁻¹ • x r) 0 t := by
    intro t
    have hd := (newton_kepler hx' (mem_univ t)).2.1
    have hnorm : HasDerivAt (fun r => ‖x r‖) (⟪x t, deriv x t⟫_ℝ / ‖x t‖) t := by
      have h := hd.norm_sq.sqrt (pow_ne_zero 2 (hr t))
      simp only [sqrt_sq (norm_nonneg _)] at h
      exact h.congr_deriv (by field_simp)
    refine ((hnorm.fun_inv (hr t)).fun_smul hd).congr_deriv ?_
    conv_lhs => arg 1; arg 2; rw [hv' t]
    rw [smul_smul, ← add_smul]
    convert zero_smul ℝ (x t) using 2
    have := hr t
    field_simp
    ring
  set d := ‖x t₁‖⁻¹ • x t₁ with hd
  have hxd : ∀ t, x t = ‖x t‖ • d := by
    intro t
    have h1 : ‖x t‖⁻¹ • x t = d :=
      eq_of_hasDerivAt_zero (f := fun r => ‖x r‖⁻¹ • x r) isOpen_univ isPreconnected_univ
        (fun s _ => hdir s) (mem_univ t) (mem_univ t₁)
    rw [← h1, smul_inv_smul₀ (hr t)]
  have hmem : v ∈ Submodule.span ℝ {d} := by
    refine (Submodule.isClosed_of_finiteDimensional _).mem_of_tendsto h.tendsto_velocity
      (Eventually.of_forall fun t => ?_)
    rw [hv' t]
    conv => arg 2; arg 2; rw [hxd t]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hv (by rw [← hc, zero_smul])
  have hperp : ∀ t, perp v (x t) = 0 := by
    intro t
    have hdv : d = c⁻¹ • v := by rw [← hc, inv_smul_smul₀ hc0]
    have h1 : x t = (‖x t‖ / c) • v := by
      rw [div_eq_mul_inv, mul_smul, ← hdv]
      exact hxd t
    rw [h1, perp_smul_self]
  refine hb (tendsto_nhds_unique h.tendsto_perp ?_)
  exact tendsto_const_nhds.congr fun t => (hperp t).symm

/-- **Uniqueness up to a shift of time**: every motion with the incoming velocity `v ≠ 0` and the
impact vector `b ≠ 0` is `incomingPath m k v b` shifted in time. -/
theorem eq_shift_of_incoming (hm0 : 0 < m) (hk : k ≠ 0) (hv : v ≠ 0) (hb : b ≠ 0)
    (hx : IsStationary (keplerLagrangian E m k hm) x) (h : HasIncomingData x v b) :
    ∃ τ : ℝ, ∀ t, x t = incomingPath m k v b (t - τ) := by
  have hx' := isStationary_iff_isStationaryOn_univ.1 hx
  have hE := energy_of_incoming hx hv h.tendsto_velocity 0
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hEpos : 0 < energy m k (x 0) (deriv x 0) := by
    rw [hE]
    positivity
  have hℓ := angularMomentumNorm_ne_zero_of_incoming hm0 hx hv hb h 0
  obtain ⟨e, ω, t₀, P, Q, hdata, h3, heq⟩ := exists_eqOn_hyperbolicPosition hk hx'
    isPreconnected_univ (mem_univ 0) hEpos hℓ
  have ha : |k| / (2 * energy m k (x 0) (deriv x 0)) = halfAxis m k v := by
    rw [hE, halfAxis]
    congr 1
    ring
  rw [ha] at hdata h3 heq
  set c := halfAxis m k v with hc
  set σ := potentialSign k with hσ
  have hc0 : 0 < c := halfAxis_pos hm0 hk hv
  have hxeq : x = hyperbolicPosition c e σ ω t₀ P Q := funext fun t => heq (mem_univ t)
  have hω : ω = ‖v‖ / c := by
    have h4 := h3.trans (third_law_incoming hm0 hk hv).symm
    rw [← hc] at h4
    have h5 := mul_right_cancel₀ (pow_ne_zero 3 hc0.ne') h4
    exact (sq_eq_sq₀ hdata.ω_pos.le (div_pos hv0 hc0).le).1 h5
  have he0 := hdata.e_ne_zero
  have haω : c * ω / e ≠ 0 := div_ne_zero (mul_pos hc0 hdata.ω_pos).ne' he0
  have hderiv : deriv x = hyperbolicVelocity c e σ ω t₀ P Q := by
    rw [hxeq]
    exact funext fun t => (hdata.hasDerivAt_hyperbolicPosition t).deriv
  have h1 : (c * ω / e) • ((-σ) • P + √(e ^ 2 - 1) • Q) = v :=
    tendsto_nhds_unique (hdata.tendsto_hyperbolicVelocity_atBot t₀) (hderiv ▸ h.tendsto_velocity)
  have h2 : (c * √(e ^ 2 - 1) / e) • (√(e ^ 2 - 1) • P + σ • Q) = b := by
    refine tendsto_nhds_unique (hdata.tendsto_perp_hyperbolicPosition_atBot t₀) ?_
    have := h.tendsto_perp
    rw [hxeq] at this
    rwa [h1]
  have hσ2 := hdata.sigma_sq
  set β := √(e ^ 2 - 1) with hβ
  have hβ2 : β ^ 2 = e ^ 2 - 1 := hdata.sq_sqrt_sq_sub_one
  have hβ0 : 0 < β := hdata.sqrt_sq_sub_one_pos
  have hcω : c * ω = ‖v‖ := by
    rw [hω, mul_div_cancel₀ _ hc0.ne']
  have hnb : ‖b‖ = c * β := by
    have h4 : ‖b‖ ^ 2 = (c * β) ^ 2 := by
      rw [← h2, ← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
        hdata.inner_comb]
      field_simp
      linear_combination hβ2 + hσ2
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_pos hc0 hβ0).le).1 h4
  have hβb : ‖b‖ / c = β := by
    rw [hnb, mul_div_cancel_left₀ _ hc0.ne']
  have hee : incomingEcc m k v b = e := by
    rw [incomingEcc, ← hc, hβb, hβ2, add_sub_cancel, sqrt_sq (zero_le_one.trans hdata.one_lt_e.le)]
  have hn : ‖v‖⁻¹ • v = e⁻¹ • ((-σ) • P + β • Q) := by
    conv_lhs => arg 2; rw [← h1]
    rw [smul_smul]
    congr 1
    rw [hcω]
    field_simp
  have hν : ‖b‖⁻¹ • b = e⁻¹ • (β • P + σ • Q) := by
    conv_lhs => arg 2; rw [← h2]
    rw [smul_smul, hnb]
    congr 1
    have := hc0.ne'
    have := hβ0.ne'
    field_simp
  have he2 : e ^ 2 = 1 + β ^ 2 := by linear_combination -hβ2
  have hP : incomingP m k v b = P := by
    rw [incomingP, ← hc, ← hσ, hee, hβb, hn, hν]
    match_scalars
    · field_simp
      linear_combination hσ2 - he2
    · field_simp
      ring
  have hQ : incomingQ m k v b = Q := by
    rw [incomingQ, ← hc, ← hσ, hee, hβb, hn, hν]
    match_scalars
    · field_simp
      ring
    · field_simp
      linear_combination hσ2 - he2
  refine ⟨t₀, fun t => ?_⟩
  rw [incomingPath, ← hc, ← hσ, hee, hP, hQ, ← hω, hxeq]
  simp only [hyperbolicPosition, sub_zero]

/-- **The outgoing velocity** of every motion with the incoming velocity `v` and the impact vector
`b`: `‖v‖` times the inverse stereographic projection of `b`. -/
theorem tendsto_deriv_atTop_of_incoming (hm0 : 0 < m) (hk : k ≠ 0) (hv : v ≠ 0) (hb : b ≠ 0)
    (hvb : ⟪v, b⟫_ℝ = 0) (hx : IsStationary (keplerLagrangian E m k hm) x)
    (h : HasIncomingData x v b) :
    Tendsto (deriv x) atTop
      (𝓝 (‖v‖ • outDirection (‖v‖⁻¹ • v) (halfAxis m k v) (potentialSign k) b)) := by
  obtain ⟨τ, hτ⟩ := eq_shift_of_incoming hm0 hk hv hb hx h
  have hxeq : x = fun t => incomingPath m k v b (t - τ) := funext hτ
  have hd : deriv x = fun t => deriv (incomingPath m k v b) (t - τ) := by
    rw [hxeq]
    exact funext fun t => deriv_comp_sub_const (f := incomingPath m k v b) τ t
  rw [hd]
  exact (hasIncomingData_incomingPath hm0 hk hv hb hvb).2.comp
    (tendsto_atTop_add_const_right _ (-τ) tendsto_id)

/-- The distance to the centre tends to infinity after the encounter. -/
theorem tendsto_norm_atTop_of_incoming (hm0 : 0 < m) (hk : k ≠ 0) (hv : v ≠ 0) (hb : b ≠ 0)
    (hvb : ⟪v, b⟫_ℝ = 0) (hx : IsStationary (keplerLagrangian E m k hm) x)
    (h : HasIncomingData x v b) : Tendsto (fun t => ‖x t‖) atTop atTop := by
  obtain ⟨τ, hτ⟩ := eq_shift_of_incoming hm0 hk hv hb hx h
  have h1 := (isHyperbolaData_incoming hm0 hk hv hb hvb).tendsto_norm_atTop 0
  exact (h1.comp (tendsto_atTop_add_const_right _ (-τ) tendsto_id)).congr fun t => by
    rw [hτ t]
    rfl

/-- The angular momentum of a motion with the data `v`, `b` is `m ‖v‖ ‖b‖`. -/
theorem angularMomentumNorm_of_incoming (hm0 : 0 < m) (hk : k ≠ 0) (hv : v ≠ 0) (hb : b ≠ 0)
    (hvb : ⟪v, b⟫_ℝ = 0) (hx : IsStationary (keplerLagrangian E m k hm) x)
    (h : HasIncomingData x v b) (t : ℝ) :
    angularMomentumNorm m (x t) (deriv x t) = m * ‖v‖ * ‖b‖ := by
  obtain ⟨τ, hτ⟩ := eq_shift_of_incoming hm0 hk hv hb hx h
  have hdata := isHyperbolaData_incoming hm0 hk hv hb hvb
  have hxeq : x = fun t => incomingPath m k v b (t - τ) := funext hτ
  have hd : deriv x t = deriv (incomingPath m k v b) (t - τ) := by
    rw [hxeq]
    exact deriv_comp_sub_const (f := incomingPath m k v b) τ t
  have hc := (halfAxis_pos hm0 hk hv).ne'
  rw [hd, hτ t, incomingPath, (hdata.hasDerivAt_hyperbolicPosition _).deriv,
    angularMomentumNorm_hyperbolicMotion hdata, (incoming_aux hm0 hk hv hb hvb).2,
    mul_div_cancel₀ _ hc, mul_div_cancel₀ _ hc, mul_assoc]

/-- **Every unbound motion has asymptotic data**: a motion with positive energy `E` and nonzero
angular momentum has an incoming velocity `v` with `‖v‖ = √(2E/m)` and an impact vector
`b ≠ 0` perpendicular to it. -/
theorem exists_incoming_of_energy_pos (hm0 : 0 < m) (hk : k ≠ 0)
    (hx : IsStationary (keplerLagrangian E m k hm) x) {t₁ : ℝ}
    (hE : 0 < energy m k (x t₁) (deriv x t₁))
    (hℓ : angularMomentumNorm m (x t₁) (deriv x t₁) ≠ 0) :
    ∃ v b : E, v ≠ 0 ∧ b ≠ 0 ∧ ⟪v, b⟫_ℝ = 0 ∧ HasIncomingData x v b
      ∧ ‖v‖ = √(2 * energy m k (x t₁) (deriv x t₁) / m) := by
  have hx' := isStationary_iff_isStationaryOn_univ.1 hx
  obtain ⟨e, ω, t₀, P, Q, hdata, h3, heq⟩ := exists_eqOn_hyperbolicPosition hk hx'
    isPreconnected_univ (mem_univ t₁) hE hℓ
  set c := |k| / (2 * energy m k (x t₁) (deriv x t₁)) with hc
  set σ := potentialSign k with hσ
  have hxeq : x = hyperbolicPosition c e σ ω t₀ P Q := funext fun t => heq (mem_univ t)
  clear_value c σ
  have he0 := hdata.e_ne_zero
  have haω : 0 < c * ω := mul_pos hdata.a_pos hdata.ω_pos
  have hderiv : deriv x = hyperbolicVelocity c e σ ω t₀ P Q := by
    rw [hxeq]
    exact funext fun t => (hdata.hasDerivAt_hyperbolicPosition t).deriv
  set v := (c * ω / e) • ((-σ) • P + √(e ^ 2 - 1) • Q) with hv
  set b := (c * √(e ^ 2 - 1) / e) • (√(e ^ 2 - 1) • P + σ • Q) with hb
  have hnv : ‖v‖ = c * ω := by
    rw [hv, hdata.norm_asymptote _ (by rw [neg_sq, hdata.sigma_sq]), abs_of_pos haω]
  have hbin : HasIncomingData x v b := by
    refine ⟨hderiv ▸ hdata.tendsto_hyperbolicVelocity_atBot t₀, ?_⟩
    have := hdata.tendsto_perp_hyperbolicPosition_atBot t₀
    rwa [← hxeq] at this
  have hβ := hdata.sqrt_sq_sub_one_pos
  have hβ2 := hdata.sq_sqrt_sq_sub_one
  have hnb : ‖b‖ ^ 2 = (c * √(e ^ 2 - 1)) ^ 2 := by
    rw [hb, ← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
      hdata.inner_comb]
    field_simp
    linear_combination (c ^ 2) * hβ2 + (c ^ 2) * hdata.sigma_sq
  have hb0 : b ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero] at hnb
    exact (pow_pos (mul_pos hdata.a_pos hβ) 2).ne hnb
  have hv0 : v ≠ 0 := norm_pos_iff.1 (hnv ▸ haω)
  have hvb : ⟪v, b⟫_ℝ = 0 := by
    rw [hv, hb, real_inner_smul_left, real_inner_smul_right, hdata.inner_comb]
    ring
  refine ⟨v, b, hv0, hb0, hvb, hbin, ?_⟩
  have h1 := energy_of_incoming hx hv0 hbin.tendsto_velocity t₁
  have h2 : 2 * energy m k (x t₁) (deriv x t₁) / m = ‖v‖ ^ 2 := by
    rw [h1]
    have := hm0.ne'
    field_simp
  rw [h2, sqrt_sq (norm_nonneg _)]

end PhysicsMath.ClassicalMechanics.Scattering
