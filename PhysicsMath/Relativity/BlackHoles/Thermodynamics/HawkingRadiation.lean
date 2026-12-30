module

public import PhysicsMath.QuantumFieldTheory.ParticleCreation.MirrorSpectrum
public import PhysicsMath.Relativity.BlackHoles.Horizons.FreeFall
public import PhysicsMath.Relativity.BlackHoles.Thermodynamics.Temperature

/-!
# The Hawking temperature from the radiation of a collapse

A body falls freely into a Schwarzschild black hole. Light that leaves it radially outwards at the
proper time `τ` reaches a distant observer at the retarded time `u(τ) = v(τ) - 2 r_*(r(τ))`, and
`u → ∞` as the body approaches the horizon at `τ₀`. With the surface gravity `κ = 1/(2 r_s)` the
function `e^(-κu(τ))` extends differentiably across `τ₀`, with a nonzero derivative. So any
quantity `g` that is differentiable along the worldline — such as the advanced time at which the
ray entered the collapsing body before it passed through its centre — depends on the retarded
time, at late times, as `g(τ₀) - A e^(-κu)`. That is the trajectory of the mirror of
`MirrorSpectrum.lean`, whose spectrum is Planck's at the temperature `ħ c κ/(2π)`, the Hawking
temperature of `Temperature.lean`.

## Physical assumptions
Inputs, none of which is proved here:
- the background is the given Schwarzschild metric, the radiation does not act on it;
- the field is treated as two-dimensional: only the radial motion, no scattering by the curvature
  outside the horizon (no greybody factor);
- the ray from past infinity through the interior of the body is differentiable as a function of
  the proper time `τ` at which it leaves the surface, with a positive derivative: this is the
  function `g`;
- the field has no incoming particles;
- for the spectrum the exponential relation, which is proved here for late times, is taken at all
  times: that only the late times matter for the spectrum is not proved.

Lengths: `τ` is `c` times the proper time and `u`, `v` are `c` times times; `ω` is a wave number.

## Main definitions
- `fallRetardedTime`, `horizonCoordinate`

## Main results
- `exp_neg_surfaceGravity_mul_fallRetardedTime`, `hasDerivAt_horizonCoordinate_horizonTime`
- `tendsto_fallRetardedTime`
- `tendsto_ray_sub_div_exp`: the exponential relation at late times
- `norm_sq_mirrorBeta_hawking`, `mirrorFlux_hawking`

## Not covered
The scattering of the radiation by the potential of the black hole, the evaporation (in
`Evaporation.lean` with the temperature as input), and the state of a quantum field on a complete
collapsing spacetime.

## References
- S. W. Hawking, *Black hole explosions?*, Nature 248, 30 (1974)
- S. W. Hawking, *Particle creation by black holes*, Commun. Math. Phys. 43, 199 (1975)
- P. C. W. Davies, S. A. Fulling, *Radiation from moving mirrors and from black holes*,
  Proc. R. Soc. Lond. A 356, 237 (1977)
-/

@[expose] public section

open Filter Set PhysicsMath.QuantumFieldTheory.ParticleCreation
open scoped Topology

namespace PhysicsMath.Relativity.BlackHoles

/-- The retarded time `u = v - 2 r_*(r)` of the outgoing light that leaves the falling body at
the proper time `τ`; it has its meaning outside the horizon. -/
noncomputable def fallRetardedTime (rs r₀ v₀ τ : ℝ) : ℝ :=
  fallAdvancedTime rs r₀ v₀ τ - 2 * tortoise rs (fallRadius rs r₀ τ)

/-- `e^(-v/(2 r_s) + r/r_s) (r/r_s - 1)` along the worldline: it is `e^(-u/(2 r_s))` outside, and
it is defined also at the horizon and inside. -/
noncomputable def horizonCoordinate (rs r₀ v₀ τ : ℝ) : ℝ :=
  Real.exp (-(fallAdvancedTime rs r₀ v₀ τ / (2 * rs)) + fallRadius rs r₀ τ / rs)
    * (fallRadius rs r₀ τ / rs - 1)

variable {rs r₀ v₀ τ : ℝ}

/-- Before `τ₀` the body is outside the horizon. -/
theorem rs_lt_fallRadius (hrs : 0 < rs) (hτ : τ < horizonTime rs r₀) :
    rs < fallRadius rs r₀ τ := by
  have hs := Real.sqrt_pos.2 hrs
  have hbase : r₀ * √r₀ - 3 / 2 * √rs * horizonTime rs r₀ = rs * √rs := by
    rw [horizonTime]
    field_simp
    ring
  have h := fallRadius_horizonTime (r₀ := r₀) hrs
  rw [fallRadius, hbase] at h
  calc rs = (rs * √rs) ^ (2 / 3 : ℝ) := h.symm
    _ < fallRadius rs r₀ τ := by
      refine Real.rpow_lt_rpow (mul_nonneg hrs.le hs.le) ?_ (by norm_num)
      rw [← hbase]
      exact sub_lt_sub_left (mul_lt_mul_of_pos_left hτ (mul_pos (by norm_num) hs)) _

/-- Outside the horizon `e^(-κu)` is `horizonCoordinate`. -/
theorem exp_neg_surfaceGravity_mul_fallRetardedTime (hrs : 0 < rs) (hτ : τ < horizonTime rs r₀) :
    Real.exp (-(surfaceGravity rs 0 * fallRetardedTime rs r₀ v₀ τ))
      = horizonCoordinate rs r₀ v₀ τ := by
  have hr := rs_lt_fallRadius hrs hτ
  have h1 : 0 < fallRadius rs r₀ τ / rs - 1 := sub_pos.2 ((one_lt_div hrs).2 hr)
  have e : -(surfaceGravity rs 0 * fallRetardedTime rs r₀ v₀ τ)
      = -(fallAdvancedTime rs r₀ v₀ τ / (2 * rs)) + fallRadius rs r₀ τ / rs
        + Real.log (fallRadius rs r₀ τ / rs - 1) := by
    rw [surfaceGravity, fallRetardedTime, tortoise]
    have := hrs.ne'
    field_simp
    ring
  rw [e, Real.exp_add, Real.exp_log h1, horizonCoordinate]

private theorem hasDerivAt_fall (hrs : 0 < rs) (hτ : τ < singularityTime rs r₀) :
    HasDerivAt (fallAdvancedTime rs r₀ v₀) (fallVelocity rs r₀ τ 0) τ ∧
      HasDerivAt (fallRadius rs r₀) (fallVelocity rs r₀ τ 1) τ := by
  have h := hasDerivAt_pi.1
    (isFutureCausalEddingtonOn_fallCurve (r₀ := r₀) (v₀ := v₀) hrs (Subset.refl _) τ hτ).2.1
  exact ⟨h 0, h 1⟩

/-- `horizonCoordinate` is differentiable until the body reaches the singularity. -/
theorem differentiableAt_horizonCoordinate (hrs : 0 < rs) (hτ : τ < singularityTime rs r₀) :
    DifferentiableAt ℝ (horizonCoordinate rs r₀ v₀) τ := by
  obtain ⟨hv, hr⟩ := hasDerivAt_fall (v₀ := v₀) hrs hτ
  exact (((hv.div_const (2 * rs)).fun_neg.add (hr.div_const rs)).exp.mul
    ((hr.div_const rs).sub_const 1)).differentiableAt

theorem horizonCoordinate_horizonTime (hrs : 0 < rs) :
    horizonCoordinate rs r₀ v₀ (horizonTime rs r₀) = 0 := by
  rw [horizonCoordinate, fallRadius_horizonTime hrs, div_self hrs.ne', sub_self, mul_zero]

/-- **The derivative at the horizon** is `-e^(1 - v(τ₀)/(2 r_s))/r_s`, which is not zero. -/
theorem hasDerivAt_horizonCoordinate_horizonTime (hrs : 0 < rs) :
    HasDerivAt (horizonCoordinate rs r₀ v₀)
      (-(Real.exp (1 - fallAdvancedTime rs r₀ v₀ (horizonTime rs r₀) / (2 * rs)) / rs))
      (horizonTime rs r₀) := by
  obtain ⟨hv, hr⟩ := hasDerivAt_fall (v₀ := v₀) hrs (horizonTime_lt_singularityTime
    (r₀ := r₀) hrs)
  have h1 : fallVelocity rs r₀ (horizonTime rs r₀) 1 = -1 := by
    simp [fallVelocity, fallRadius_horizonTime hrs, hrs.ne']
  rw [h1] at hr
  refine (((hv.div_const (2 * rs)).fun_neg.add (hr.div_const rs)).exp.mul
    ((hr.div_const rs).sub_const 1)).congr_deriv ?_
  simp only [Pi.add_apply]
  rw [fallRadius_horizonTime hrs, div_self hrs.ne', sub_self, mul_zero, zero_add,
    add_comm (-(_ / (2 * rs))), ← sub_eq_add_neg]
  ring

/-- **For the distant observer the horizon is never reached**: `u → ∞`. -/
theorem tendsto_fallRetardedTime (hrs : 0 < rs) :
    Tendsto (fallRetardedTime rs r₀ v₀) (𝓝[<] horizonTime rs r₀) atTop := by
  have hF : Tendsto (horizonCoordinate rs r₀ v₀) (𝓝[<] horizonTime rs r₀) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (hasDerivAt_horizonCoordinate_horizonTime (r₀ := r₀) (v₀ := v₀)
        hrs).continuousAt.tendsto
      rw [horizonCoordinate_horizonTime hrs] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      rw [mem_Ioi, ← exp_neg_surfaceGravity_mul_fallRetardedTime hrs hτ]
      exact Real.exp_pos _
  have h := (Real.tendsto_log_nhdsGT_zero.comp hF).const_mul_atBot_of_neg
    (show -(2 * rs) < 0 by linarith)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  rw [Function.comp_apply, ← exp_neg_surfaceGravity_mul_fallRetardedTime hrs hτ, Real.log_exp,
    surfaceGravity]
  have := hrs.ne'
  field_simp
  ring

/-- **The exponential relation at late times**: for every `g` that is differentiable at `τ₀`,
`(g(τ) - g(τ₀))/e^(-κu(τ))` tends to the finite limit `-g'(τ₀) r_s e^(v(τ₀)/(2 r_s) - 1)`.
So `g = g(τ₀) - A e^(-κu) (1 + o(1))` with `A > 0` if `g'(τ₀) > 0`. -/
theorem tendsto_ray_sub_div_exp (hrs : 0 < rs) {g : ℝ → ℝ} {a : ℝ}
    (hg : HasDerivAt g a (horizonTime rs r₀)) :
    Tendsto (fun τ => (g τ - g (horizonTime rs r₀))
        / Real.exp (-(surfaceGravity rs 0 * fallRetardedTime rs r₀ v₀ τ)))
      (𝓝[<] horizonTime rs r₀)
      (𝓝 (-(a * rs * Real.exp (fallAdvancedTime rs r₀ v₀ (horizonTime rs r₀) / (2 * rs)
        - 1)))) := by
  set τ₀ := horizonTime rs r₀ with hτ₀
  have hF := hasDerivAt_horizonCoordinate_horizonTime (r₀ := r₀) (v₀ := v₀) hrs
  rw [← hτ₀] at hF
  have hne : -(Real.exp (1 - fallAdvancedTime rs r₀ v₀ τ₀ / (2 * rs)) / rs) ≠ 0 :=
    neg_ne_zero.2 (div_ne_zero (Real.exp_ne_zero _) hrs.ne')
  have hle : 𝓝[<] τ₀ ≤ 𝓝[≠] τ₀ := nhdsWithin_mono _ fun x (hx : x < τ₀) => hx.ne
  have h := ((hasDerivAt_iff_tendsto_slope.1 hg).mono_left hle).div
    ((hasDerivAt_iff_tendsto_slope.1 hF).mono_left hle) hne
  have e : a / -(Real.exp (1 - fallAdvancedTime rs r₀ v₀ τ₀ / (2 * rs)) / rs)
      = -(a * rs * Real.exp (fallAdvancedTime rs r₀ v₀ τ₀ / (2 * rs) - 1)) := by
    rw [div_neg, div_div_eq_mul_div, div_eq_mul_inv, ← Real.exp_neg, neg_sub]
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ < τ₀)
  have h0 : τ - τ₀ ≠ 0 := sub_ne_zero.2 hτ.ne
  rw [Pi.div_apply, slope_def_field, slope_def_field, hτ₀, horizonCoordinate_horizonTime hrs,
    sub_zero, ← hτ₀, exp_neg_surfaceGravity_mul_fallRetardedTime hrs hτ,
    div_div_div_cancel_right₀ h0]

private theorem surfaceGravity_schwarzschild_pos (hrs : 0 < rs) : 0 < surfaceGravity rs 0 := by
  rw [surfaceGravity, sub_zero]
  positivity

/-- **The Hawking spectrum**: for the exponential relation with the surface gravity of the black
hole, `|β_(ωω')|² = (1/(2πκω')) / (e^(ħcω/T_H) - 1)` with the Hawking temperature `T_H`. -/
theorem norm_sq_mirrorBeta_hawking (hrs : 0 < rs) {ħ c A ω ω' : ℝ} (hħ : ħ ≠ 0) (hc : c ≠ 0)
    (hA : 0 < A) (hω : 0 < ω) (hω' : 0 < ω') (v₁ : ℝ) :
    ‖mirrorBeta (surfaceGravity rs 0) A v₁ ω ω'‖ ^ 2
      = (2 * Real.pi * surfaceGravity rs 0 * ω')⁻¹
        * (Real.exp (ħ * c * ω / hawkingTemperature ħ c (surfaceGravity rs 0)) - 1)⁻¹ := by
  have hκ := surfaceGravity_schwarzschild_pos hrs
  have e : ħ * c * ω / hawkingTemperature ħ c (surfaceGravity rs 0)
      = ω / (surfaceGravity rs 0 / (2 * Real.pi)) := by
    rw [hawkingTemperature]
    have := hκ.ne'
    field_simp
  rw [norm_sq_mirrorBeta hκ hA hω hω', e]

/-- The energy flux of that trajectory is `κ²/(48π) = 1/(192 π r_s²)`. -/
theorem mirrorFlux_hawking (hrs : 0 < rs) {A : ℝ} (hA : A ≠ 0) (v₁ u : ℝ) :
    mirrorFlux (exponentialTrajectory (surfaceGravity rs 0) A v₁) u
      = 1 / (192 * Real.pi * rs ^ 2) := by
  rw [mirrorFlux_exponential (surfaceGravity_schwarzschild_pos hrs).ne' hA, surfaceGravity]
  have := hrs.ne'
  field_simp
  ring

end PhysicsMath.Relativity.BlackHoles
