module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhysicsMath.FluidDynamics.Shocks.Burgers
public import PhysicsMath.FluidDynamics.Shocks.RankineHugoniot
public import PhysicsMath.Mathematics.Tanhc

/-!
# The profile of a shock in Burgers' equation

`u = c - A tanh (A (x - ct)/(2ν))` is a travelling wave of Burgers' equation. It goes from
`u_l = c + A` to `u_r = c - A`, so its speed `c = (u_l + u_r)/2` is that of Rankine and Hugoniot.
As `ν → 0` it becomes the moving step. The energy that viscosity dissipates per unit time,
`ν ∫ (∂ₓu)² dx = (u_l - u_r)³/12`, does not depend on `ν`: a shock loses energy even in the limit
of vanishing viscosity.

## Physical assumptions
Burgers' equation (`Burgers.lean`).

## Main definitions
- `shockProfile ν c A`

## Main results
- `burgersAt_shockProfile`: it solves Burgers' equation
- `tendsto_shockProfile_atBot`, `tendsto_shockProfile_atTop`: its limits
- `tendsto_shockProfile_viscosity`: the limit `ν → 0` is the step
- `integralBalance_shockStep_profile`: the step solves the conservation law
- `dissipation_shockProfile`: **the dissipation is `(u_l - u_r)³/12` for every `ν > 0`**

## Not covered
That every bounded travelling wave has this form up to a shift, and the stability of the profile.

## References
- J. M. Burgers, *A mathematical model illustrating the theory of turbulence*, Adv. Appl. Mech.
  **1**, 171 (1948)
- E. Hopf, *The partial differential equation uₜ + uuₓ = μuₓₓ*, Commun. Pure Appl. Math. **3**,
  201 (1950)
-/

@[expose] public section

open Real Filter MeasureTheory PhysicsMath.Mathematics
open scoped Topology ContDiff

namespace PhysicsMath.FluidDynamics.Shocks

variable {ν c A t x : ℝ}

/-- The travelling wave `c - A tanh (A (x - ct)/(2ν))`, from `c + A` on the left to `c - A` on the
right. -/
noncomputable def shockProfile (ν c A t x : ℝ) : ℝ :=
  c - A * tanh (A * (x - c * t) / (2 * ν))

theorem contDiff_shockProfile {n : ℕ∞ω} : ContDiff ℝ n ↿(shockProfile ν c A) := by
  have htanh : ContDiff ℝ n tanh := by
    have : tanh = fun s => sinh s / cosh s := funext tanh_eq_sinh_div_cosh
    rw [this]
    exact contDiff_sinh.div contDiff_cosh fun s => (cosh_pos s).ne'
  exact contDiff_const.sub (contDiff_const.mul (htanh.comp
    ((contDiff_const.mul (contDiff_snd.sub (contDiff_const.mul contDiff_fst))).div_const _)))

private theorem hasDerivAt_tanh_one_sub_sq (s : ℝ) : HasDerivAt tanh (1 - tanh s ^ 2) s := by
  refine (hasDerivAt_tanh s).congr_deriv ?_
  have h := (cosh_pos s).ne'
  rw [tanh_eq_sinh_div_cosh]
  field_simp
  linear_combination -cosh_sq_sub_sinh_sq s

/-- The argument of the hyperbolic tangent. -/
private noncomputable def phase (ν c A t x : ℝ) : ℝ := A * (x - c * t) / (2 * ν)

private theorem hasDerivAt_phase_space :
    HasDerivAt (phase ν c A t) (A / (2 * ν)) x := by
  refine ((((hasDerivAt_id x).sub_const (c * t)).const_mul A).div_const (2 * ν)).congr_deriv ?_
  rw [mul_one]

private theorem hasDerivAt_phase_time :
    HasDerivAt (fun s => phase ν c A s x) (-(A * c) / (2 * ν)) t := by
  refine (((((hasDerivAt_id t).const_mul c).const_sub x).const_mul A).div_const
    (2 * ν)).congr_deriv ?_
  ring

private theorem deriv_shockProfile_space (s y : ℝ) :
    HasDerivAt (shockProfile ν c A s)
      (-(A * ((1 - tanh (phase ν c A s y) ^ 2) * (A / (2 * ν))))) y :=
  (((hasDerivAt_tanh_one_sub_sq _).comp y hasDerivAt_phase_space).const_mul A).const_sub c

/-- **The travelling wave solves Burgers' equation.** -/
theorem burgersAt_shockProfile (hν : ν ≠ 0) (c A t x : ℝ) :
    BurgersAt ν 0 (shockProfile ν c A) t x := by
  have htime : HasDerivAt (fun s => shockProfile ν c A s x)
      (-(A * ((1 - tanh (phase ν c A t x) ^ 2) * (-(A * c) / (2 * ν))))) t :=
    (((hasDerivAt_tanh_one_sub_sq _).comp t hasDerivAt_phase_time).const_mul A).const_sub c
  have hfirst : deriv (shockProfile ν c A t)
      = fun y => -(A * ((1 - tanh (phase ν c A t y) ^ 2) * (A / (2 * ν)))) :=
    funext fun y => (deriv_shockProfile_space t y).deriv
  have hsecond := (((((hasDerivAt_tanh_one_sub_sq _).comp x
    (hasDerivAt_phase_space (ν := ν) (c := c) (A := A) (t := t))).fun_pow 2).const_sub
    1).mul_const (A / (2 * ν))).const_mul A |>.fun_neg
  simp only [Function.comp_apply] at hsecond
  rw [BurgersAt, htime.deriv, hfirst, hsecond.deriv, Pi.zero_apply, Pi.zero_apply, add_zero]
  have hu : shockProfile ν c A t x = c - A * tanh (phase ν c A t x) := by
    rw [shockProfile, phase]
  rw [hu]
  norm_num
  field_simp
  ring

private theorem tendsto_phase_atTop (hν : 0 < ν) (hA : 0 < A) :
    Tendsto (phase ν c A t) atTop atTop :=
  ((tendsto_atTop_add_const_right _ (-(c * t)) tendsto_id).const_mul_atTop hA).atTop_div_const
    (by positivity)

private theorem tendsto_phase_atBot (hν : 0 < ν) (hA : 0 < A) :
    Tendsto (phase ν c A t) atBot atBot :=
  ((tendsto_atBot_add_const_right _ (-(c * t)) tendsto_id).const_mul_atBot hA).atBot_div_const
    (by positivity)

/-- Far to the right the velocity is `u_r = c - A`. -/
theorem tendsto_shockProfile_atTop (hν : 0 < ν) (hA : 0 < A) (c t : ℝ) :
    Tendsto (shockProfile ν c A t) atTop (𝓝 (c - A)) := by
  have h := ((tendsto_tanh_atTop.comp (tendsto_phase_atTop (c := c) (t := t) hν hA)).const_mul
    A).const_sub c
  rwa [mul_one] at h

/-- Far to the left the velocity is `u_l = c + A`. -/
theorem tendsto_shockProfile_atBot (hν : 0 < ν) (hA : 0 < A) (c t : ℝ) :
    Tendsto (shockProfile ν c A t) atBot (𝓝 (c + A)) := by
  have h := ((tendsto_tanh_atBot.comp (tendsto_phase_atBot (c := c) (t := t) hν hA)).const_mul
    A).const_sub c
  rwa [mul_neg_one, sub_neg_eq_add] at h

/-- **The limit of vanishing viscosity** is the step that moves with the speed `c`, away from the
shock. -/
theorem tendsto_shockProfile_viscosity (hA : 0 < A) (hx : x ≠ c * t) :
    Tendsto (fun ν => shockProfile ν c A t x) (𝓝[>] 0)
      (𝓝 (shockStep (c + A) (c - A) c t x)) := by
  have hphase : (fun ν => phase ν c A t x) = fun ν => A * (x - c * t) / 2 * ν⁻¹ := by
    funext ν
    rw [phase, div_mul_eq_div_div, div_eq_mul_inv]
  unfold shockStep
  rcases lt_or_gt_of_ne hx with h | h
  · rw [ite_eq_left h]
    have hp : Tendsto (fun ν => phase ν c A t x) (𝓝[>] 0) atBot := by
      rw [hphase]
      refine tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg ?_
      have := mul_neg_of_pos_of_neg hA (sub_neg.2 h)
      linarith
    have h := ((tendsto_tanh_atBot.comp hp).const_mul A).const_sub c
    rwa [mul_neg_one, sub_neg_eq_add] at h
  · rw [ite_eq_right h.not_gt]
    have hp : Tendsto (fun ν => phase ν c A t x) (𝓝[>] 0) atTop := by
      rw [hphase]
      exact tendsto_inv_nhdsGT_zero.const_mul_atTop (half_pos (mul_pos hA (sub_pos.2 h)))
    have h := ((tendsto_tanh_atTop.comp hp).const_mul A).const_sub c
    rwa [mul_one] at h

/-- The limiting step satisfies the conservation law with Burgers' current `u²/2`: its speed `c` is
the mean of the two velocities, as Rankine and Hugoniot require. -/
theorem integralBalance_shockStep_profile (c A : ℝ) :
    IntegralBalance (fun u => u ^ 2 / 2) (shockStep (c + A) (c - A) c) :=
  (integralBalance_shockStep_iff _ _ _ _).2 (by ring)

private theorem one_sub_tanh_sq_le (s : ℝ) : (1 - tanh s ^ 2) ^ 2 ≤ (1 + s ^ 2)⁻¹ := by
  have hc := cosh_pos s
  have h1 : 1 - tanh s ^ 2 = (cosh s ^ 2)⁻¹ := by
    rw [tanh_eq_sinh_div_cosh]
    field_simp
    exact cosh_sq_sub_sinh_sq s
  have h2 : 1 + s ^ 2 ≤ cosh s ^ 2 := by
    have h : |s| ≤ |sinh s| := by
      rw [abs_sinh]
      exact self_le_sinh_iff.2 (abs_nonneg s)
    rw [cosh_sq]
    have := sq_le_sq.2 h
    linarith
  have h3 : 1 ≤ cosh s ^ 2 := one_le_pow₀ (one_le_cosh s)
  rw [h1, inv_pow]
  refine inv_anti₀ (by positivity) (h2.trans ?_)
  exact le_self_pow₀ h3 two_ne_zero

/-- **The dissipation of a shock does not depend on the viscosity**:
`ν ∫ (∂ₓu)² dx = (u_l - u_r)³/12`, with `u_l = c + A` and `u_r = c - A`. -/
theorem dissipation_shockProfile (hν : 0 < ν) (hA : 0 < A) (c t : ℝ) :
    ν * ∫ x, deriv (shockProfile ν c A t) x ^ 2 = ((c + A) - (c - A)) ^ 3 / 12 := by
  set k := A / (2 * ν) with hk
  have hk0 : 0 < k := by positivity
  set g : ℝ → ℝ := fun x => (1 - tanh (phase ν c A t x) ^ 2) ^ 2 with hg
  set G : ℝ → ℝ := fun x => (tanh (phase ν c A t x) - tanh (phase ν c A t x) ^ 3 / 3) / k
  have hG : ∀ x, HasDerivAt G (g x) x := by
    intro x
    have hT := (hasDerivAt_tanh_one_sub_sq _).comp x
      (hasDerivAt_phase_space (ν := ν) (c := c) (A := A) (t := t))
    refine ((hT.fun_sub ((hT.fun_pow 3).div_const 3)).div_const k).congr_deriv ?_
    simp only [Function.comp_apply, hg, ← hk]
    have := hk0.ne'
    norm_num
    field_simp
  have hgint : Integrable g := by
    have h : Integrable fun x => (1 + (k * (x - c * t)) ^ 2)⁻¹ :=
      (integrable_inv_one_add_sq.comp_mul_left' hk0.ne').comp_sub_right (c * t)
    have hcont : Continuous g := by
      have h1 : Continuous fun x => tanh (phase ν c A t x) :=
        continuous_iff_continuousAt.2 fun x => ((hasDerivAt_tanh_one_sub_sq _).comp x
          hasDerivAt_phase_space).continuousAt
      exact (continuous_const.sub (h1.pow 2)).pow 2
    refine h.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have hp : phase ν c A t x = k * (x - c * t) := by rw [phase, hk, div_mul_eq_mul_div]
    rw [Real.norm_of_nonneg (sq_nonneg _), ← hp]
    exact one_sub_tanh_sq_le _
  have hlim : ∀ {l : Filter ℝ} {a : ℝ}, Tendsto (fun x => tanh (phase ν c A t x)) l (𝓝 a) →
      Tendsto G l (𝓝 ((a - a ^ 3 / 3) / k)) := fun h =>
    (h.sub ((h.pow 3).div_const 3)).div_const k
  have hint := integral_of_hasDerivAt_of_tendsto hG hgint
    (hlim (tendsto_tanh_atBot.comp (tendsto_phase_atBot hν hA)))
    (hlim (tendsto_tanh_atTop.comp (tendsto_phase_atTop hν hA)))
  have hsq : (fun x => deriv (shockProfile ν c A t) x ^ 2) = fun x => (A * k) ^ 2 * g x := by
    funext x
    rw [(deriv_shockProfile_space t x).deriv]
    simp only [hg, ← hk]
    ring
  rw [hsq, integral_const_mul, hint, hk]
  have := hν.ne'
  have := hA.ne'
  field_simp
  ring

end PhysicsMath.FluidDynamics.Shocks
