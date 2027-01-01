module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.MonotoneContinuity
public import PhysicsMath.Relativity.BlackHoles.Horizons.FreeFall

/-!
# The radius as a function of the tortoise radius

The radius of Regge and Wheeler `x = r + r_s log (r/r_s - 1)` (`tortoise`, `dx/dr = 1/f` with
`f = 1 - r_s/r`) increases from `-∞` to `∞` as `r` runs from the horizon to infinity. So the
exterior of a black hole is a whole line in `x`.

## Physical assumptions
None: a change of coordinate.

## Main definitions
- `tortoiseRadius rs x`: the radius `r > r_s` with the tortoise radius `x`

## Main results
- `tortoiseRadius_tortoise`, `tortoise_tortoiseRadius`: the two maps are inverse to each other
- `hasDerivAt_tortoiseRadius`: `dr/dx = f`
- `tendsto_tortoiseRadius_atBot`, `tendsto_tortoiseRadius_atTop`
- `tortoise_mul`: both radii scale with `r_s`

## References
- T. Regge, J. A. Wheeler, *Stability of a Schwarzschild singularity*, Phys. Rev. 108, 1063 (1957)
-/

@[expose] public section

open Filter Set
open scoped Topology

open scoped ContDiff

namespace PhysicsMath.Relativity.BlackHoles

variable {rs r x k : ℝ}

theorem strictMonoOn_tortoise (hrs : 0 < rs) : StrictMonoOn (tortoise rs) (Ioi rs) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi rs)
    (f' := fun r => (1 - rs / r)⁻¹)
    (fun r hr => (hasDerivAt_tortoise hrs hr).continuousAt.continuousWithinAt)
    (fun r hr => ?_) fun r hr => ?_
  · rw [interior_Ioi] at hr
    exact (hasDerivAt_tortoise hrs hr).hasDerivWithinAt
  · rw [interior_Ioi] at hr
    exact inv_pos.2 (sub_pos.2 ((div_lt_one (hrs.trans hr)).2 hr))

/-- `x ≤ 2 r - 2 r_s`. -/
theorem tortoise_le (hrs : 0 < rs) (hr : rs < r) : tortoise rs r ≤ 2 * r - 2 * rs := by
  have h := Real.log_le_sub_one_of_pos (sub_pos.2 ((one_lt_div hrs).2 hr))
  have := mul_le_mul_of_nonneg_left h hrs.le
  have e : rs * (r / rs - 1 - 1) = r - 2 * rs := by
    field_simp
    ring
  rw [tortoise]
  linarith

private theorem exists_tortoise_eq (hrs : 0 < rs) (x : ℝ) : ∃ r ∈ Ioi rs, tortoise rs r = x := by
  have hc : ContinuousOn (tortoise rs) (Ioi rs) := fun r hr =>
    (hasDerivAt_tortoise hrs hr).continuousAt.continuousWithinAt
  -- a point below and a point above
  set y := min (x - 2 * rs) 0 with hy
  set a := rs * (1 + Real.exp (y / rs)) with ha
  have hrsa : rs < a := by
    have := mul_pos hrs (Real.exp_pos (y / rs))
    linear_combination this
  have hax : tortoise rs a ≤ x := by
    have e : a / rs - 1 = Real.exp (y / rs) := by
      rw [ha]
      field_simp
      ring
    have h1 : Real.exp (y / rs) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (min_le_right _ _) hrs.le)
    have h2 : a ≤ 2 * rs := by
      have := mul_le_mul_of_nonneg_left h1 hrs.le
      linear_combination this
    rw [tortoise, e, Real.log_exp, mul_div_cancel₀ _ hrs.ne']
    linarith [min_le_left (x - 2 * rs) 0]
  set b := max (2 * rs) x with hb
  have hrsb : rs < b := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hbx : x ≤ tortoise rs b := by
    have h1 : 1 ≤ b / rs - 1 := by
      have : 2 ≤ b / rs := (le_div_iff₀ hrs).2 (le_max_left _ _)
      linarith
    have := mul_nonneg hrs.le (Real.log_nonneg h1)
    rw [tortoise]
    linarith [le_max_right (2 * rs) x]
  have hab : a ≤ b := by
    by_contra h
    have := strictMonoOn_tortoise hrs hrsb hrsa (not_le.1 h)
    linarith
  obtain ⟨r, hr, e⟩ := intermediate_value_Icc hab
    (hc.mono fun r hr => lt_of_lt_of_le hrsa hr.1) ⟨hax, hbx⟩
  exact ⟨r, lt_of_lt_of_le hrsa hr.1, e⟩

/-- The radius `r > r_s` whose tortoise radius is `x`. -/
noncomputable def tortoiseRadius (rs x : ℝ) : ℝ := Function.invFunOn (tortoise rs) (Ioi rs) x

theorem lt_tortoiseRadius (hrs : 0 < rs) (x : ℝ) : rs < tortoiseRadius rs x :=
  Function.invFunOn_mem (exists_tortoise_eq hrs x)

theorem tortoise_tortoiseRadius (hrs : 0 < rs) (x : ℝ) : tortoise rs (tortoiseRadius rs x) = x :=
  Function.invFunOn_eq (exists_tortoise_eq hrs x)

theorem tortoiseRadius_tortoise (hrs : 0 < rs) (hr : rs < r) :
    tortoiseRadius rs (tortoise rs r) = r :=
  (strictMonoOn_tortoise hrs).injOn (lt_tortoiseRadius hrs _) hr (tortoise_tortoiseRadius hrs _)

theorem tortoiseRadius_pos (hrs : 0 < rs) (x : ℝ) : 0 < tortoiseRadius rs x :=
  hrs.trans (lt_tortoiseRadius hrs x)

theorem strictMono_tortoiseRadius (hrs : 0 < rs) : StrictMono (tortoiseRadius rs) := by
  intro x y h
  refine (strictMonoOn_tortoise hrs).lt_iff_lt (lt_tortoiseRadius hrs x)
    (lt_tortoiseRadius hrs y) |>.1 ?_
  rwa [tortoise_tortoiseRadius hrs, tortoise_tortoiseRadius hrs]

theorem continuous_tortoiseRadius (hrs : 0 < rs) : Continuous (tortoiseRadius rs) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  refine continuousAt_of_monotoneOn_of_image_mem_nhds
    ((strictMono_tortoiseRadius hrs).monotone.monotoneOn univ) univ_mem ?_
  refine mem_of_superset (Ioi_mem_nhds (lt_tortoiseRadius hrs x)) fun r hr => ?_
  exact ⟨tortoise rs r, trivial, tortoiseRadius_tortoise hrs hr⟩

/-- **`dr/dx = f`**. -/
theorem hasDerivAt_tortoiseRadius (hrs : 0 < rs) (x : ℝ) :
    HasDerivAt (tortoiseRadius rs) (1 - rs / tortoiseRadius rs x) x := by
  have hr := lt_tortoiseRadius hrs x
  have h0 : (1 - rs / tortoiseRadius rs x)⁻¹ ≠ 0 :=
    inv_ne_zero (sub_pos.2 ((div_lt_one (hrs.trans hr)).2 hr)).ne'
  have := HasDerivAt.of_local_left_inverse (continuous_tortoiseRadius hrs).continuousAt
    (hasDerivAt_tortoise hrs hr) h0
    (Eventually.of_forall fun y => tortoise_tortoiseRadius hrs y)
  rwa [inv_inv] at this

/-- The inverse of the tortoise coordinate is smooth. -/
theorem contDiff_tortoiseRadius (hrs : 0 < rs) : ContDiff ℝ ∞ (tortoiseRadius rs) := by
  refine contDiff_infty.2 fun n => ?_
  induction n with
  | zero => exact contDiff_zero.2 (continuous_tortoiseRadius hrs)
  | succ n ih =>
    have e : deriv (tortoiseRadius rs) = fun x => 1 - rs / tortoiseRadius rs x :=
      funext fun x => (hasDerivAt_tortoiseRadius hrs x).deriv
    push_cast
    refine contDiff_succ_iff_deriv.2 ⟨fun x => (hasDerivAt_tortoiseRadius hrs x).differentiableAt,
      by simp, ?_⟩
    rw [e]
    exact contDiff_const.sub
      (contDiff_const.div ih fun x => (tortoiseRadius_pos hrs x).ne')

/-- The horizon is at `x = -∞`. -/
theorem tendsto_tortoiseRadius_atBot (hrs : 0 < rs) :
    Tendsto (tortoiseRadius rs) atBot (𝓝 rs) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun x =>
    ha.trans (lt_tortoiseRadius hrs x), fun a ha => ?_⟩
  filter_upwards [eventually_lt_atBot (tortoise rs a)] with x hx
  have := strictMono_tortoiseRadius hrs hx
  rwa [tortoiseRadius_tortoise hrs ha] at this

theorem tendsto_tortoiseRadius_atTop (hrs : 0 < rs) :
    Tendsto (tortoiseRadius rs) atTop atTop := by
  refine tendsto_atTop_mono (f := fun x => x / 2) (fun x => ?_)
    (tendsto_id.atTop_div_const two_pos)
  have := tortoise_le hrs (lt_tortoiseRadius hrs x)
  rw [tortoise_tortoiseRadius hrs] at this
  linarith

/-- Both radii scale with the Schwarzschild radius. -/
theorem tortoise_mul (hk : k ≠ 0) (rs r : ℝ) : tortoise (k * rs) (k * r) = k * tortoise rs r := by
  rw [tortoise, tortoise, mul_div_mul_left _ _ hk]
  ring

theorem tortoiseRadius_mul (hrs : 0 < rs) (hk : 0 < k) (x : ℝ) :
    tortoiseRadius (k * rs) x = k * tortoiseRadius rs (x / k) := by
  have h := mul_lt_mul_of_pos_left (lt_tortoiseRadius hrs (x / k)) hk
  have e : tortoise (k * rs) (k * tortoiseRadius rs (x / k)) = x := by
    rw [tortoise_mul hk.ne', tortoise_tortoiseRadius hrs, mul_div_cancel₀ _ hk.ne']
  conv_lhs => rw [← e]
  exact tortoiseRadius_tortoise (mul_pos hk hrs) h

end PhysicsMath.Relativity.BlackHoles
