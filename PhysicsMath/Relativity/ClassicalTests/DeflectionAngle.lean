module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PhysicsMath.Mathematics.InverseSqrtExpansion
public import PhysicsMath.Mathematics.OneAddSinIntegrals

/-!
# The deflection angle as a function of `x = r_s/r₀`

For a light ray with the closest approach `r₀` the angle `φ` changes in total by `π + δ(r_s/r₀)`
with

`δ(x) = 2 ∫₀^{π/2} dt/√(1 - x (s + 1/(1+s))) - π`, `s = sin t`.

That this is the change of the angle along the geodesics is proved in `LightDeflection.lean`; this
file studies the function.

## Physical assumptions
None: properties of an integral.

## Main results
- `two_mul_le_deflectionAngle`, `deflectionAngle_le`, `deflectionAngle_le_quadratic`
- `deflectionAngle_second_order`: `δ - 2x` between `(15π/16 - 1) x²` and that plus `(27π/8) x³`
- `tendsto_deflectionAngle_div`, `tendsto_deflectionAngle_second_order`
- `strictMonoOn_deflectionAngle`, `continuousOn_deflectionAngle`
- `tendsto_deflectionAngle_atTop`: `δ → ∞` as `x → 2/3`, that is, `r₀ → 3 r_s/2`

## References
- R. M. Wald, *General Relativity*, §6.3
- C. Darwin, *The gravity field of a particle*, Proc. R. Soc. Lond. A 249, 180 (1959)
-/

@[expose] public section

open Real Set Filter intervalIntegral MeasureTheory PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.Relativity.ClassicalTests

variable {x s t : ℝ}

/-- `1 - x (s + 1/(1+s))`, the square of `du/dφ` divided by `(1 - s²)/r₀²` for `u = s/r₀`. -/
noncomputable def lightLapse (x s : ℝ) : ℝ := 1 - x * (s + (1 + s)⁻¹)

/-- The integrand `dφ/dt = 1/√(1 - x (s + 1/(1+s)))`. -/
noncomputable def rayWeight (x s : ℝ) : ℝ := (√(lightLapse x s))⁻¹

/-- The **angle** of the light ray with `x = r_s/r₀` between its closest approach and the point
`r = r₀/cos t`. -/
noncomputable def rayAngle (x t : ℝ) : ℝ := ∫ a in (0 : ℝ)..t, rayWeight x (cos a)

/-- The **deflection angle** `δ(x)` of a light ray with `x = r_s/r₀`. -/
noncomputable def deflectionAngle (x : ℝ) : ℝ :=
  2 * (∫ t in (0 : ℝ)..(π / 2), rayWeight x (sin t)) - π

theorem rayAngle_pi_div_two (x : ℝ) : rayAngle x (π / 2) = (π + deflectionAngle x) / 2 := by
  have h := integral_comp_sub_left (a := (0 : ℝ)) (b := π / 2)
    (fun a => rayWeight x (sin a)) (π / 2)
  simp only [sin_pi_div_two_sub, sub_self, sub_zero] at h
  rw [rayAngle, h, deflectionAngle]
  ring

theorem one_le_add_inv_one_add (hs : 0 ≤ s) : 1 ≤ s + (1 + s)⁻¹ := by
  have h : 0 < 1 + s := by linarith
  have e : s + (1 + s)⁻¹ - 1 = s ^ 2 / (1 + s) := by
    field_simp
    ring
  have : 0 ≤ s ^ 2 / (1 + s) := by positivity
  linarith

private theorem three_half_sub (hs : 0 ≤ s) :
    3 / 2 - (s + (1 + s)⁻¹) = (1 - s) * ((1 + 2 * s) / (2 + 2 * s)) := by
  have h : 1 + s ≠ 0 := by positivity
  have h' : 2 + 2 * s ≠ 0 := by positivity
  field_simp
  ring

theorem add_inv_one_add_le (hs : 0 ≤ s) (hs1 : s ≤ 1) : s + (1 + s)⁻¹ ≤ 3 / 2 := by
  have h : 0 ≤ (1 - s) * ((1 + 2 * s) / (2 + 2 * s)) :=
    mul_nonneg (by linarith) (by positivity)
  rw [← three_half_sub hs] at h
  linarith

theorem le_lightLapse (hx : 0 ≤ x) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    1 - 3 * x / 2 ≤ lightLapse x s := by
  have := mul_le_mul_of_nonneg_left (add_inv_one_add_le hs hs1) hx
  unfold lightLapse
  linarith

theorem lightLapse_le_one (hx : 0 ≤ x) (hs : 0 ≤ s) : lightLapse x s ≤ 1 := by
  have := mul_nonneg hx (zero_le_one.trans (one_le_add_inv_one_add hs))
  unfold lightLapse
  linarith

theorem lightLapse_pos (hx : 0 ≤ x) (hx' : x < 2 / 3) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < lightLapse x s := by
  have := le_lightLapse hx hs hs1
  linarith

theorem one_le_rayWeight (hx : 0 ≤ x) (hx' : x < 2 / 3) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    1 ≤ rayWeight x s :=
  (one_le_inv₀ (sqrt_pos.2 (lightLapse_pos hx hx' hs hs1))).2
    (sqrt_le_one.2 (lightLapse_le_one hx hs))

theorem rayWeight_le (hx : 0 ≤ x) (hx' : x < 2 / 3) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    rayWeight x s ≤ (√(1 - 3 * x / 2))⁻¹ :=
  inv_anti₀ (sqrt_pos.2 (by linarith)) (sqrt_le_sqrt (le_lightLapse hx hs hs1))

/-- The integrand is continuous along every path `f` with values in `[0, 1]`. -/
theorem continuousOn_rayWeight (hx : 0 ≤ x) (hx' : x < 2 / 3) {f : ℝ → ℝ} {S : Set ℝ}
    (hf : ContinuousOn f S) (h01 : ∀ a ∈ S, f a ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun a => rayWeight x (f a)) S := by
  have h1 : ∀ a ∈ S, 1 + f a ≠ 0 := fun a ha => by
    have := (h01 a ha).1
    positivity
  refine ContinuousOn.inv₀ ?_ fun a ha =>
    (sqrt_pos.2 (lightLapse_pos hx hx' (h01 a ha).1 (h01 a ha).2)).ne'
  exact (continuousOn_const.sub (continuousOn_const.mul
    (hf.add ((continuousOn_const.add hf).inv₀ h1)))).sqrt

private theorem sin_mem (ht : t ∈ Icc (0 : ℝ) (π / 2)) : sin t ∈ Icc (0 : ℝ) 1 :=
  ⟨sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans (by linarith [pi_pos])), sin_le_one t⟩

private theorem intervalIntegrable_rayWeight (hx : 0 ≤ x) (hx' : x < 2 / 3) :
    IntervalIntegrable (fun t => rayWeight x (sin t)) volume 0 (π / 2) := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le (by positivity)]
  exact continuousOn_rayWeight hx hx' continuousOn_sin fun a ha => sin_mem ha

private theorem intervalIntegrable_of_sin {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1)) :
    IntervalIntegrable (fun t => F (sin t)) volume 0 (π / 2) := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le (by positivity)]
  exact hF.comp continuousOn_sin fun a ha => sin_mem ha

private theorem continuousOn_add_inv :
    ContinuousOn (fun s : ℝ => s + (1 + s)⁻¹) (Icc 0 1) :=
  continuousOn_id.add ((continuousOn_const.add continuousOn_id).inv₀ fun a ha => by
    have : 0 ≤ a := ha.1
    change 1 + a ≠ 0
    positivity)

/-- `∫₀^{π/2} (s + 1/(1+s)) dt = 2` with `s = sin t`. -/
private theorem integral_add_inv :
    ∫ t in (0 : ℝ)..(π / 2), (sin t + (1 + sin t)⁻¹) = 2 := by
  have h2 : IntervalIntegrable (fun t => (1 + sin t)⁻¹) volume 0 (π / 2) :=
    intervalIntegrable_of_sin (F := fun s => (1 + s)⁻¹)
      ((continuousOn_const.add continuousOn_id).inv₀ fun a ha => by
        have : 0 ≤ a := ha.1
        change 1 + a ≠ 0
        positivity)
  rw [intervalIntegral.integral_add intervalIntegrable_sin h2, integral_inv_one_add_sin,
    integral_sin, cos_zero, cos_pi_div_two]
  norm_num

/-- `∫₀^{π/2} (s + 1/(1+s))² dt = 5π/4 - 4/3` with `s = sin t`. -/
private theorem integral_add_inv_sq :
    ∫ t in (0 : ℝ)..(π / 2), (sin t + (1 + sin t)⁻¹) ^ 2 = 5 * π / 4 - 4 / 3 := by
  have e : EqOn (fun t => (sin t + (1 + sin t)⁻¹) ^ 2)
      (fun t => (sin t ^ 2 + 2) - 2 * (1 + sin t)⁻¹ + (1 + sin t)⁻¹ ^ 2)
      (uIcc 0 (π / 2)) := fun t ht => by
    rw [uIcc_of_le (by positivity)] at ht
    have h0 := (sin_mem ht).1
    have h : 1 + sin t ≠ 0 := by positivity
    simp only
    field_simp
    ring
  have hi : ∀ n : ℕ, IntervalIntegrable (fun t => (1 + sin t)⁻¹ ^ n) volume 0 (π / 2) :=
    fun n => intervalIntegrable_of_sin (F := fun s => (1 + s)⁻¹ ^ n)
      (((continuousOn_const.add continuousOn_id).inv₀ fun a ha => by
        have : 0 ≤ a := ha.1
        change 1 + a ≠ 0
        positivity).pow n)
  have h1 : IntervalIntegrable (fun t => (1 + sin t)⁻¹) volume 0 (π / 2) := by
    simpa using hi 1
  have hs : IntervalIntegrable (fun t => sin t ^ 2 + 2) volume 0 (π / 2) :=
    (by fun_prop : Continuous fun t : ℝ => sin t ^ 2 + 2).intervalIntegrable _ _
  have hs2 : IntervalIntegrable (fun t => sin t ^ 2) volume 0 (π / 2) :=
    (by fun_prop : Continuous fun t : ℝ => sin t ^ 2).intervalIntegrable _ _
  rw [integral_congr e, intervalIntegral.integral_add (hs.sub (h1.const_mul 2)) (hi 2),
    intervalIntegral.integral_sub hs (h1.const_mul 2),
    intervalIntegral.integral_add hs2 intervalIntegrable_const, integral_sin_sq,
    intervalIntegral.integral_const_mul, integral_inv_one_add_sin, integral_inv_one_add_sin_sq,
    intervalIntegral.integral_const, sin_zero, cos_pi_div_two, smul_eq_mul]
  ring

/-- Bounds for `δ` from bounds for the integrand. -/
private theorem deflectionAngle_le_of_le (hx : 0 ≤ x) (hx' : x < 2 / 3) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc 0 1)) (h : ∀ s ∈ Icc (0 : ℝ) 1, rayWeight x s ≤ F s) :
    deflectionAngle x ≤ 2 * (∫ t in (0 : ℝ)..(π / 2), F (sin t)) - π := by
  have := integral_mono_on (by positivity) (intervalIntegrable_rayWeight hx hx')
    (intervalIntegrable_of_sin hF) fun t ht => h _ (sin_mem ht)
  unfold deflectionAngle
  linarith

private theorem le_deflectionAngle_of_le (hx : 0 ≤ x) (hx' : x < 2 / 3) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc 0 1)) (h : ∀ s ∈ Icc (0 : ℝ) 1, F s ≤ rayWeight x s) :
    2 * (∫ t in (0 : ℝ)..(π / 2), F (sin t)) - π ≤ deflectionAngle x := by
  have := integral_mono_on (by positivity) (intervalIntegrable_of_sin hF)
    (intervalIntegrable_rayWeight hx hx') fun t ht => h _ (sin_mem ht)
  unfold deflectionAngle
  linarith

/-- `2x ≤ δ(x)`. -/
theorem two_mul_le_deflectionAngle (hx : 0 ≤ x) (hx' : x < 2 / 3) :
    2 * x ≤ deflectionAngle x := by
  have h := le_deflectionAngle_of_le hx hx' (F := fun s => 1 + x / 2 * (s + (1 + s)⁻¹))
    (continuousOn_const.add (continuousOn_const.mul continuousOn_add_inv)) fun s hs => by
      have hy0 : 0 ≤ x * (s + (1 + s)⁻¹) :=
        mul_nonneg hx (zero_le_one.trans (one_le_add_inv_one_add hs.1))
      have hy1 : x * (s + (1 + s)⁻¹) < 1 := by
        have := lightLapse_pos hx hx' hs.1 hs.2
        unfold lightLapse at this
        linarith
      have := le_inv_sqrt_one_sub hy0 hy1
      unfold rayWeight lightLapse
      nlinarith [sq_nonneg (x * (s + (1 + s)⁻¹))]
  have hi : IntervalIntegrable (fun t => x / 2 * (sin t + (1 + sin t)⁻¹)) volume 0 (π / 2) :=
    intervalIntegrable_of_sin (F := fun s => x / 2 * (s + (1 + s)⁻¹))
      (continuousOn_const.mul continuousOn_add_inv)
  rw [intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const_mul, integral_add_inv, intervalIntegral.integral_const,
    smul_eq_mul] at h
  linarith

/-- `δ(x) ≤ π (1/√(1 - 3x/2) - 1)`. -/
theorem deflectionAngle_le (hx : 0 ≤ x) (hx' : x < 2 / 3) :
    deflectionAngle x ≤ π * ((√(1 - 3 * x / 2))⁻¹ - 1) := by
  have h := deflectionAngle_le_of_le hx hx' (F := fun _ => (√(1 - 3 * x / 2))⁻¹)
    continuousOn_const fun s hs => rayWeight_le hx hx' hs.1 hs.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

/-- **The deflection to second order**: for `x ≤ 1/3`,
`(15π/16 - 1) x² ≤ δ(x) - 2x ≤ (15π/16 - 1) x² + (27π/8) x³`. -/
theorem deflectionAngle_second_order (hx : 0 ≤ x) (hx' : x ≤ 1 / 3) :
    (15 * π / 16 - 1) * x ^ 2 ≤ deflectionAngle x - 2 * x ∧
      deflectionAngle x - 2 * x ≤ (15 * π / 16 - 1) * x ^ 2 + 27 * π / 8 * x ^ 3 := by
  have hx2 : x < 2 / 3 := by linarith
  set F : ℝ → ℝ := fun s => 1 + x / 2 * (s + (1 + s)⁻¹) + 3 * x ^ 2 / 8 * (s + (1 + s)⁻¹) ^ 2
    with hF
  have hFc : ContinuousOn F (Icc 0 1) :=
    (continuousOn_const.add (continuousOn_const.mul continuousOn_add_inv)).add
      (continuousOn_const.mul (continuousOn_add_inv.pow 2))
  have hFi : ∫ t in (0 : ℝ)..(π / 2), F (sin t)
      = π / 2 + x + 3 * x ^ 2 / 8 * (5 * π / 4 - 4 / 3) := by
    have h1 : IntervalIntegrable (fun t => x / 2 * (sin t + (1 + sin t)⁻¹)) volume 0 (π / 2) :=
      intervalIntegrable_of_sin (F := fun s => x / 2 * (s + (1 + s)⁻¹))
        (continuousOn_const.mul continuousOn_add_inv)
    have h2 : IntervalIntegrable (fun t => 3 * x ^ 2 / 8 * (sin t + (1 + sin t)⁻¹) ^ 2)
        volume 0 (π / 2) :=
      intervalIntegrable_of_sin (F := fun s => 3 * x ^ 2 / 8 * (s + (1 + s)⁻¹) ^ 2)
        (continuousOn_const.mul (continuousOn_add_inv.pow 2))
    simp only [hF]
    rw [intervalIntegral.integral_add (intervalIntegrable_const.add h1) h2,
      intervalIntegral.integral_add intervalIntegrable_const h1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_add_inv,
      integral_add_inv_sq, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hy : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ x * (s + (1 + s)⁻¹) ∧ x * (s + (1 + s)⁻¹) ≤ 3 / 2 * x :=
    fun s hs => by
      refine ⟨mul_nonneg hx (zero_le_one.trans (one_le_add_inv_one_add hs.1)), ?_⟩
      have := mul_le_mul_of_nonneg_left (add_inv_one_add_le hs.1 hs.2) hx
      linarith
  constructor
  · have h := le_deflectionAngle_of_le hx hx2 hFc fun s hs => by
      obtain ⟨hy0, hy1⟩ := hy s hs
      refine le_of_eq_of_le ?_ (le_inv_sqrt_one_sub hy0 (by linarith))
      simp only [hF]
      ring
    rw [hFi] at h
    linarith
  · have h := deflectionAngle_le_of_le hx hx2
      (F := fun s => F s + (3 / 2 * x) ^ 3) (hFc.add continuousOn_const) fun s hs => by
        obtain ⟨hy0, hy1⟩ := hy s hs
        have h1 := inv_sqrt_one_sub_le_cube hy0 (hy1.trans (by linarith))
        have h2 := pow_le_pow_left₀ hy0 hy1 3
        refine h1.trans (le_of_le_of_eq (add_le_add_right h2 _) ?_)
        simp only [hF]
        ring
    have hFint : IntervalIntegrable (fun t => F (sin t)) volume 0 (π / 2) :=
      intervalIntegrable_of_sin hFc
    rw [intervalIntegral.integral_add hFint intervalIntegrable_const, hFi,
      intervalIntegral.integral_const, smul_eq_mul] at h
    linarith

/-- `δ(x) ≤ 2x + (9π/4) x²` for `x ≤ 1/3`. -/
theorem deflectionAngle_le_quadratic (hx : 0 ≤ x) (hx' : x ≤ 1 / 3) :
    deflectionAngle x ≤ 2 * x + 9 * π / 4 * x ^ 2 := by
  have h := (deflectionAngle_second_order hx hx').2
  have h3 : x ^ 3 ≤ x ^ 2 * (1 / 3) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left hx' (sq_nonneg x)
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 27 * π / 8 by positivity)
  have h5 : 0 ≤ (3 * π / 16 + 1) * x ^ 2 := by positivity
  linarith

private theorem eventually_small : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x ≤ 1 / 3 := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num))] with x h1 h2
  exact ⟨h1, h2⟩

/-- `(δ(x) - 2x)/x² → 15π/16 - 1` as `x → 0`. -/
theorem tendsto_deflectionAngle_second_order :
    Tendsto (fun x => (deflectionAngle x - 2 * x) / x ^ 2) (𝓝[>] 0)
      (𝓝 (15 * π / 16 - 1)) := by
  have hup : Tendsto (fun x : ℝ => 15 * π / 16 - 1 + 27 * π / 8 * x) (𝓝[>] 0)
      (𝓝 (15 * π / 16 - 1)) := by
    have h : Continuous fun x : ℝ => 15 * π / 16 - 1 + 27 * π / 8 * x := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_small] with x hx
    rw [le_div_iff₀ (pow_pos hx.1 2)]
    exact (deflectionAngle_second_order hx.1.le hx.2).1
  · filter_upwards [eventually_small] with x hx
    rw [div_le_iff₀ (pow_pos hx.1 2)]
    refine (deflectionAngle_second_order hx.1.le hx.2).2.trans_eq ?_
    ring

/-- `δ(x)/x → 2` as `x → 0`. -/
theorem tendsto_deflectionAngle_div :
    Tendsto (fun x => deflectionAngle x / x) (𝓝[>] 0) (𝓝 2) := by
  have h0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have h := (tendsto_deflectionAngle_second_order.mul h0).add_const 2
  rw [mul_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_small] with x hx
  have := hx.1.ne'
  field_simp
  ring

/-- The deflection increases strictly with `x = r_s/r₀`. -/
theorem strictMonoOn_deflectionAngle : StrictMonoOn deflectionAngle (Ico 0 (2 / 3)) := by
  intro a ha b hb hab
  have hlt : ∀ s ∈ Icc (0 : ℝ) 1, rayWeight a s < rayWeight b s := fun s hs => by
    have hg := zero_lt_one.trans_le (one_le_add_inv_one_add hs.1)
    refine inv_strictAnti₀ (sqrt_pos.2 (lightLapse_pos hb.1 hb.2 hs.1 hs.2))
      (sqrt_lt_sqrt (lightLapse_pos hb.1 hb.2 hs.1 hs.2).le ?_)
    have := mul_lt_mul_of_pos_right hab hg
    unfold lightLapse
    linarith
  have hc : ∀ x, 0 ≤ x → x < 2 / 3 →
      ContinuousOn (fun t => rayWeight x (sin t)) (Icc 0 (π / 2)) := fun x h1 h2 =>
    continuousOn_rayWeight h1 h2 continuousOn_sin fun t ht => sin_mem ht
  have h := integral_lt_integral_of_continuousOn_of_le_of_exists_lt (a := 0) (b := π / 2)
    (by positivity) (hc a ha.1 ha.2) (hc b hb.1 hb.2)
    (fun t ht => (hlt _ (sin_mem (Ioc_subset_Icc_self ht))).le)
    ⟨0, ⟨le_rfl, by positivity⟩, hlt _ (sin_mem ⟨le_rfl, by positivity⟩)⟩
  unfold deflectionAngle
  linarith

theorem continuousOn_deflectionAngle : ContinuousOn deflectionAngle (Ico 0 (2 / 3)) := by
  intro x hx
  obtain ⟨c, hxc, hc⟩ := exists_between hx.2
  have hsub : Ico 0 c ∈ 𝓝[Ico 0 (2 / 3)] x := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxc)] with y h1 h2
    exact ⟨h1.1, h2⟩
  have hcont : ContinuousWithinAt (fun y => ∫ t in (0 : ℝ)..(π / 2), rayWeight y (sin t))
      (Ico 0 (2 / 3)) x := by
    have hI : uIoc 0 (π / 2) ⊆ Icc 0 (π / 2) := by
      rw [uIoc_of_le (by positivity)]
      exact Ioc_subset_Icc_self
    refine continuousWithinAt_of_dominated_interval (bound := fun _ => (√(1 - 3 * c / 2))⁻¹)
      ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact ((continuousOn_rayWeight hy.1 hy.2 continuousOn_sin fun t ht => sin_mem ht).mono
        hI).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [hsub] with y hy
      refine Eventually.of_forall fun t ht => ?_
      have hs := sin_mem (hI ht)
      have hy' : y < 2 / 3 := hy.2.trans hc
      rw [norm_of_nonneg (show 0 ≤ rayWeight y (sin t) from inv_nonneg.2 (sqrt_nonneg _))]
      refine (rayWeight_le hy.1 hy' hs.1 hs.2).trans
        (inv_anti₀ (sqrt_pos.2 (by linarith)) (sqrt_le_sqrt ?_))
      linarith [hy.2]
    · refine Eventually.of_forall fun t ht => ?_
      have hs := sin_mem (hI ht)
      have h0 := lightLapse_pos hx.1 hx.2 hs.1 hs.2
      have hl : Continuous fun y => lightLapse y (sin t) := by
        unfold lightLapse
        fun_prop
      exact (hl.sqrt.continuousAt.inv₀ (sqrt_pos.2 h0).ne').continuousWithinAt
  exact (hcont.const_mul 2).sub continuousWithinAt_const

/-- A lower bound that diverges at `x = 2/3`. -/
private theorem log_le_deflectionAngle (hx : 0 ≤ x) (hx' : x < 2 / 3) :
    2 * log ((√(1 - 3 * x / 2) + π / 2) / √(1 - 3 * x / 2)) - π ≤ deflectionAngle x := by
  set a := √(1 - 3 * x / 2) with ha
  have ha0 : 0 < a := sqrt_pos.2 (by linarith)
  have ha2 : a ^ 2 = 1 - 3 * x / 2 := sq_sqrt (by linarith)
  have hpos : ∀ t ∈ Icc (0 : ℝ) (π / 2), 0 < a + (π / 2 - t) := fun t ht => by
    linarith [ht.2]
  have hle : ∀ t ∈ Icc (0 : ℝ) (π / 2), (a + (π / 2 - t))⁻¹ ≤ rayWeight x (sin t) := by
    intro t ht
    have hs := sin_mem ht
    refine inv_anti₀ (sqrt_pos.2 (lightLapse_pos hx hx' hs.1 hs.2)) ?_
    rw [sqrt_le_left (hpos t ht).le]
    have h1 : lightLapse x (sin t) = a ^ 2 + x * (3 / 2 - (sin t + (1 + sin t)⁻¹)) := by
      rw [ha2, lightLapse]
      ring
    have h2 : 3 / 2 - (sin t + (1 + sin t)⁻¹) ≤ 1 - sin t := by
      rw [three_half_sub hs.1]
      refine mul_le_of_le_one_right (sub_nonneg.2 hs.2) ?_
      rw [div_le_one (by linarith [hs.1])]
      linarith
    have h3 : 1 - sin t ≤ (π / 2 - t) ^ 2 / 2 := by
      have := one_sub_sq_div_two_le_cos (x := π / 2 - t)
      rw [cos_pi_div_two_sub] at this
      linarith
    have h4 : x * (3 / 2 - (sin t + (1 + sin t)⁻¹)) ≤ (π / 2 - t) ^ 2 := by
      have h0 : 0 ≤ 3 / 2 - (sin t + (1 + sin t)⁻¹) := by
        linarith [add_inv_one_add_le hs.1 hs.2]
      have := mul_le_of_le_one_left h0 (show x ≤ 1 by linarith)
      linarith [sq_nonneg (π / 2 - t)]
    have h5 : 0 ≤ a * (π / 2 - t) := mul_nonneg ha0.le (by linarith [ht.2])
    rw [h1]
    nlinarith
  have hint : ∫ t in (0 : ℝ)..(π / 2), (a + (π / 2 - t))⁻¹ = log ((a + π / 2) / a) := by
    have h := integral_comp_sub_left (a := (0 : ℝ)) (b := π / 2) (fun u => (a + u)⁻¹) (π / 2)
    rw [sub_self, sub_zero] at h
    rw [h, integral_comp_add_left (fun u => u⁻¹) a, add_zero,
      integral_inv_of_pos ha0 (add_pos ha0 (by positivity))]
  have hi : IntervalIntegrable (fun t => (a + (π / 2 - t))⁻¹) volume 0 (π / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by positivity)]
    exact (by fun_prop : Continuous fun t => a + (π / 2 - t)).continuousOn.inv₀ fun t ht =>
      (hpos t ht).ne'
  have h := integral_mono_on (by positivity) hi (intervalIntegrable_rayWeight hx hx') hle
  rw [hint] at h
  unfold deflectionAngle
  linarith

/-- **Light can go around any number of times**: `δ(x) → ∞` as `x → 2/3`, that is, as the closest
approach tends to the radius `3 r_s/2` of the photon sphere. -/
theorem tendsto_deflectionAngle_atTop :
    Tendsto deflectionAngle (𝓝[<] (2 / 3)) atTop := by
  have hmem : ∀ᶠ x : ℝ in 𝓝[<] (2 / 3), 0 ≤ x ∧ x < 2 / 3 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Ici_mem_nhds (show (0 : ℝ) < 2 / 3 by norm_num))] with x h1 h2
    exact ⟨h2, h1⟩
  have ha : Tendsto (fun x : ℝ => √(1 - 3 * x / 2)) (𝓝[<] (2 / 3)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous fun x : ℝ => √(1 - 3 * x / 2) := by fun_prop
      have h0 : √(1 - 3 * (2 / 3) / 2) = 0 := by
        rw [sqrt_eq_zero']
        norm_num
      exact h0 ▸ (h.tendsto (2 / 3)).mono_left nhdsWithin_le_nhds
    · filter_upwards [hmem] with x hx
      exact sqrt_pos.2 (by linarith [hx.2])
  have hq : Tendsto (fun a : ℝ => (a + π / 2) / a) (𝓝[>] 0) atTop := by
    have h1 := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop (show 0 < π / 2 by positivity)
    refine (tendsto_atTop_add_const_left _ 1 h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    have : a ≠ 0 := ne_of_gt ha
    field_simp
  have h := (tendsto_log_atTop.comp (hq.comp ha)).const_mul_atTop two_pos
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-π) h)
  filter_upwards [hmem] with x hx
  exact log_le_deflectionAngle hx.1 hx.2

end PhysicsMath.Relativity.ClassicalTests
