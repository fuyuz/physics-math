module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The radial integrals of `√(p² + x)` over a ball

The integrals `∫₀^Λ p² √(p² + x) dp` and `∫₀^Λ p²/√(p² + x) dp` as functions of `x ≥ 0`.

## Main definitions
- `rootIntegral Λ x`: `∫₀^Λ p² √(p² + x) dp`
- `inverseRootIntegral Λ x`: `∫₀^Λ p²/√(p² + x) dp`

## Main results
- `hasDerivAt_rootIntegral`: the derivative of the first is half of the second
- `inverseRootIntegral_zero`, `strictAntiOn_inverseRootIntegral`,
  `continuousOn_inverseRootIntegral`, `tendsto_inverseRootIntegral`
- `inverseRootIntegral_sq`: the closed form
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Set Filter Real
open scoped Topology

variable {L x : ℝ}

/-- `∫₀^Λ p² √(p² + x) dp`. -/
noncomputable def rootIntegral (L x : ℝ) : ℝ := ∫ p in (0 : ℝ)..L, p ^ 2 * √(p ^ 2 + x)

/-- `∫₀^Λ p²/√(p² + x) dp`. -/
noncomputable def inverseRootIntegral (L x : ℝ) : ℝ := ∫ p in (0 : ℝ)..L, p ^ 2 / √(p ^ 2 + x)

theorem continuous_rootIntegral (L : ℝ) : Continuous (rootIntegral L) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 L
  change Continuous fun q : ℝ × ℝ => q.2 ^ 2 * √(q.2 ^ 2 + q.1)
  fun_prop

/-- The integrand of `inverseRootIntegral` is continuous for `x ≥ 0`. -/
theorem continuous_sq_div_sqrt (hx : 0 ≤ x) : Continuous fun p : ℝ => p ^ 2 / √(p ^ 2 + x) := by
  rcases hx.eq_or_lt with rfl | h
  · have e : (fun p : ℝ => p ^ 2 / √(p ^ 2 + 0)) = fun p => |p| := by
      funext p
      rw [add_zero, sqrt_sq_eq_abs, ← sq_abs, pow_two, mul_self_div_self]
    rw [e]
    exact continuous_abs
  · exact (continuous_pow 2).div (by fun_prop) fun p =>
      (sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg p) h)).ne'

theorem intervalIntegrable_sq_div_sqrt (hx : 0 ≤ x) (a b : ℝ) :
    IntervalIntegrable (fun p : ℝ => p ^ 2 / √(p ^ 2 + x)) volume a b :=
  (continuous_sq_div_sqrt hx).intervalIntegrable a b

private theorem sq_div_sqrt_le {p : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x) : p ^ 2 / √(p ^ 2 + x) ≤ p := by
  refine div_le_of_le_mul₀ (sqrt_nonneg _) hp ?_
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le (by linarith)) hp

/-- At `x = 0` the integral is `Λ²/2`. -/
theorem inverseRootIntegral_zero (hL : 0 ≤ L) : inverseRootIntegral L 0 = L ^ 2 / 2 := by
  have h : EqOn (fun p : ℝ => p ^ 2 / √(p ^ 2 + 0)) (fun p => p) (uIcc 0 L) := by
    intro p hp
    rw [uIcc_of_le hL] at hp
    beta_reduce
    rw [add_zero, sqrt_sq hp.1, pow_two, mul_self_div_self]
  rw [inverseRootIntegral, intervalIntegral.integral_congr h, integral_id,
    zero_pow two_ne_zero, sub_zero]

theorem inverseRootIntegral_nonneg (hL : 0 ≤ L) (x : ℝ) : 0 ≤ inverseRootIntegral L x :=
  intervalIntegral.integral_nonneg hL fun _ _ => div_nonneg (sq_nonneg _) (sqrt_nonneg _)

theorem strictAntiOn_inverseRootIntegral (hL : 0 < L) :
    StrictAntiOn (inverseRootIntegral L) (Ici 0) := by
  intro a (ha : 0 ≤ a) b (hb : 0 ≤ b) hab
  have key : ∀ p : ℝ, 0 < p → p ^ 2 / √(p ^ 2 + b) < p ^ 2 / √(p ^ 2 + a) := fun p hp =>
    div_lt_div_of_pos_left (pow_pos hp 2)
      (sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos hp 2) ha))
      (sqrt_lt_sqrt (add_nonneg (sq_nonneg p) ha) (by linarith))
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hL
    (continuous_sq_div_sqrt hb).continuousOn (continuous_sq_div_sqrt ha).continuousOn
    (fun p hp => (key p hp.1).le) ⟨L, right_mem_Icc.2 hL.le, key L hL⟩

theorem continuousOn_inverseRootIntegral (hL : 0 ≤ L) :
    ContinuousOn (inverseRootIntegral L) (Ici 0) := by
  have h : Continuous fun x => ∫ p in (0 : ℝ)..L, p ^ 2 / √(p ^ 2 + max x 0) := by
    refine intervalIntegral.continuous_of_dominated_interval (bound := fun p => p)
      (fun x => (continuous_sq_div_sqrt (le_max_right x 0)).aestronglyMeasurable) (fun x => ?_)
      (continuous_id.intervalIntegrable 0 L) ?_
    · refine ae_of_all _ fun p hp => ?_
      rw [uIoc_of_le hL] at hp
      rw [norm_of_nonneg (div_nonneg (sq_nonneg _) (sqrt_nonneg _))]
      exact sq_div_sqrt_le hp.1.le (le_max_right x 0)
    · refine ae_of_all _ fun p hp => ?_
      rw [uIoc_of_le hL] at hp
      have h0 : ∀ x : ℝ, √(p ^ 2 + max x 0) ≠ 0 := fun x =>
        (sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos hp.1 2) (le_max_right x 0))).ne'
      exact continuous_const.div (by fun_prop) h0
  refine h.continuousOn.congr fun x (hx : 0 ≤ x) => ?_
  beta_reduce
  rw [inverseRootIntegral, max_eq_left hx]

theorem inverseRootIntegral_le (hL : 0 ≤ L) (hx : 0 < x) :
    inverseRootIntegral L x ≤ L ^ 3 / 3 / √x := by
  have h : ∫ p in (0 : ℝ)..L, p ^ 2 / √x = L ^ 3 / 3 / √x := by
    rw [intervalIntegral.integral_div, integral_pow]
    norm_num
  refine h ▸ intervalIntegral.integral_mono_on hL (intervalIntegrable_sq_div_sqrt hx.le 0 L)
    ((continuous_pow 2).div_const _ |>.intervalIntegrable 0 L) fun p _ => ?_
  exact div_le_div_of_nonneg_left (sq_nonneg p) (sqrt_pos.2 hx)
    (sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg p)))

theorem tendsto_inverseRootIntegral (hL : 0 ≤ L) :
    Tendsto (inverseRootIntegral L) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_sqrt_atTop : Tendsto (fun x => L ^ 3 / 3 / √x) atTop
      (𝓝 0)) (Eventually.of_forall (inverseRootIntegral_nonneg hL)) ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact inverseRootIntegral_le hL hx

/-- The derivative of `∫ p² √(p² + x)` in `x` is half of `∫ p²/√(p² + x)`. -/
theorem hasDerivAt_rootIntegral (L : ℝ) (hx : 0 < x) :
    HasDerivAt (rootIntegral L) (inverseRootIntegral L x / 2) x := by
  have hpos : ∀ y ∈ Ioi (x / 2), ∀ p : ℝ, 0 < p ^ 2 + y := fun y hy p =>
    add_pos_of_nonneg_of_pos (sq_nonneg p) ((half_pos hx).trans hy)
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := L) (x₀ := x) (s := Ioi (x / 2))
    (F := fun y p => p ^ 2 * √(p ^ 2 + y)) (F' := fun y p => p ^ 2 / √(p ^ 2 + y) / 2)
    (bound := fun p => p ^ 2 / √(x / 2) / 2)
    (Ioi_mem_nhds (half_lt_self hx))
    (Eventually.of_forall fun y => (by fun_prop : Continuous fun p : ℝ =>
      p ^ 2 * √(p ^ 2 + y)).aestronglyMeasurable)
    ((by fun_prop : Continuous fun p : ℝ => p ^ 2 * √(p ^ 2 + x)).intervalIntegrable 0 L)
    ((continuous_sq_div_sqrt hx.le).div_const 2).aestronglyMeasurable
    (ae_of_all _ fun p _ y hy => by
      rw [norm_of_nonneg (div_nonneg (div_nonneg (sq_nonneg _) (sqrt_nonneg _)) zero_le_two)]
      refine div_le_div_of_nonneg_right ?_ zero_le_two
      exact div_le_div_of_nonneg_left (sq_nonneg p) (sqrt_pos.2 (half_pos hx))
        (sqrt_le_sqrt (le_add_of_nonneg_of_le (sq_nonneg p) (le_of_lt hy))))
    ((by fun_prop : Continuous fun p : ℝ => p ^ 2 / √(x / 2) / 2).intervalIntegrable 0 L)
    (ae_of_all _ fun p _ y hy => by
      have h1 := (((hasDerivAt_id y).const_add (p ^ 2)).sqrt (hpos y hy p).ne').const_mul (p ^ 2)
      refine h1.congr_deriv ?_
      simp only [id]
      ring)
  exact h.2.congr_deriv (intervalIntegral.integral_div ..)

/-- **The closed form** `∫₀^Λ p²/√(p² + M²) = (Λ √(Λ² + M²) - M² arsinh (Λ/M))/2`. -/
theorem inverseRootIntegral_sq (L : ℝ) {M : ℝ} (hM : 0 < M) :
    inverseRootIntegral L (M ^ 2) = (L * √(L ^ 2 + M ^ 2) - M ^ 2 * arsinh (L / M)) / 2 := by
  have hpos : ∀ p : ℝ, 0 < p ^ 2 + M ^ 2 := fun p =>
    add_pos_of_nonneg_of_pos (sq_nonneg p) (pow_pos hM 2)
  have hd : ∀ p : ℝ, HasDerivAt (fun p => (p * √(p ^ 2 + M ^ 2) - M ^ 2 * arsinh (p / M)) / 2)
      (p ^ 2 / √(p ^ 2 + M ^ 2)) p := by
    intro p
    have h1 := (hasDerivAt_id p).mul
      (((hasDerivAt_pow 2 p).add_const (M ^ 2)).sqrt (hpos p).ne')
    have h2 := (((hasDerivAt_id p).div_const M).arsinh).const_mul (M ^ 2)
    refine ((h1.sub h2).div_const 2).congr_deriv ?_
    have hr : √(1 + (p / M) ^ 2) = √(p ^ 2 + M ^ 2) / M := by
      have e : 1 + (p / M) ^ 2 = (p ^ 2 + M ^ 2) / M ^ 2 := by
        field_simp
        ring
      rw [e, sqrt_div (hpos p).le, sqrt_sq hM.le]
    have hs : √(p ^ 2 + M ^ 2) ≠ 0 := (sqrt_pos.2 (hpos p)).ne'
    have hs2 : √(p ^ 2 + M ^ 2) ^ 2 = p ^ 2 + M ^ 2 := sq_sqrt (hpos p).le
    simp only [id, hr, smul_eq_mul, Nat.cast_ofNat]
    field_simp
    rw [hs2]
    ring
  rw [inverseRootIntegral, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ => hd p)
    (intervalIntegrable_sq_div_sqrt (sq_nonneg M) 0 L)]
  simp

end PhysicsMath.Mathematics
