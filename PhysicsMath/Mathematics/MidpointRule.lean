module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# The midpoint rule on a half line, to second order

For a twice continuously differentiable `F` with `F` and `F''` integrable on `(0, ∞)`

`(∑ₙ h F(h(n + ½)) - ∫₀^∞ F)/h² → F'(0)/24` for `h → 0`.

The error is exactly `-h² ∫₀^∞ κ(x/h) F''(x) dx`, with `κ(t)` half the square of the distance from
`t` to the nearest integer, and the mean of `κ` is `1/24`. Pure analysis; no physical assumption
is used.

## Main results
- `tsum_midpoints_sub_integral`: the error as an integral
- `abs_tsum_midpoints_sub_integral_le`: it is at most `h²/8 ∫|F''|`
- `tendsto_tsum_midpoints_sub_integral_div`
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- Half the square of the distance from `t` to the nearest integer. -/
noncomputable def midpointKernel (t : ℝ) : ℝ := ‖(t : UnitAddCircle)‖ ^ 2 / 2

theorem continuous_midpointKernel : Continuous midpointKernel :=
  (((continuous_norm.comp (AddCircle.continuous_mk' 1)).pow 2).div_const 2)

theorem midpointKernel_nonneg (t : ℝ) : 0 ≤ midpointKernel t :=
  div_nonneg (sq_nonneg _) two_pos.le

theorem midpointKernel_le (t : ℝ) : midpointKernel t ≤ 1 / 8 := by
  have h : ‖(t : UnitAddCircle)‖ ≤ 1 / 2 := by
    rw [UnitAddCircle.norm_eq]
    exact abs_sub_round t
  have := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [midpointKernel]
  linarith

theorem midpointKernel_add_intCast (t : ℝ) (n : ℤ) :
    midpointKernel (t + n) = midpointKernel t := by
  have z : ((n : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).2 ⟨n, by rw [zsmul_one]⟩
  rw [midpointKernel, midpointKernel, AddCircle.coe_add, z, add_zero]

private theorem midpointKernel_eq_sq {t : ℝ} (h : |t| ≤ 1 / 2) : midpointKernel t = t ^ 2 / 2 := by
  have e : ‖(t : UnitAddCircle)‖ = |t| :=
    (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by rwa [abs_one])
  rw [midpointKernel, e, sq_abs]

variable {F F' F'' : ℝ → ℝ} {h : ℝ}

/-- One cell of the midpoint rule, with the error as an integral of `F''`. -/
private theorem integral_cell (hh : 0 < h) (d1 : ∀ x, HasDerivAt F (F' x) x)
    (d2 : ∀ x, HasDerivAt F' (F'' x) x) (c : Continuous F'') (n : ℕ) :
    (∫ x in h * n..h * (n + 1), F x) - h * F (h * (n + 1 / 2))
      = h ^ 2 * ∫ x in h * n..h * (n + 1), midpointKernel (x / h) * F'' x := by
  have cF : Continuous F := continuous_iff_continuousAt.2 fun x => (d1 x).continuousAt
  have cF' : Continuous F' := continuous_iff_continuousAt.2 fun x => (d2 x).continuousAt
  have cK : Continuous fun x => midpointKernel (x / h) * F'' x :=
    (continuous_midpointKernel.comp (continuous_id.div_const h)).mul c
  -- on each half of the cell the kernel is a parabola around one end
  have half : ∀ (z a b : ℝ),
      ∫ x in a..b, (x - z) ^ 2 / 2 * F'' x
        = ((b - z) ^ 2 / 2 * F' b - (a - z) ^ 2 / 2 * F' a)
          - ((b - z) * F b - (a - z) * F a) + ∫ x in a..b, F x := by
    intro z a b
    have du : ∀ x, HasDerivAt (fun x => (x - z) ^ 2 / 2) (x - z) x := fun x =>
      ((((hasDerivAt_id x).sub_const z).pow 2).div_const 2).congr_deriv (by
        simp only [id_eq]; push_cast; ring)
    have dv : ∀ x, HasDerivAt (fun x => x - z) 1 x := fun x => (hasDerivAt_id x).sub_const z
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => du x) (fun x _ => d2 x)
      ((by fun_prop : Continuous fun x => x - z).intervalIntegrable _ _)
      (c.intervalIntegrable _ _),
      intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => dv x) (fun x _ => d1 x)
      intervalIntegrable_const (cF'.intervalIntegrable _ _)]
    simp only [one_mul]
    ring
  set a := h * (n : ℝ) with ha
  set m := h * ((n : ℝ) + 1 / 2) with hm
  set b := h * ((n : ℝ) + 1) with hb
  have am : a ≤ m := by rw [ha, hm]; nlinarith
  have mb : m ≤ b := by rw [hm, hb]; nlinarith
  have left : ∫ x in a..m, midpointKernel (x / h) * F'' x
      = ∫ x in a..m, (h ^ 2)⁻¹ * ((x - a) ^ 2 / 2 * F'' x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le am] at hx
    have small : |x / h - n| ≤ 1 / 2 := by
      have e : x / h - n = (x - a) / h := by
        rw [ha]
        field_simp
      rw [e, abs_of_nonneg (div_nonneg (sub_nonneg.2 hx.1) hh.le), div_le_iff₀ hh]
      have := hx.2
      rw [hm] at this
      rw [ha]
      linarith
    have k : midpointKernel (x / h) = (x / h - n) ^ 2 / 2 := by
      have s := midpointKernel_add_intCast (x / h - n) n
      rw [Int.cast_natCast, sub_add_cancel] at s
      rw [s, midpointKernel_eq_sq small]
    rw [k, ha]
    field_simp
  have right : ∫ x in m..b, midpointKernel (x / h) * F'' x
      = ∫ x in m..b, (h ^ 2)⁻¹ * ((x - b) ^ 2 / 2 * F'' x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le mb] at hx
    have small : |x / h - (n + 1)| ≤ 1 / 2 := by
      have e : x / h - (n + 1) = (x - b) / h := by
        rw [hb]
        field_simp
      rw [e, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx.2) hh.le),
        ← neg_div, div_le_iff₀ hh]
      have := hx.1
      rw [hm] at this
      rw [hb]
      linarith
    have k : midpointKernel (x / h) = (x / h - (n + 1)) ^ 2 / 2 := by
      have s := midpointKernel_add_intCast (x / h - (n + 1)) (n + 1)
      push_cast at s
      rw [sub_add_cancel] at s
      rw [s, midpointKernel_eq_sq small]
    rw [k, hb]
    field_simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (cK.intervalIntegrable a m)
      (cK.intervalIntegrable m b), left, right, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, half, half,
    ← intervalIntegral.integral_add_adjacent_intervals (cF.intervalIntegrable a m)
      (cF.intervalIntegrable m b)]
  have e1 : m - a = h / 2 := by rw [hm, ha]; ring
  have e2 : m - b = -(h / 2) := by rw [hm, hb]; ring
  rw [sub_self a, sub_self b, e1, e2]
  have := hh.ne'
  field_simp
  ring

private theorem sum_cells {G : ℝ → ℝ} (cG : Continuous G) (h : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, ∫ x in h * n..h * (n + 1), G x = ∫ x in (0 : ℝ)..h * N, G x := by
  have s := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := G)
    (a := fun n : ℕ => h * n) (n := N) fun _ _ => cG.intervalIntegrable _ _
  simpa using s

private theorem tendsto_cells (hh : 0 < h) {G : ℝ → ℝ} (cG : Continuous G)
    (iG : IntegrableOn G (Ioi 0)) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ∫ x in h * n..h * (n + 1), G x) atTop
      (𝓝 (∫ x in Ioi 0, G x)) := by
  simp only [sum_cells cG]
  exact intervalIntegral_tendsto_integral_Ioi 0 iG
    (tendsto_natCast_atTop_atTop.const_mul_atTop hh)

private theorem integrableOn_kernel_mul (h : ℝ)
    (i2 : IntegrableOn F'' (Ioi 0)) :
    IntegrableOn (fun x => midpointKernel (x / h) * F'' x) (Ioi 0) := by
  refine i2.bdd_mul (c := 1 / 8)
    (continuous_midpointKernel.comp (continuous_id.div_const h)).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (midpointKernel_nonneg _)]
  exact midpointKernel_le _

private theorem summable_midpoints (hh : 0 < h) (d1 : ∀ x, HasDerivAt F (F' x) x)
    (d2 : ∀ x, HasDerivAt F' (F'' x) x) (c : Continuous F'')
    (i0 : IntegrableOn F (Ioi 0)) (i2 : IntegrableOn F'' (Ioi 0)) :
    Summable fun n : ℕ => h * F (h * (n + 1 / 2)) := by
  have cF : Continuous F := continuous_iff_continuousAt.2 fun x => (d1 x).continuousAt
  have cK : Continuous fun x => midpointKernel (x / h) * F'' x :=
    (continuous_midpointKernel.comp (continuous_id.div_const h)).mul c
  have summ : ∀ G : ℝ → ℝ, Continuous G → IntegrableOn G (Ioi 0) →
      Summable fun n : ℕ => ∫ x in h * n..h * (n + 1), ‖G x‖ := by
    intro G cG iG
    refine (hasSum_of_subseq_of_summable
      (f := fun n : ℕ => ∫ x in h * n..h * (n + 1), ‖G x‖)
      (a := ∫ x in Ioi 0, ‖G x‖) ?_ tendsto_finset_range
      (tendsto_cells hh cG.norm iG.norm)).summable
    refine summable_of_sum_range_le (c := ∫ x in Ioi 0, ‖G x‖) (fun n => ?_) (fun N => ?_) |>.norm
    · exact intervalIntegral.integral_nonneg (by nlinarith) fun _ _ => norm_nonneg _
    · rw [sum_cells cG.norm, intervalIntegral.integral_of_le (by positivity)]
      exact setIntegral_mono_set iG.norm (ae_of_all _ fun _ => norm_nonneg _)
        (Eventually.of_forall fun _ hx => Ioc_subset_Ioi_self hx)
  refine Summable.of_norm_bounded ((summ F cF i0).add ((summ _ cK
    (integrableOn_kernel_mul h i2)).mul_left (h ^ 2))) fun n => ?_
  have le : h * (n : ℝ) ≤ h * (n + 1) := by nlinarith
  have cell := integral_cell hh d1 d2 c n
  have e : h * F (h * (n + 1 / 2)) = (∫ x in h * n..h * (n + 1), F x)
      - h ^ 2 * ∫ x in h * n..h * (n + 1), midpointKernel (x / h) * F'' x := by
    rw [← cell]
    ring
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add
    (intervalIntegral.norm_integral_le_integral_norm le) ?_)
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg h)]
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_integral_norm le) (sq_nonneg h)

/-- **The error of the midpoint rule** on `(0, ∞)`. -/
theorem tsum_midpoints_sub_integral (hh : 0 < h) (d1 : ∀ x, HasDerivAt F (F' x) x)
    (d2 : ∀ x, HasDerivAt F' (F'' x) x) (c : Continuous F'')
    (i0 : IntegrableOn F (Ioi 0)) (i2 : IntegrableOn F'' (Ioi 0)) :
    (∑' n : ℕ, h * F (h * (n + 1 / 2))) - ∫ x in Ioi 0, F x
      = -(h ^ 2 * ∫ x in Ioi 0, midpointKernel (x / h) * F'' x) := by
  have cF : Continuous F := continuous_iff_continuousAt.2 fun x => (d1 x).continuousAt
  have cK : Continuous fun x => midpointKernel (x / h) * F'' x :=
    (continuous_midpointKernel.comp (continuous_id.div_const h)).mul c
  have l1 := (summable_midpoints hh d1 d2 c i0 i2).hasSum.tendsto_sum_nat
  have l2 := (tendsto_cells hh cF i0).sub
    ((tendsto_cells hh cK (integrableOn_kernel_mul h i2)).const_mul (h ^ 2))
  have same : ∀ N : ℕ, (∑ n ∈ Finset.range N, ∫ x in h * n..h * (n + 1), F x)
      - h ^ 2 * (∑ n ∈ Finset.range N,
          ∫ x in h * n..h * (n + 1), midpointKernel (x / h) * F'' x)
      = ∑ n ∈ Finset.range N, h * F (h * (n + 1 / 2)) := by
    intro N
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← integral_cell hh d1 d2 c n]
    ring
  simp only [same] at l2
  rw [tendsto_nhds_unique l1 l2]
  ring

/-- The error of the midpoint rule is at most `h²/8 ∫|F''|`. -/
theorem abs_tsum_midpoints_sub_integral_le (hh : 0 < h) (d1 : ∀ x, HasDerivAt F (F' x) x)
    (d2 : ∀ x, HasDerivAt F' (F'' x) x) (c : Continuous F'')
    (i0 : IntegrableOn F (Ioi 0)) (i2 : IntegrableOn F'' (Ioi 0)) :
    |(∑' n : ℕ, h * F (h * (n + 1 / 2))) - ∫ x in Ioi 0, F x|
      ≤ h ^ 2 / 8 * ∫ x in Ioi 0, |F'' x| := by
  rw [tsum_midpoints_sub_integral hh d1 d2 c i0 i2, abs_neg, abs_mul,
    abs_of_nonneg (sq_nonneg h), div_eq_mul_one_div, mul_assoc, ← integral_const_mul (1 / 8)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg h)
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (i2.abs.const_mul _) (ae_of_all _ fun x => ?_)
  rw [norm_mul, Real.norm_of_nonneg (midpointKernel_nonneg _), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (midpointKernel_le _) (abs_nonneg _)

private theorem integral_midpointKernel_period (a : ℝ) :
    ∫ t in a..a + 1, midpointKernel t = 1 / 24 := by
  have per : Function.Periodic midpointKernel 1 := fun t => by
    simpa using midpointKernel_add_intCast t 1
  rw [per.intervalIntegral_add_eq a (-(1 / 2))]
  have e : (-(1 / 2) : ℝ) + 1 = 1 / 2 := by norm_num
  have eq : EqOn midpointKernel (fun t => t ^ 2 / 2) (uIcc (-(1 / 2)) (1 / 2)) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    exact midpointKernel_eq_sq (abs_le.2 ht)
  rw [e, intervalIntegral.integral_congr eq, intervalIntegral.integral_div, integral_pow]
  norm_num

/-- The oscillating kernel averages to `1/24` against a polynomial. -/
private theorem tendsto_integral_kernel_polynomial (P : Polynomial ℝ) (R : ℝ) :
    Tendsto (fun h => ∫ x in (0 : ℝ)..R, (midpointKernel (x / h) - 1 / 24) * P.eval x)
      (𝓝[>] 0) (𝓝 0) := by
  -- a periodic primitive of `κ - 1/24`
  set Φ := fun t => ∫ s in (0 : ℝ)..t, (midpointKernel s - 1 / 24) with hΦ
  have cκ : Continuous fun s => midpointKernel s - 1 / 24 :=
    continuous_midpointKernel.sub continuous_const
  have dΦ : ∀ t, HasDerivAt Φ (midpointKernel t - 1 / 24) t := fun t =>
    (cκ.integral_hasStrictDerivAt 0 t).hasDerivAt
  have cΦ : Continuous Φ := continuous_iff_continuousAt.2 fun t => (dΦ t).continuousAt
  have per : Function.Periodic Φ 1 := by
    intro t
    have z : ∫ s in t..t + 1, (midpointKernel s - 1 / 24) = 0 := by
      rw [intervalIntegral.integral_sub (continuous_midpointKernel.intervalIntegrable _ _)
        intervalIntegrable_const, integral_midpointKernel_period,
        intervalIntegral.integral_const, add_sub_cancel_left, one_smul, sub_self]
    have s := intervalIntegral.integral_add_adjacent_intervals (cκ.intervalIntegrable 0 t)
      (cκ.intervalIntegrable (μ := volume) t (t + 1))
    rw [z, add_zero] at s
    exact s.symm
  obtain ⟨C, hC⟩ := (per.isBounded_of_continuous one_ne_zero cΦ).exists_norm_le
  have bound : ∀ t, ‖Φ t‖ ≤ C := fun t => hC _ (mem_range_self t)
  have C0 : 0 ≤ C := (norm_nonneg _).trans (bound 0)
  obtain ⟨D, hD⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (P.derivative.continuous.continuousOn (s := uIcc 0 R))
  set K := C * |P.eval R| + C * D * |R| with hK
  have small : Tendsto (fun h : ℝ => h * K) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous fun h : ℝ => h * K := by fun_prop
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [zero_mul] at this
  refine squeeze_zero_norm' (eventually_mem_nhdsWithin.mono fun h (hh : 0 < h) => ?_) small
  have du : ∀ x, HasDerivAt (fun x => h * Φ (x / h)) (midpointKernel (x / h) - 1 / 24) x := by
    intro x
    refine (((dΦ (x / h)).comp x ((hasDerivAt_id x).div_const h)).const_mul h).congr_deriv ?_
    have := hh.ne'
    field_simp
  have parts := intervalIntegral.integral_deriv_mul_eq_sub (a := 0) (b := R)
    (fun x _ => du x) (fun x _ => P.hasDerivAt x)
    ((cκ.comp (continuous_id.div_const h)).intervalIntegrable _ _)
    (P.derivative.continuous.intervalIntegrable _ _)
  have i1 : IntervalIntegrable (fun x => (midpointKernel (x / h) - 1 / 24) * P.eval x)
      volume 0 R := ((cκ.comp (continuous_id.div_const h)).mul P.continuous).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => h * Φ (x / h) * P.derivative.eval x) volume 0 R :=
    ((continuous_const.mul (cΦ.comp (continuous_id.div_const h))).mul
      P.derivative.continuous).intervalIntegrable _ _
  rw [intervalIntegral.integral_add i1 i2] at parts
  have z : Φ (0 / h) = 0 := by rw [zero_div, hΦ]; exact intervalIntegral.integral_same
  rw [z, mul_zero, zero_mul, sub_zero] at parts
  rw [eq_sub_of_add_eq parts, hK]
  have t1 : ‖h * Φ (R / h) * P.eval R‖ ≤ h * (C * |P.eval R|) := by
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hh.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (bound _) (norm_nonneg _)) hh.le
  have t2 : ‖∫ x in (0 : ℝ)..R, h * Φ (x / h) * P.derivative.eval x‖ ≤ h * (C * D * |R|) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := h * (C * D))
      fun x hx => ?_).trans_eq ?_
    · rw [norm_mul, norm_mul, Real.norm_of_nonneg hh.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (bound _) (hD x (uIoc_subset_uIcc hx)) (norm_nonneg _) C0) hh.le
    · rw [sub_zero, mul_assoc]
  refine (norm_sub_le _ _).trans ((add_le_add t1 t2).trans_eq ?_)
  ring

/-- The oscillating kernel averages to `1/24` against an integrable continuous function. -/
private theorem tendsto_integral_kernel {G : ℝ → ℝ} (cG : Continuous G)
    (iG : IntegrableOn G (Ioi 0)) :
    Tendsto (fun h => ∫ x in Ioi 0, (midpointKernel (x / h) - 1 / 24) * G x)
      (𝓝[>] 0) (𝓝 0) := by
  have small : ∀ t, ‖midpointKernel t - 1 / 24‖ ≤ 1 := by
    intro t
    have := midpointKernel_le t
    have := midpointKernel_nonneg t
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have cκ : ∀ h : ℝ, Continuous fun x => midpointKernel (x / h) - 1 / 24 := fun h =>
    (continuous_midpointKernel.comp (continuous_id.div_const h)).sub continuous_const
  rw [Metric.tendsto_nhds]
  intro ε ε0
  -- cut off the tail
  have tail : Tendsto (fun R => ∫ x in Ioi R, ‖G x‖) atTop (𝓝 0) := by
    have l := (intervalIntegral_tendsto_integral_Ioi 0 iG.norm tendsto_id).const_sub
      (∫ x in Ioi 0, ‖G x‖)
    rw [sub_self] at l
    refine l.congr' ((eventually_ge_atTop 0).mono fun R hR => ?_)
    rw [id_eq, ← intervalIntegral.integral_Ioi_sub_Ioi iG.norm hR, sub_sub_cancel]
  obtain ⟨R, hR, R0⟩ := ((tail.eventually_lt_const (show (0 : ℝ) < ε / 3 by positivity)).and
    (eventually_gt_atTop (0 : ℝ))).exists
  -- replace the function by a polynomial
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 R G cG.continuousOn
    (ε / (3 * R)) (by positivity)
  filter_upwards [(tendsto_integral_kernel_polynomial P R).eventually
    (Metric.ball_mem_nhds 0 (show (0 : ℝ) < ε / 3 by positivity))] with h hPh
  rw [dist_zero_right] at hPh
  rw [dist_zero_right]
  have int : IntegrableOn (fun x => (midpointKernel (x / h) - 1 / 24) * G x) (Ioi 0) :=
    iG.bdd_mul (c := 1) (cκ h).aestronglyMeasurable (ae_of_all _ fun x => small _)
  have split := intervalIntegral.integral_interval_add_Ioi int (int.mono_set (Ioi_subset_Ioi R0.le))
  have far : ‖∫ x in Ioi R, (midpointKernel (x / h) - 1 / 24) * G x‖ < ε / 3 := by
    refine (norm_integral_le_of_norm_le (iG.mono_set (Ioi_subset_Ioi R0.le)).norm
      (ae_of_all _ fun x => ?_)).trans_lt hR
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (small _)
  have i1 : IntervalIntegrable (fun x => (midpointKernel (x / h) - 1 / 24) * P.eval x)
      volume 0 R := ((cκ h).mul P.continuous).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => (midpointKernel (x / h) - 1 / 24) * (G x - P.eval x))
      volume 0 R := ((cκ h).mul (cG.sub P.continuous)).intervalIntegrable _ _
  have near : ‖∫ x in (0 : ℝ)..R, (midpointKernel (x / h) - 1 / 24) * (G x - P.eval x)‖
      ≤ ε / 3 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (3 * R))
      fun x hx => ?_).trans_eq ?_
    · rw [uIoc_of_le R0.le] at hx
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (small _)).trans ?_
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact (hP x (Ioc_subset_Icc_self hx)).le
    · rw [sub_zero, abs_of_pos R0]
      have := R0.ne'
      field_simp
  have e : ∫ x in (0 : ℝ)..R, (midpointKernel (x / h) - 1 / 24) * G x
      = (∫ x in (0 : ℝ)..R, (midpointKernel (x / h) - 1 / 24) * P.eval x)
        + ∫ x in (0 : ℝ)..R, (midpointKernel (x / h) - 1 / 24) * (G x - P.eval x) := by
    rw [← intervalIntegral.integral_add i1 i2]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  rw [← split, e]
  refine (norm_add_le _ _).trans_lt ?_
  have := (norm_add_le (∫ x in (0 : ℝ)..R, (midpointKernel (x / h) - 1 / 24) * P.eval x)
    (∫ x in (0 : ℝ)..R, (midpointKernel (x / h) - 1 / 24) * (G x - P.eval x)))
  linarith

/-- The derivative of an integrable function with integrable second derivative tends to `0`. -/
private theorem tendsto_deriv_atTop_zero (d1 : ∀ x, HasDerivAt F (F' x) x)
    (d2 : ∀ x, HasDerivAt F' (F'' x) x) (c : Continuous F'')
    (i0 : IntegrableOn F (Ioi 0)) (i2 : IntegrableOn F'' (Ioi 0)) :
    Tendsto F' atTop (𝓝 0) := by
  have lim := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun x _ => d2 x) i2
  set L := limUnder atTop F'
  suffices L = 0 from this ▸ lim
  -- the values at the midpoints tend to zero, so their differences do
  have z : Tendsto (fun n : ℕ => F (n + 1 / 2)) atTop (𝓝 0) := by
    have s := (summable_midpoints one_pos d1 d2 c i0 i2).tendsto_atTop_zero
    simpa only [one_mul] using s
  have diff := (z.comp (tendsto_add_atTop_nat 1)).sub z
  rw [sub_zero] at diff
  have mvt : ∀ n : ℕ, ∃ t ∈ Ioo ((n : ℝ) + 1 / 2) (((n + 1 : ℕ) : ℝ) + 1 / 2),
      F' t = F (((n + 1 : ℕ) : ℝ) + 1 / 2) - F (n + 1 / 2) := by
    intro n
    have lt : (n : ℝ) + 1 / 2 < ((n + 1 : ℕ) : ℝ) + 1 / 2 := by
      push_cast
      linarith
    obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_slope F F' lt
      (fun x _ => (d1 x).continuousAt.continuousWithinAt) fun x _ => d1 x
    refine ⟨t, ht, ?_⟩
    have one : ((n + 1 : ℕ) : ℝ) + 1 / 2 - (n + 1 / 2) = 1 := by
      push_cast
      ring
    rw [e, one, div_one]
  choose t ht e using mvt
  have tt : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith [(ht n).1]) tendsto_natCast_atTop_atTop
  exact tendsto_nhds_unique (lim.comp tt) (diff.congr fun n => (e n).symm)

/-- **The midpoint rule to second order**: `(∑ h F(h(n + ½)) - ∫F)/h² → F'(0)/24`. -/
theorem tendsto_tsum_midpoints_sub_integral_div (d1 : ∀ x, HasDerivAt F (F' x) x)
    (d2 : ∀ x, HasDerivAt F' (F'' x) x) (c : Continuous F'')
    (i0 : IntegrableOn F (Ioi 0)) (i2 : IntegrableOn F'' (Ioi 0)) :
    Tendsto (fun h => ((∑' n : ℕ, h * F (h * (n + 1 / 2))) - ∫ x in Ioi 0, F x) / h ^ 2)
      (𝓝[>] 0) (𝓝 (F' 0 / 24)) := by
  have total : ∫ x in Ioi 0, F'' x = 0 - F' 0 :=
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => d2 x) i2
      (tendsto_deriv_atTop_zero d1 d2 c i0 i2)
  have l := ((tendsto_integral_kernel c i2).add_const ((1 / 24) * ∫ x in Ioi 0, F'' x)).neg
  have v : -(0 + 1 / 24 * ∫ x in Ioi 0, F'' x) = F' 0 / 24 := by
    rw [total]
    ring
  rw [v] at l
  refine l.congr' (eventually_mem_nhdsWithin.mono fun h (hh : 0 < h) => ?_)
  have split : ∫ x in Ioi 0, (midpointKernel (x / h) - 1 / 24) * F'' x
      = (∫ x in Ioi 0, midpointKernel (x / h) * F'' x) - 1 / 24 * ∫ x in Ioi 0, F'' x := by
    rw [← integral_const_mul, ← integral_sub (integrableOn_kernel_mul h i2) (i2.const_mul _)]
    simp only [sub_mul]
  beta_reduce
  rw [tsum_midpoints_sub_integral hh d1 d2 c i0 i2, split, sub_add_cancel, neg_div,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hh.ne')]

end PhysicsMath.Mathematics
