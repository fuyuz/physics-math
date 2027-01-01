module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import PhysicsMath.Mathematics.BoundedIntervalConvergence
public import PhysicsMath.Mathematics.TriangleGauge

/-!
# The periodic solution for curves that approach a triangle

For the smooth curves of `TriangleGauge.lean`, with the gauge `g_n`, and a number `ε` with
`0 < ε < 1/√3` let `v_n` be the positive periodic solution of `v' = 1 - K v` of
`ConvexGauge.lean`. For `n → ∞` and numbers `ε_n → ε`

* `ε_n ∫ μ_n → 3 log ((1 + √3 ε)/(1 - √3 ε)) = 6 artanh (√3 ε)`,
* `∫ v_n μ_n → 3√3/(2ε)`,

where the integrals are over the whole circle. For large `n` the weight `μ_n` is concentrated near
the corners. But `e^{∫K}` can be written without the second derivative of `g_n`, as
`(g + ε g') g(0)²/g³ · exp (ε ∫ (g² + g'²)/(g (g + ε g')))`, and this is bounded for all `n` and
converges between two corners. Pure mathematics; no physical assumption is used.

## Main results
- `tendsto_integral_gaugeWeight_triangleGauge`
- `tendsto_integral_mul_gaugeWeight_triangleGauge`
-/

@[expose] public section

open Filter Function MeasureTheory Real Set
open scoped Topology

namespace PhysicsMath.Mathematics

/-! ### Bounds that do not depend on `n` -/

section Bounds

variable {n ε κ x : ℝ}

/-- The parameters `n` and `ε` for which the bounds hold. -/
private structure Good (κ n ε : ℝ) : Prop where
  pos : 0 < κ
  one_le : 1 ≤ n
  eps_pos : 0 < ε
  eps_le : √3 * ε ≤ 1 - κ

private theorem one_le_sqrt_three : 1 ≤ √3 := one_le_sqrt.2 (by norm_num)

private theorem Good.isConvexGauge (h : Good κ n ε) : IsConvexGauge (triangleGauge n) :=
  isConvexGauge_triangleGauge (zero_lt_one.trans_le h.one_le)

private theorem Good.abs_deriv_le (h : Good κ n ε) (x : ℝ) :
    |deriv (triangleGauge n) x| ≤ √3 * triangleGauge n x :=
  (abs_deriv_triangleGauge_lt (zero_lt_one.trans_le h.one_le) x).le

private theorem Good.abs_eps_mul_le (h : Good κ n ε) (x : ℝ) :
    |ε * deriv (triangleGauge n) x| ≤ (1 - κ) * triangleGauge n x := by
  rw [abs_mul, abs_of_pos h.eps_pos]
  refine (mul_le_mul_of_nonneg_left (h.abs_deriv_le x) h.eps_pos.le).trans ?_
  rw [← mul_assoc, mul_comm ε]
  exact mul_le_mul_of_nonneg_right h.eps_le (h.isConvexGauge.pos x).le

private theorem Good.le_add (h : Good κ n ε) (x : ℝ) :
    κ * triangleGauge n x ≤ triangleGauge n x + ε * deriv (triangleGauge n) x := by
  linarith [neg_le_of_abs_le (h.abs_eps_mul_le x)]

private theorem Good.add_pos (h : Good κ n ε) (x : ℝ) :
    0 < triangleGauge n x + ε * deriv (triangleGauge n) x :=
  (mul_pos h.pos (h.isConvexGauge.pos x)).trans_le (h.le_add x)

private theorem Good.add_le (h : Good κ n ε) (x : ℝ) :
    triangleGauge n x + ε * deriv (triangleGauge n) x ≤ 2 * triangleGauge n x := by
  have h1 := le_of_abs_le (h.abs_eps_mul_le x)
  have h2 := mul_pos h.pos (h.isConvexGauge.pos x)
  linarith

private theorem decay_nonneg (h : Good κ n ε) (x : ℝ) : 0 ≤ gaugeDecay (triangleGauge n) ε x :=
  div_nonneg (by positivity) (mul_pos (h.isConvexGauge.pos x) (h.add_pos x)).le

private theorem decay_le (h : Good κ n ε) (x : ℝ) : gaugeDecay (triangleGauge n) ε x ≤ 4 / κ := by
  have hg := h.isConvexGauge.pos x
  rw [gaugeDecay, div_le_div_iff₀ (mul_pos hg (h.add_pos x)) h.pos]
  have h1 : deriv (triangleGauge n) x ^ 2 ≤ 3 * triangleGauge n x ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) (h.abs_deriv_le x) 2
    rwa [sq_abs, mul_pow, sq_sqrt (by norm_num)] at this
  have h2 := mul_le_mul_of_nonneg_left (h.le_add x) hg.le
  have h3 := mul_le_mul_of_nonneg_right h1 h.pos.le
  linarith

private theorem length_le : 2 * π / 3 ≤ 3 := by linarith [pi_le_four]

private theorem half_le (hx : x ∈ Icc 0 (2 * π / 3)) : 1 / 2 ≤ cos (x - π / 3) := by
  rw [← cos_pi_div_three, ← cos_abs (x - π / 3)]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos])
    (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)

private theorem Good.half_le (h : Good κ n ε) (hx : x ∈ Icc 0 (2 * π / 3)) :
    1 / 2 ≤ triangleGauge n x :=
  (Mathematics.half_le hx).trans (le_triangleGauge (zero_lt_one.trans_le h.one_le) x)

private theorem zero_mem : (0 : ℝ) ∈ Icc 0 (2 * π / 3) := ⟨le_rfl, by positivity⟩

private theorem end_mem : 2 * π / 3 ∈ Icc 0 (2 * π / 3) := ⟨by positivity, le_rfl⟩

private theorem Good.integral_decay (h : Good κ n ε) (hx : x ∈ Icc 0 (2 * π / 3)) :
    0 ≤ ε * ∫ y in 0..x, gaugeDecay (triangleGauge n) ε y
      ∧ ε * ∫ y in 0..x, gaugeDecay (triangleGauge n) ε y ≤ 12 / κ := by
  have h1 : 0 ≤ ∫ y in 0..x, gaugeDecay (triangleGauge n) ε y :=
    intervalIntegral.integral_nonneg hx.1 fun y _ => decay_nonneg h y
  refine ⟨mul_nonneg h.eps_pos.le h1, ?_⟩
  have h2 := intervalIntegral.integral_mono_on (μ := volume) hx.1
    ((h.isConvexGauge.continuous_gaugeDecay h.add_pos).intervalIntegrable _ _)
    intervalIntegrable_const fun y _ => decay_le h y
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h2
  have h3 : ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_right one_le_sqrt_three h.eps_pos.le
    linarith [h.eps_le, h.pos]
  have h4 := mul_le_mul_of_nonneg_right (hx.2.trans length_le) (div_pos four_pos h.pos).le
  calc ε * ∫ y in 0..x, gaugeDecay (triangleGauge n) ε y
      ≤ 1 * ∫ y in 0..x, gaugeDecay (triangleGauge n) ε y := mul_le_mul_of_nonneg_right h3 h1
    _ ≤ 3 * (4 / κ) := by linarith
    _ = 12 / κ := by ring

private theorem Good.exp_phase (h : Good κ n ε) (x : ℝ) :
    exp (periodicPhase (gaugeRate (triangleGauge n) ε) x)
      = (triangleGauge n x + ε * deriv (triangleGauge n) x) * triangleGauge n 0 ^ 2
        / triangleGauge n x ^ 3 * exp (ε * ∫ y in 0..x, gaugeDecay (triangleGauge n) ε y) :=
  h.isConvexGauge.exp_periodicPhase_gaugeRate h.add_pos
    (deriv_triangleGauge_zero (zero_lt_one.trans_le h.one_le).ne') x

private theorem Good.exp_phase_le (h : Good κ n ε) (hx : x ∈ Icc 0 (2 * π / 3)) :
    exp (periodicPhase (gaugeRate (triangleGauge n) ε) x) ≤ 72 * exp (12 / κ) := by
  have h1 := h.half_le hx
  have h2 := h.isConvexGauge.pos x
  rw [h.exp_phase]
  refine mul_le_mul ?_ (exp_le_exp.2 (h.integral_decay hx).2) (exp_pos _).le (by norm_num)
  rw [div_le_iff₀ (pow_pos h2 3)]
  have h3 : triangleGauge n 0 ^ 2 ≤ 9 := by
    nlinarith [triangleGauge_le h.one_le 0, h.isConvexGauge.pos 0]
  have h4 : 1 / 4 ≤ triangleGauge n x ^ 2 := by nlinarith
  calc _ ≤ 2 * triangleGauge n x * 9 := mul_le_mul (h.add_le x) h3 (sq_nonneg _) (by positivity)
    _ ≤ 72 * triangleGauge n x ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left h4 h2.le]

private theorem Good.le_exp_phase (h : Good κ n ε) (hx : x ∈ Icc 0 (2 * π / 3)) :
    κ / 36 ≤ exp (periodicPhase (gaugeRate (triangleGauge n) ε) x) := by
  have h2 := h.isConvexGauge.pos x
  have h1 : κ / 36 ≤ (triangleGauge n x + ε * deriv (triangleGauge n) x) * triangleGauge n 0 ^ 2
      / triangleGauge n x ^ 3 := by
    rw [le_div_iff₀ (pow_pos h2 3)]
    have h3 : 1 / 4 ≤ triangleGauge n 0 ^ 2 := by nlinarith [h.half_le zero_mem]
    have h4 : triangleGauge n x ^ 2 ≤ 9 := by nlinarith [triangleGauge_le h.one_le x]
    have h5 := mul_pos h.pos h2
    calc κ / 36 * triangleGauge n x ^ 3 = κ * triangleGauge n x * triangleGauge n x ^ 2 / 36 := by
          ring
      _ ≤ κ * triangleGauge n x * (1 / 4) := by
          linarith [mul_le_mul_of_nonneg_left h4 h5.le]
      _ ≤ _ := mul_le_mul (h.le_add x) h3 (by norm_num) (h.add_pos x).le
  rw [h.exp_phase]
  exact h1.trans (le_mul_of_one_le_right ((by linarith [h.pos] : 0 ≤ κ / 36).trans h1)
    (one_le_exp (h.integral_decay hx).1))

private theorem Good.solution_le (h : Good κ n ε) {v : ℝ → ℝ}
    (hv : IsGaugeSolution (triangleGauge n) ε (2 * π / 3) v) (hx : x ∈ Icc 0 (2 * π / 3)) :
    v x ≤ (v 0 + 216 * exp (12 / κ)) * (36 / κ) := by
  have hc := continuous_exp_periodicPhase (h.isConvexGauge.continuous_gaugeRate h.add_pos)
  have h1 : periodicWeight (gaugeRate (triangleGauge n) ε) x ≤ 216 * exp (12 / κ) := by
    have h2 := intervalIntegral.integral_mono_on (μ := volume) hx.1 (hc.intervalIntegrable _ _)
      intervalIntegrable_const fun y hy => h.exp_phase_le ⟨hy.1, hy.2.trans hx.2⟩
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h2
    have h3 := mul_le_mul_of_nonneg_right (hx.2.trans length_le)
      (by positivity : 0 ≤ 72 * exp (12 / κ))
    rw [periodicWeight]
    linarith
  have h2 := mul_le_mul_of_nonneg_left (h.le_exp_phase hx) (hv.pos x).le
  rw [hv.mul_exp_eq h.isConvexGauge h.add_pos] at h2
  have := h.pos
  rw [mul_div_assoc', le_div_iff₀ this]
  linarith

end Bounds

/-! ### The limits -/

section Limits

variable {ι : Type*} {l : Filter ι} {N E : ι → ℝ} {ε x : ℝ}

private theorem eventually_good (hN : Tendsto N l atTop) (hE : Tendsto E l (𝓝 ε)) (h0 : 0 < ε)
    (h1 : √3 * ε < 1) : ∀ᶠ i in l, Good ((1 - √3 * ε) / 2) (N i) (E i) := by
  have h2 := (hE.const_mul √3).eventually_le_const
    (by linarith : √3 * ε < 1 - (1 - √3 * ε) / 2)
  filter_upwards [hN.eventually_ge_atTop 1, hE.eventually_const_lt h0, h2] with i a b c
  exact ⟨by linarith, a, b, c⟩

/-- Between two corners the limit of `g + ε g'` is positive. -/
private theorem limit_pos (h0 : 0 < ε) (h1 : √3 * ε < 1) (hx : x ∈ Icc 0 (2 * π / 3)) :
    0 < cos (x - π / 3) - ε * sin (x - π / 3) := by
  have h2 := half_le hx
  have h3 : sin (x - π / 3) ≤ √3 * cos (x - π / 3) := by
    have h4 := cos_nonneg_of_neg_pi_div_two_le_of_le (x := x - π / 3 + π / 6)
      (by linarith [hx.1, pi_pos]) (by linarith [hx.2])
    rw [cos_add, cos_pi_div_six, sin_pi_div_six] at h4
    linarith
  have h5 := mul_le_mul_of_nonneg_left h3 h0.le
  have h6 := mul_lt_mul_of_pos_right h1 (by linarith : 0 < cos (x - π / 3))
  linarith

private theorem hasDerivAt_sin_shift (x : ℝ) :
    HasDerivAt (fun x => sin (x - π / 3)) (cos (x - π / 3)) x :=
  (((hasDerivAt_id' x).sub_const (π / 3)).sin).congr_deriv (mul_one _)

private theorem hasDerivAt_cos_shift (x : ℝ) :
    HasDerivAt (fun x => cos (x - π / 3)) (-sin (x - π / 3)) x :=
  (((hasDerivAt_id' x).sub_const (π / 3)).cos).congr_deriv (mul_one _)

private theorem sin_start : sin (0 - π / 3) = -(√3 / 2) := by
  rw [zero_sub, sin_neg, sin_pi_div_three]

private theorem cos_start : cos (0 - π / 3) = 1 / 2 := by
  rw [zero_sub, cos_neg, cos_pi_div_three]

private theorem end_sub : 2 * π / 3 - π / 3 = π / 3 := by ring

/-- The integral of the limit of `gaugeDecay`. -/
private theorem exp_integral_limit (h0 : 0 < ε) (h1 : √3 * ε < 1)
    (hx : x ∈ Icc 0 (2 * π / 3)) :
    exp (ε * ∫ y in 0..x, (cos (y - π / 3) * (cos (y - π / 3) - ε * sin (y - π / 3)))⁻¹)
      = (1 + √3 * ε) * (cos (x - π / 3) / (cos (x - π / 3) - ε * sin (x - π / 3))) := by
  have hc : ∀ y ∈ uIcc 0 x, 0 < cos (y - π / 3)
      ∧ 0 < cos (y - π / 3) - ε * sin (y - π / 3) := fun y hy => by
    rw [uIcc_of_le hx.1] at hy
    have hy' : y ∈ Icc 0 (2 * π / 3) := ⟨hy.1, hy.2.trans hx.2⟩
    exact ⟨by linarith [half_le hy'], limit_pos h0 h1 hy'⟩
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (f := fun y => log (cos (y - π / 3)) - log (cos (y - π / 3) - ε * sin (y - π / 3)))
    (f' := fun y => ε * (cos (y - π / 3) * (cos (y - π / 3) - ε * sin (y - π / 3)))⁻¹)
    (fun y hy => by
      obtain ⟨p1, p2⟩ := hc y hy
      refine (((hasDerivAt_cos_shift y).log p1.ne').fun_sub (((hasDerivAt_cos_shift y).fun_sub
        ((hasDerivAt_sin_shift y).const_mul ε)).log p2.ne')).congr_deriv ?_
      have := p1.ne'
      have := p2.ne'
      have h3 := sin_sq_add_cos_sq (y - π / 3)
      generalize cos (y - π / 3) = c at *
      generalize sin (y - π / 3) = s at *
      generalize hw : c - ε * s = w at *
      field_simp
      linear_combination s * hw + ε * h3)
    (ContinuousOn.intervalIntegrable (ContinuousOn.mul (by fun_prop) (ContinuousOn.inv₀
      (by fun_prop) fun y hy => (mul_pos (hc y hy).1 (hc y hy).2).ne')))
  obtain ⟨p1, p2⟩ := hc x right_mem_uIcc
  have h3 : 0 < 1 / 2 - ε * -(√3 / 2) := by
    have := mul_pos h0 (sqrt_pos.2 (by norm_num : (0 : ℝ) < 3))
    linarith
  rw [← intervalIntegral.integral_const_mul, h2, sin_start, cos_start, exp_sub, exp_sub, exp_sub,
    exp_log p1, exp_log p2, exp_log h3, exp_log (by norm_num)]
  have := p2.ne'
  field_simp
  ring

variable [l.IsCountablyGenerated] (hN : Tendsto N l atTop) (hE : Tendsto E l (𝓝 ε)) (h0 : 0 < ε)
  (h1 : √3 * ε < 1)
include hN hE h0 h1

private theorem tendsto_exp_integral_decay (hx : x ∈ Icc 0 (2 * π / 3)) :
    Tendsto (fun i => exp (E i * ∫ y in 0..x, gaugeDecay (triangleGauge (N i)) (E i) y)) l
      (𝓝 ((1 + √3 * ε) * (cos (x - π / 3) / (cos (x - π / 3) - ε * sin (x - π / 3))))) := by
  have hgood := eventually_good hN hE h0 h1
  rw [← exp_integral_limit h0 h1 hx]
  refine (continuous_exp.tendsto _).comp (hE.mul (tendsto_intervalIntegral_of_bounded
    (C := 4 / ((1 - √3 * ε) / 2)) hx.1
    (hgood.mono fun i h => h.isConvexGauge.continuous_gaugeDecay h.add_pos)
    (hgood.mono fun i h y _ => ?_) fun y hy => ?_))
  · rw [abs_of_nonneg (decay_nonneg h y)]
    exact decay_le h y
  · have hy' : y ∈ Ioo 0 (2 * π / 3) := ⟨hy.1, hy.2.trans_le hx.2⟩
    have h2 := half_le (Ioo_subset_Icc_self hy')
    have h3 := limit_pos h0 h1 (Ioo_subset_Icc_self hy')
    have h4 := (tendsto_triangleGauge (Ioo_subset_Icc_self hy')).comp hN
    have h5 := (tendsto_deriv_triangleGauge hy').comp hN
    have h6 := ((h4.pow 2).add (h5.pow 2)).div (h4.mul (h4.add (hE.mul h5)))
      (mul_pos (by linarith) (by linarith)).ne'
    rw [neg_sq, cos_sq_add_sin_sq, mul_neg, ← sub_eq_add_neg, one_div] at h6
    exact h6.congr fun i => by simp only [gaugeDecay, Function.comp_apply, Pi.div_apply]

/-- The limit of `e^{∫K}` between two corners. -/
private theorem tendsto_exp_phase (hx : x ∈ Ioo 0 (2 * π / 3)) :
    Tendsto (fun i => exp (periodicPhase (gaugeRate (triangleGauge (N i)) (E i)) x)) l
      (𝓝 ((1 + √3 * ε) / 4 * (cos (x - π / 3) ^ 2)⁻¹)) := by
  have hx' := Ioo_subset_Icc_self hx
  have h2 := half_le hx'
  have h3 := limit_pos h0 h1 hx'
  have h4 := (tendsto_triangleGauge hx').comp hN
  have h5 := (tendsto_deriv_triangleGauge hx).comp hN
  have h6 := (tendsto_triangleGauge zero_mem).comp hN
  have h7 := (((h4.add (hE.mul h5)).mul (h6.pow 2)).div (h4.pow 3)
    (pow_pos (by linarith) 3).ne').mul (tendsto_exp_integral_decay hN hE h0 h1 hx')
  rw [cos_start, mul_neg, ← sub_eq_add_neg] at h7
  refine (h7.congr' ((eventually_good hN hE h0 h1).mono fun i h => (h.exp_phase x).symm)).trans_eq
    (congrArg 𝓝 ?_)
  have h8 : cos (x - π / 3) ≠ 0 := by linarith
  have h9 := h3.ne'
  generalize cos (x - π / 3) = c at *
  generalize c - ε * sin (x - π / 3) = w at *
  field_simp
  ring

/-- The limit of `e^{∫K}` over one side. -/
private theorem tendsto_exp_phase_end :
    Tendsto (fun i => exp (periodicPhase (gaugeRate (triangleGauge (N i)) (E i)) (2 * π / 3))) l
      (𝓝 ((1 + √3 * ε) / (1 - √3 * ε))) := by
  have h2 := tendsto_exp_integral_decay hN hE h0 h1 end_mem
  rw [end_sub, cos_pi_div_three, sin_pi_div_three] at h2
  refine (h2.congr' ((eventually_good hN hE h0 h1).mono fun i h => ?_)).trans_eq (congrArg 𝓝 ?_)
  · have hn := (zero_lt_one.trans_le h.one_le).ne'
    have hp := periodic_triangleGauge (N i)
    have := (h.isConvexGauge.pos 0).ne'
    rw [h.exp_phase, hp.eq, (periodic_deriv hp).eq, deriv_triangleGauge_zero hn]
    field_simp
    ring
  · have h3 : 1 - √3 * ε ≠ 0 := by linarith
    have h4 : 1 / 2 - ε * (√3 / 2) ≠ 0 := by linarith
    field_simp

/-- The limit of `∫ e^{∫K}`. -/
private theorem tendsto_periodicWeight (hx : x ∈ Icc 0 (2 * π / 3)) :
    Tendsto (fun i => periodicWeight (gaugeRate (triangleGauge (N i)) (E i)) x) l
      (𝓝 ((1 + √3 * ε) / 4 * (sin (x - π / 3) / cos (x - π / 3) + √3))) := by
  have hgood := eventually_good hN hE h0 h1
  have h2 := tendsto_intervalIntegral_of_bounded (l := l)
    (F := fun i x => exp (periodicPhase (gaugeRate (triangleGauge (N i)) (E i)) x))
    (C := 72 * exp (12 / ((1 - √3 * ε) / 2))) hx.1
    (hgood.mono fun i h => continuous_exp_periodicPhase
      (h.isConvexGauge.continuous_gaugeRate h.add_pos))
    (hgood.mono fun i h y hy => by
      rw [abs_of_pos (exp_pos _)]
      exact h.exp_phase_le ⟨hy.1, hy.2.trans hx.2⟩)
    fun y hy => tendsto_exp_phase hN hE h0 h1 ⟨hy.1, hy.2.trans_le hx.2⟩
  refine h2.trans_eq (congrArg 𝓝 ?_)
  have hc : ∀ y ∈ uIcc 0 x, cos (y - π / 3) ≠ 0 := fun y hy => by
    rw [uIcc_of_le hx.1] at hy
    linarith [half_le ⟨hy.1, hy.2.trans hx.2⟩]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y => sin (y - π / 3) / cos (y - π / 3))
    (f' := fun y => (cos (y - π / 3) ^ 2)⁻¹) (fun y hy => by
      refine ((hasDerivAt_sin_shift y).fun_div (hasDerivAt_cos_shift y) (hc y hy)).congr_deriv ?_
      rw [mul_neg, sub_neg_eq_add, ← pow_two, ← pow_two, cos_sq_add_sin_sq, one_div])
    (ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (by fun_prop) fun y hy =>
      pow_ne_zero 2 (hc y hy))), sin_start, cos_start]
  ring

variable {v : ι → ℝ → ℝ}
  (hv : ∀ᶠ i in l, IsGaugeSolution (triangleGauge (N i)) (E i) (2 * π / 3) (v i))
include hv

/-- The limit of the solution at the corners. -/
private theorem tendsto_solution_zero :
    Tendsto (fun i => v i 0) l (𝓝 ((1 - √3 * ε) * (1 + √3 * ε) / (4 * ε))) := by
  have h2 := tendsto_periodicWeight hN hE h0 h1 end_mem
  have h3 := (tendsto_exp_phase_end hN hE h0 h1).sub_const 1
  have h4 : 1 - √3 * ε ≠ 0 := by linarith
  have hs : √3 ≠ 0 := (sqrt_pos.2 (by norm_num)).ne'
  have h5 : (1 + √3 * ε) / (1 - √3 * ε) - 1 = 2 * (√3 * ε) / (1 - √3 * ε) := by
    field_simp
    ring
  rw [h5] at h3
  refine ((h2.div h3 (div_ne_zero (by positivity) h4)).congr' ?_).trans_eq (congrArg 𝓝 ?_)
  · filter_upwards [eventually_good hN hE h0 h1, hv] with i h hi
    have h6 := hi.mul_exp_eq h.isConvexGauge h.add_pos (2 * π / 3)
    rw [hi.periodic.eq] at h6
    have h7 := periodicWeight_pos (h.isConvexGauge.continuous_gaugeRate h.add_pos)
      (by positivity : 0 < 2 * π / 3)
    refine (div_eq_iff fun h8 => h7.ne' ?_).2 (by linarith)
    linear_combination v i 0 * h8 - h6
  · rw [end_sub, cos_pi_div_three, sin_pi_div_three]
    field_simp
    ring

/-- The limit of the solution between two corners. -/
private theorem tendsto_solution (hx : x ∈ Ioo 0 (2 * π / 3)) :
    Tendsto (fun i => v i x) l
      (𝓝 (cos (x - π / 3) * (cos (x - π / 3) / ε + sin (x - π / 3)))) := by
  have hc : cos (x - π / 3) ≠ 0 := by linarith [half_le (Ioo_subset_Icc_self hx)]
  have h2 : 1 + √3 * ε ≠ 0 := by positivity
  refine ((((tendsto_solution_zero hN hE h0 h1 hv).add (tendsto_periodicWeight hN hE h0 h1
    (Ioo_subset_Icc_self hx))).div (tendsto_exp_phase hN hE h0 h1 hx)
      (by positivity)).congr' ?_).trans_eq (congrArg 𝓝 ?_)
  · filter_upwards [eventually_good hN hE h0 h1, hv] with i h hi
    exact (eq_div_of_mul_eq (exp_ne_zero _) (hi.mul_exp_eq h.isConvexGauge h.add_pos x)).symm
  · generalize cos (x - π / 3) = c at *
    field_simp
    ring

/-- The limit of `∫ (1 + 2 v g'/g)` over one side. -/
private theorem tendsto_integral_solution :
    Tendsto (fun i => ∫ x in 0..2 * π / 3,
        (1 + 2 * (deriv (triangleGauge (N i)) x / triangleGauge (N i) x) * v i x)) l
      (𝓝 (√3 / 2)) := by
  have hgood := eventually_good hN hE h0 h1
  set κ := (1 - √3 * ε) / 2 with hκ
  set C := (1 - √3 * ε) * (1 + √3 * ε) / (4 * ε) + 1 with hC
  have h2 := tendsto_intervalIntegral_of_bounded (l := l)
    (F := fun i x => 1 + 2 * (deriv (triangleGauge (N i)) x / triangleGauge (N i) x) * v i x)
    (f := fun x => 1 - 2 * sin (x - π / 3) * (cos (x - π / 3) / ε + sin (x - π / 3)))
    (C := 1 + 2 * √3 * ((C + 216 * exp (12 / κ)) * (36 / κ))) end_mem.1
    (by
      filter_upwards [hgood, hv] with i h hi
      have := h.isConvexGauge.continuous_div
      have := hi.continuous
      fun_prop)
    (by
      filter_upwards [hgood, hv, (tendsto_solution_zero hN hE h0 h1 hv).eventually_le_const
        (lt_add_one _)] with i h hi hi0 x hx
      have hg := h.isConvexGauge.pos x
      have h3 := (h.solution_le hi hx).trans (mul_le_mul_of_nonneg_right
        (add_le_add_left hi0 _) (div_pos (by norm_num : (0 : ℝ) < 36) h.pos).le)
      have h4 : |deriv (triangleGauge (N i)) x / triangleGauge (N i) x| ≤ √3 := by
        rw [abs_div, abs_of_pos hg, div_le_iff₀ hg]
        exact h.abs_deriv_le x
      refine (abs_add_le _ _).trans ?_
      rw [abs_one, abs_mul, abs_mul, abs_two, abs_of_pos (hi.pos x)]
      exact add_le_add_right (mul_le_mul (mul_le_mul_of_nonneg_left h4 two_pos.le) h3
        (hi.pos x).le (by positivity)) _)
    fun x hx => by
      have hx' := Ioo_subset_Icc_self hx
      have hc : cos (x - π / 3) ≠ 0 := by linarith [half_le hx']
      refine ((((((tendsto_deriv_triangleGauge hx).comp hN).div
        ((tendsto_triangleGauge hx').comp hN) hc).const_mul 2).mul
        (tendsto_solution hN hE h0 h1 hv hx)).const_add 1).trans_eq (congrArg 𝓝 ?_)
      generalize cos (x - π / 3) = c at *
      field_simp
      ring
  refine h2.trans_eq (congrArg 𝓝 ?_)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => sin (x - π / 3) * cos (x - π / 3) - sin (x - π / 3) ^ 2 / ε) (fun x _ => by
      refine (((hasDerivAt_sin_shift x).fun_mul (hasDerivAt_cos_shift x)).fun_sub
        (((hasDerivAt_sin_shift x).fun_pow 2).div_const ε)).congr_deriv ?_
      push_cast
      linear_combination sin_sq_add_cos_sq (x - π / 3))
    (Continuous.intervalIntegrable (by fun_prop) _ _), sin_start, cos_start, end_sub,
    sin_pi_div_three, cos_pi_div_three]
  ring

end Limits

/-- The integral over the circle of a function with the period `2π/3`. -/
private theorem integral_two_pi_eq {f : ℝ → ℝ} (hf : Continuous f)
    (hp : Periodic f (2 * π / 3)) :
    ∫ x in 0..2 * π, f x = 3 * ∫ x in 0..2 * π / 3, f x := by
  have h := hp.intervalIntegral_add_zsmul_eq 3 0 fun _ _ => hf.intervalIntegrable _ _
  rw [zero_add, zero_add, zsmul_eq_mul, zsmul_eq_mul] at h
  push_cast at h
  rwa [mul_div_cancel₀ _ (three_ne_zero : (3 : ℝ) ≠ 0)] at h

section Theorems

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {N E : ι → ℝ} {ε : ℝ}

/-- **The limit of the integral of the weight**: `ε_n ∫ μ_n → 6 artanh (√3 ε)`. -/
theorem tendsto_integral_gaugeWeight_triangleGauge (hN : Tendsto N l atTop)
    (hE : Tendsto E l (𝓝 ε)) (h0 : 0 < ε) (h1 : √3 * ε < 1) :
    Tendsto (fun i => E i * ∫ x in 0..2 * π, gaugeWeight (triangleGauge (N i)) (E i) x) l
      (𝓝 (6 * artanh (√3 * ε))) := by
  have e : 6 * artanh (√3 * ε) = 3 * log ((1 + √3 * ε) / (1 - √3 * ε)) := by
    rw [artanh_eq_half_log ⟨by linarith [mul_nonneg (sqrt_nonneg 3) h0.le], h1.le⟩]
    ring
  rw [e]
  have h2 := (((tendsto_exp_phase_end hN hE h0 h1).log
    (div_pos (by positivity) (by linarith)).ne').const_mul 3)
  refine h2.congr' ((eventually_good hN hE h0 h1).mono fun i h => ?_)
  have hp := periodic_triangleGauge (N i)
  simp only
  rw [log_exp, periodicPhase, h.isConvexGauge.integral_gaugeRate h.add_pos hp,
    integral_two_pi_eq (h.isConvexGauge.continuous_gaugeWeight h.add_pos)
      (periodic_gaugeWeight hp _)]
  ring

/-- **The limit of the integral of `v μ`**: `∫ v_n μ_n → 3√3/(2ε)`. -/
theorem tendsto_integral_mul_gaugeWeight_triangleGauge (hN : Tendsto N l atTop)
    (hE : Tendsto E l (𝓝 ε)) (h0 : 0 < ε) (h1 : √3 * ε < 1) {v : ι → ℝ → ℝ}
    (hv : ∀ᶠ i in l, IsGaugeSolution (triangleGauge (N i)) (E i) (2 * π / 3) (v i)) :
    Tendsto (fun i => ∫ x in 0..2 * π, v i x * gaugeWeight (triangleGauge (N i)) (E i) x) l
      (𝓝 (3 * √3 / (2 * ε))) := by
  have h2 := ((tendsto_integral_solution hN hE h0 h1 hv).const_mul 3).div hE h0.ne'
  refine (h2.congr' ?_).trans_eq (congrArg 𝓝 (by field_simp))
  filter_upwards [eventually_good hN hE h0 h1, hv] with i h hi
  have hp := periodic_gaugeWeight (periodic_triangleGauge (N i)) (E i)
  have hc := h.isConvexGauge.continuous_gaugeWeight h.add_pos
  have := hi.continuous
  rw [Pi.div_apply, ← hi.integral_mul_weight h.isConvexGauge h.add_pos,
    integral_two_pi_eq (by fun_prop) (fun x => by simp only [hp x, hi.periodic x])]
  have := h.eps_pos.ne'
  field_simp

end Theorems

end PhysicsMath.Mathematics
