module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The equation `z' = (μ + iω) z - b |z|² z`

The explicit solution for a complex unknown and `b ≥ 0`, its uniqueness and its behaviour for large
times. Pure analysis; no physical assumption is used.

## Main results
- `hasDerivAt_cubicSolution`, `eq_cubicSolution`: the solution of the initial value problem
- `norm_sq_cubicSolution`: `|z(t)|² = |z₀|² e^{2μt} / (1 + 2b |z₀|² ∫₀ᵗ e^{2μs} ds)`
- `tendsto_cubicSolution_zero`: for `μ ≤ 0` and `b > 0` it tends to `0`
- `tendsto_cubicSolution_cycle`: for `μ > 0` and `z₀ ≠ 0` it approaches the circle of radius
  `√(μ/b)`, with a definite phase
-/

@[expose] public section

open Set Filter Complex
open scoped Topology

namespace PhysicsMath.Mathematics

/-- The right-hand side `(μ + iω) z - b |z|² z`. -/
noncomputable def cubicField (μ ω b : ℝ) (z : ℂ) : ℂ := (μ + ω * I) * z - b * ‖z‖ ^ 2 * z

/-- The integral `∫₀ᵗ e^{2μs} ds`. -/
noncomputable def expSquareIntegral (μ t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, Real.exp (2 * μ * s)

/-- The solution `z₀ e^{(μ+iω)t} / √(1 + 2b|z₀|² ∫₀ᵗ e^{2μs} ds)`. -/
noncomputable def cubicSolution (μ ω b : ℝ) (z₀ : ℂ) (t : ℝ) : ℂ :=
  z₀ * exp ((μ + ω * I) * t)
    / (√(1 + 2 * b * ‖z₀‖ ^ 2 * expSquareIntegral μ t) : ℝ)

variable {μ ω b : ℝ} {z₀ : ℂ} {t : ℝ}

theorem expSquareIntegral_nonneg (ht : 0 ≤ t) : 0 ≤ expSquareIntegral μ t :=
  intervalIntegral.integral_nonneg ht fun _ _ => (Real.exp_pos _).le

private theorem denom_pos (hb : 0 ≤ b) (ht : 0 ≤ t) :
    0 < 1 + 2 * b * ‖z₀‖ ^ 2 * expSquareIntegral μ t := by
  have := expSquareIntegral_nonneg (μ := μ) ht
  positivity

@[simp]
theorem cubicSolution_zero : cubicSolution μ ω b z₀ 0 = z₀ := by
  simp [cubicSolution, expSquareIntegral]

private theorem norm_exp_sq : ‖exp ((μ + ω * I) * t)‖ ^ 2 = Real.exp (2 * μ * t) := by
  rw [norm_exp, ← Real.exp_natCast_mul]
  congr 1
  simp [mul_re]
  ring

/-- The squared modulus of the solution. -/
theorem norm_sq_cubicSolution (hb : 0 ≤ b) (ht : 0 ≤ t) :
    ‖cubicSolution μ ω b z₀ t‖ ^ 2 = ‖z₀‖ ^ 2 * Real.exp (2 * μ * t)
      / (1 + 2 * b * ‖z₀‖ ^ 2 * expSquareIntegral μ t) := by
  rw [cubicSolution, norm_div, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow, mul_pow, norm_exp_sq, Real.sq_sqrt (denom_pos hb ht).le]

/-- The explicit function solves the equation at all times `t ≥ 0`. -/
theorem hasDerivAt_cubicSolution (hb : 0 ≤ b) (ht : 0 ≤ t) :
    HasDerivAt (cubicSolution μ ω b z₀) (cubicField μ ω b (cubicSolution μ ω b z₀ t)) t := by
  have hE : HasDerivAt (expSquareIntegral μ) (Real.exp (2 * μ * t)) t :=
    (Continuous.integral_hasStrictDerivAt (by fun_prop) 0 t).hasDerivAt
  have hD := (hE.const_mul (2 * b * ‖z₀‖ ^ 2)).const_add 1
  have hpos := denom_pos (μ := μ) (z₀ := z₀) hb ht
  have hS := (hD.sqrt hpos.ne').ofReal_comp
  have hN : HasDerivAt (fun s : ℝ => z₀ * exp ((μ + ω * I) * s))
      (z₀ * (exp ((μ + ω * I) * t) * (μ + ω * I))) t := by
    have h := ((hasDerivAt_id (t : ℂ)).const_mul (μ + ω * I)).cexp.comp_ofReal
    simpa using h.const_mul z₀
  have hs0 : (√(1 + 2 * b * ‖z₀‖ ^ 2 * expSquareIntegral μ t) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  refine (hN.div hS hs0).congr_deriv ?_
  have hs2 : (√(1 + 2 * b * ‖z₀‖ ^ 2 * expSquareIntegral μ t) : ℂ) ^ 2
      = ((1 + 2 * b * ‖z₀‖ ^ 2 * expSquareIntegral μ t : ℝ) : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt hpos.le]
  have hn : (‖cubicSolution μ ω b z₀ t‖ : ℂ) ^ 2
      = ((‖z₀‖ ^ 2 * Real.exp (2 * μ * t) : ℝ) : ℂ)
        / (√(1 + 2 * b * ‖z₀‖ ^ 2 * expSquareIntegral μ t) : ℂ) ^ 2 := by
    rw [hs2, ← ofReal_pow, norm_sq_cubicSolution hb ht, ofReal_div]
  rw [cubicField, hn, cubicSolution]
  simp only [ofReal_div, ofReal_mul, ofReal_pow, ofReal_ofNat]
  field_simp

/-- The right-hand side is continuously differentiable as a function of the real variables. -/
theorem contDiff_cubicField : ContDiff ℝ 1 (cubicField μ ω b) := by
  have h : ContDiff ℝ 1 fun z : ℂ => ((‖z‖ ^ 2 : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ)
  simp only [ofReal_pow] at h
  exact (contDiff_const.mul contDiff_id).sub ((contDiff_const.mul h).mul contDiff_id)

/-- **The solution of the initial value problem is unique** for `t ≥ 0`. -/
theorem eq_cubicSolution (hb : 0 ≤ b) {w : ℝ → ℂ}
    (hw : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w (cubicField μ ω b (w t)) (Ici 0) t)
    (ht : 0 ≤ t) : w t = cubicSolution μ ω b (w 0) t := by
  set z := cubicSolution μ ω b (w 0) with hz
  have hwc : ContinuousOn w (Icc 0 t) := fun s hs =>
    (hw s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hzc : ContinuousOn z (Icc 0 t) := fun s hs =>
    (hasDerivAt_cubicSolution hb hs.1).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hwc
  obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hzc
  obtain ⟨L, hL⟩ := (contDiff_cubicField (μ := μ) (ω := ω) (b := b)).locallyLipschitz
    |>.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0 : ℂ) (max M N))
  have h := ODE_solution_unique_of_mem_Icc_right (v := fun _ => cubicField μ ω b)
    (s := fun _ => Metric.closedBall (0 : ℂ) (max M N)) (K := L) (f := w) (g := z)
    (a := 0) (b := t) (fun _ _ => hL) hwc
    (fun s hs => (hw s hs.1).mono (Ici_subset_Ici.mpr hs.1))
    (fun s hs => mem_closedBall_zero_iff.mpr
      ((hM s (Ico_subset_Icc_self hs)).trans (le_max_left _ _))) hzc
    (fun s hs => (hasDerivAt_cubicSolution hb hs.1).hasDerivWithinAt)
    (fun s hs => mem_closedBall_zero_iff.mpr
      ((hN s (Ico_subset_Icc_self hs)).trans (le_max_right _ _)))
    (by rw [hz, cubicSolution_zero])
  exact h ⟨ht, le_rfl⟩

private theorem expSquareIntegral_eq (hμ : μ ≠ 0) :
    expSquareIntegral μ t = (Real.exp (2 * μ * t) - 1) / (2 * μ) := by
  rw [expSquareIntegral, intervalIntegral.integral_comp_mul_left _ (mul_ne_zero two_ne_zero hμ),
    integral_exp, mul_zero, Real.exp_zero, smul_eq_mul, inv_mul_eq_div]

/-- **For `μ ≤ 0` and `b > 0` every solution tends to rest.** -/
theorem tendsto_cubicSolution_zero (hμ : μ ≤ 0) (hb : 0 < b) :
    Tendsto (cubicSolution μ ω b z₀) atTop (𝓝 0) := by
  have key : ∀ t : ℝ, 0 < t → ‖cubicSolution μ ω b z₀ t‖ ^ 2 ≤ (2 * b)⁻¹ / t := fun t ht => by
    have hE : t * Real.exp (2 * μ * t) ≤ expSquareIntegral μ t := by
      have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht.le
        (f := fun _ => Real.exp (2 * μ * t)) (g := fun s => Real.exp (2 * μ * s))
        intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _)
        fun s hs => Real.exp_le_exp.mpr (by nlinarith [hs.2])
      simpa [expSquareIntegral] using h
    rw [norm_sq_cubicSolution hb.le ht.le, div_le_iff₀ (denom_pos hb.le ht.le), div_mul_eq_mul_div,
      le_div_iff₀ ht, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hE (show 0 ≤ 2 * b * ‖z₀‖ ^ 2 by positivity)
    nlinarith
  have h0 : Tendsto (fun t => √((2 * b)⁻¹ / t)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (2 * b)⁻¹)).div_atTop (tendsto_id (α := ℝ))
    simpa using h.sqrt
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact Real.le_sqrt_of_sq_le (key t ht)

/-- **For `μ > 0` every solution that does not start at rest approaches the periodic solution**
`√(μ/b) (z₀/|z₀|) e^{iωt}`. -/
theorem tendsto_cubicSolution_cycle (hμ : 0 < μ) (hb : 0 < b) (hz : z₀ ≠ 0) :
    Tendsto (fun t : ℝ => cubicSolution μ ω b z₀ t
      - (√(μ / b) : ℝ) * (z₀ / (‖z₀‖ : ℝ)) * exp (ω * I * t)) atTop (𝓝 0) := by
  set c : ℝ := ‖z₀‖ ^ 2 with hc
  have hc0 : 0 < c := by
    have := norm_pos_iff.mpr hz
    positivity
  -- the modulus of the solution divided by `|z₀|`
  set a : ℝ → ℝ := fun t =>
    Real.exp (μ * t) / √(1 + 2 * b * c * expSquareIntegral μ t) with ha
  have hlim : Tendsto a atTop (𝓝 (√(μ / b) / ‖z₀‖)) := by
    have h1 : Tendsto (fun t => Real.exp (-(2 * μ * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by positivity))
    have h2 : Tendsto (fun t => (√(Real.exp (-(2 * μ * t))
        + b * c / μ * (1 - Real.exp (-(2 * μ * t)))))⁻¹) atTop
        (𝓝 (√(0 + b * c / μ * (1 - 0)))⁻¹) :=
      ((h1.add ((h1.const_sub 1).const_mul _)).sqrt).inv₀
        (by rw [zero_add, sub_zero, mul_one]; positivity)
    have h3 : (√(0 + b * c / μ * (1 - 0)))⁻¹ = √(μ / b) / ‖z₀‖ := by
      rw [zero_add, sub_zero, mul_one, ← Real.sqrt_inv, inv_div, ← div_div, hc,
        Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    rw [h3] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have hd : 0 < 1 + 2 * b * c * expSquareIntegral μ t := denom_pos hb.le ht
    have he : Real.exp (μ * t) = √(Real.exp (2 * μ * t)) := by
      rw [show 2 * μ * t = μ * t + μ * t by ring, Real.exp_add,
        Real.sqrt_mul_self (Real.exp_pos _).le]
    have h4 : Real.exp (-(2 * μ * t)) + b * c / μ * (1 - Real.exp (-(2 * μ * t)))
        = (1 + 2 * b * c * expSquareIntegral μ t) / Real.exp (2 * μ * t) := by
      rw [expSquareIntegral_eq hμ.ne', Real.exp_neg]
      field_simp
    rw [h4, Real.sqrt_div hd.le, inv_div, ha, ← he]
  have h5 : Tendsto (fun t : ℝ => ((a t - √(μ / b) / ‖z₀‖ : ℝ) : ℂ) * (z₀ * exp (ω * I * t)))
      atTop (𝓝 0) := by
    have h6 : Tendsto (fun t => a t - √(μ / b) / ‖z₀‖) atTop (𝓝 0) := by
      simpa using hlim.sub_const (√(μ / b) / ‖z₀‖)
    refine squeeze_zero_norm (a := fun t => |a t - √(μ / b) / ‖z₀‖| * ‖z₀‖) (fun t => ?_) ?_
    · have h1 : ‖exp (ω * I * t)‖ = 1 := by
        rw [show (ω : ℂ) * I * t = ((ω * t : ℝ) : ℂ) * I by push_cast; ring,
          norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, h1, mul_one]
    · simpa using h6.abs.mul_const ‖z₀‖
  refine h5.congr fun t => ?_
  have he : exp ((μ + ω * I) * t) = (Real.exp (μ * t) : ℂ) * exp (ω * I * t) := by
    rw [ofReal_exp, ← exp_add]
    push_cast
    ring_nf
  rw [cubicSolution, he, ha, ← hc]
  push_cast
  ring

end PhysicsMath.Mathematics
