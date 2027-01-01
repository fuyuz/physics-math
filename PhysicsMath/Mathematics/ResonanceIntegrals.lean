module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The integrals `∫₀¹ x^{2k}/(z - x²) dx`

These integrals decide the dispersion relations of waves in a gas of particles whose velocities
along the wave fill the interval `[-1, 1]`. Pure mathematics; no physical assumption is used.

## Main definitions
- `resonanceIntegral k z`, for complex `z`
- `resonance k r`, for real `r`

## Main results
- `mul_resonanceIntegral`: `z I_k = 1/(2k + 1) + I_{k+1}`
- `im_eq_zero_of_mul_resonanceIntegral_eq_one`
- `resonance_one_sq`: `I₁(s²) = (s/2) log((s+1)/(s-1)) - 1` for `s > 1`
- `resonance_one_neg_sq`: `I₁(-σ²) = σ arctan(1/σ) - 1`
- `strictAntiOn_resonance`, `tendsto_mul_resonance_one`, `tendsto_resonance_one_nhdsGT`
- `existsUnique_resonance_one_eq`: `I₁` takes every positive value exactly once on `(1, ∞)`
- `one_sub_mul_arctan_inv_eq_integral`
- `strictMonoOn_inv_resonance_one_sub`: `1/I₁(r) - g r` increases on `(1, ∞)` for `g < 3`
-/

@[expose] public section

open Real MeasureTheory Set Filter intervalIntegral
open scoped Real Topology

namespace PhysicsMath.Mathematics

/-- `I_k(z) = ∫₀¹ x^{2k}/(z - x²) dx` for a complex `z`. -/
noncomputable def resonanceIntegral (k : ℕ) (z : ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (2 * k) / (z - (x : ℂ) ^ 2)

/-- `I_k(r) = ∫₀¹ x^{2k}/(r - x²) dx` for a real `r`. -/
noncomputable def resonance (k : ℕ) (r : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, x ^ (2 * k) / (r - x ^ 2)

theorem resonanceIntegral_ofReal (k : ℕ) (r : ℝ) :
    resonanceIntegral k r = (resonance k r : ℂ) := by
  rw [resonanceIntegral, resonance, ← intervalIntegral.integral_ofReal]
  push_cast
  rfl

section Complex

variable {z : ℂ}

theorem continuousOn_resonance_integrand (hz : ∀ x ∈ Icc (0 : ℝ) 1, z ≠ (x : ℂ) ^ 2) (k : ℕ) :
    ContinuousOn (fun x : ℝ => (x : ℂ) ^ (2 * k) / (z - (x : ℂ) ^ 2)) (uIcc 0 1) := by
  rw [uIcc_of_le zero_le_one]
  exact ((Complex.continuous_ofReal.pow _).continuousOn).div
    ((continuous_const.sub (Complex.continuous_ofReal.pow _)).continuousOn)
    fun x hx => sub_ne_zero.2 (hz x hx)

/-- `z I_k(z) = 1/(2k + 1) + I_{k+1}(z)` off the cut. -/
theorem mul_resonanceIntegral (hz : ∀ x ∈ Icc (0 : ℝ) 1, z ≠ (x : ℂ) ^ 2) (k : ℕ) :
    z * resonanceIntegral k z = 1 / (2 * k + 1) + resonanceIntegral (k + 1) z := by
  have hp : ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (2 * k) = 1 / (2 * k + 1) := by
    simp only [← Complex.ofReal_pow]
    rw [intervalIntegral.integral_ofReal, integral_pow, one_pow, zero_pow (by omega), sub_zero]
    push_cast
    rfl
  have e : ∀ x ∈ uIcc (0 : ℝ) 1, z * ((x : ℂ) ^ (2 * k) / (z - (x : ℂ) ^ 2))
      = (x : ℂ) ^ (2 * k) + (x : ℂ) ^ (2 * (k + 1)) / (z - (x : ℂ) ^ 2) := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have := sub_ne_zero.2 (hz x hx)
    field_simp
    ring
  rw [resonanceIntegral, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_congr e, intervalIntegral.integral_add, hp, resonanceIntegral]
  · exact (Complex.continuous_ofReal.pow _).intervalIntegrable _ _
  · exact (continuousOn_resonance_integrand hz _).intervalIntegrable

/-- A solution of `F I₁(z) = 1` with a real `F` is real: off the real axis the imaginary part of
`I₁` does not vanish. -/
theorem im_eq_zero_of_mul_resonanceIntegral_eq_one
    (hz : ∀ x ∈ Icc (0 : ℝ) 1, z ≠ (x : ℂ) ^ 2) {F : ℝ}
    (h : (F : ℂ) * resonanceIntegral 1 z = 1) : z.im = 0 := by
  by_contra him
  have hF : F ≠ 0 := by
    rintro rfl
    simp at h
  have hint := (continuousOn_resonance_integrand hz 1).intervalIntegrable
    (μ := volume)
  have hI : (resonanceIntegral 1 z).im = 0 := by
    have := congrArg Complex.im h
    rw [Complex.im_ofReal_mul, Complex.one_im] at this
    exact (mul_eq_zero.1 this).resolve_left hF
  have e : ∀ x ∈ uIcc (0 : ℝ) 1, ((x : ℂ) ^ (2 * 1) / (z - (x : ℂ) ^ 2)).im
      = -z.im * (x ^ 2 / Complex.normSq (z - (x : ℂ) ^ 2)) := by
    intro x _
    rw [mul_one, ← Complex.ofReal_pow, Complex.div_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, zero_div, zero_sub, Complex.sub_im, Complex.ofReal_im, sub_zero]
    ring
  have him1 : (resonanceIntegral 1 z).im
      = -z.im * ∫ x in (0 : ℝ)..1, x ^ 2 / Complex.normSq (z - (x : ℂ) ^ 2) := by
    rw [resonanceIntegral]
    have := Complex.imCLM.intervalIntegral_comp_comm hint
    simp only [Complex.imCLM_apply] at this
    rw [← this, intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul]
  have hc : ContinuousOn (fun x : ℝ => x ^ 2 / Complex.normSq (z - (x : ℂ) ^ 2)) (Icc 0 1) :=
    ((continuous_pow 2).continuousOn).div
      (Complex.continuous_normSq.comp
        (continuous_const.sub (Complex.continuous_ofReal.pow 2))).continuousOn
      fun x hx => (Complex.normSq_pos.2 (sub_ne_zero.2 (hz x hx))).ne'
  have hpos : 0 < ∫ x in (0 : ℝ)..1, x ^ 2 / Complex.normSq (z - (x : ℂ) ^ 2) := by
    refine integral_pos zero_lt_one hc (fun x _ => div_nonneg (sq_nonneg _)
      (Complex.normSq_nonneg _)) ⟨1, right_mem_Icc.2 zero_le_one, ?_⟩
    exact div_pos (by norm_num)
      (Complex.normSq_pos.2 (sub_ne_zero.2 (hz 1 (right_mem_Icc.2 zero_le_one))))
  rw [him1] at hI
  exact mul_ne_zero (neg_ne_zero.2 him) hpos.ne' hI

end Complex

/-! ### Real arguments above the cut -/

variable {r s σ : ℝ}

theorem continuousOn_resonance_real (hr : 1 < r) (k : ℕ) :
    ContinuousOn (fun x : ℝ => x ^ (2 * k) / (r - x ^ 2)) (Icc 0 1) :=
  ((continuous_pow _).continuousOn).div ((continuous_const.sub (continuous_pow 2)).continuousOn)
    fun x hx => by
      have : x ^ 2 ≤ 1 := pow_le_one₀ hx.1 hx.2
      exact (by linarith : 0 < r - x ^ 2).ne'

theorem intervalIntegrable_resonance (hr : 1 < r) (k : ℕ) :
    IntervalIntegrable (fun x : ℝ => x ^ (2 * k) / (r - x ^ 2)) volume 0 1 :=
  (continuousOn_resonance_real hr k).intervalIntegrable_of_Icc zero_le_one

/-- `r I_k(r) = 1/(2k + 1) + I_{k+1}(r)` for `r > 1`. -/
theorem mul_resonance (hr : 1 < r) (k : ℕ) :
    r * resonance k r = 1 / (2 * k + 1) + resonance (k + 1) r := by
  have h := mul_resonanceIntegral (z := (r : ℂ)) (fun x hx => by
    have : x ^ 2 ≤ 1 := pow_le_one₀ hx.1 hx.2
    exact_mod_cast (by linarith : r ≠ x ^ 2)) k
  rw [resonanceIntegral_ofReal, resonanceIntegral_ofReal] at h
  apply Complex.ofReal_injective
  push_cast
  exact h

theorem resonance_pos (hr : 1 < r) (k : ℕ) : 0 < resonance k r := by
  refine integral_pos zero_lt_one (continuousOn_resonance_real hr k) (fun x hx => ?_)
    ⟨1, right_mem_Icc.2 zero_le_one, ?_⟩
  · have : x ^ 2 ≤ 1 := pow_le_one₀ hx.1.le hx.2
    exact div_nonneg (pow_nonneg hx.1.le _) (by linarith)
  · rw [one_pow, one_pow]
    exact div_pos one_pos (by linarith)

/-- `I_k` decreases above the cut. -/
theorem strictAntiOn_resonance (k : ℕ) : StrictAntiOn (resonance k) (Ioi 1) := by
  intro a (ha : 1 < a) b (hb : 1 < b) hab
  have key : ∀ x ∈ Icc (0 : ℝ) 1, x ^ (2 * k) / (b - x ^ 2) ≤ x ^ (2 * k) / (a - x ^ 2) := by
    intro x hx
    have : x ^ 2 ≤ 1 := pow_le_one₀ hx.1 hx.2
    exact div_le_div_of_nonneg_left (pow_nonneg hx.1 _) (by linarith) (by linarith)
  refine integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (continuousOn_resonance_real hb k) (continuousOn_resonance_real ha k)
    (fun x hx => key x (Ioc_subset_Icc_self hx)) ⟨1, right_mem_Icc.2 zero_le_one, ?_⟩
  rw [one_pow, one_pow]
  exact div_lt_div_of_pos_left one_pos (by linarith) (by linarith)

/-- **The closed form**: `I₁(s²) = (s/2) log((s+1)/(s-1)) - 1` for `s > 1`. -/
theorem resonance_one_sq (hs : 1 < s) :
    resonance 1 (s ^ 2) = s / 2 * log ((s + 1) / (s - 1)) - 1 := by
  have h : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun x => s / 2 * (log (s + x) - log (s - x)) - x) (x ^ (2 * 1) / (s ^ 2 - x ^ 2)) x := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have h1 : s + x ≠ 0 := by linarith [hx.1]
    have h2 : s - x ≠ 0 := by linarith [hx.2]
    have h3 : s ^ 2 - x ^ 2 ≠ 0 := by
      rw [sq_sub_sq]
      exact mul_ne_zero h1 h2
    refine (((((hasDerivAt_id' x).const_add s).log h1).sub
      (((hasDerivAt_id' x).const_sub s).log h2)).const_mul (s / 2)).sub
        (hasDerivAt_id' x) |>.congr_deriv ?_
    field_simp
    ring
  have hr : 1 < s ^ 2 := by nlinarith
  rw [resonance, integral_eq_sub_of_hasDerivAt h (intervalIntegrable_resonance hr 1),
    log_div (by linarith) (by linarith)]
  simp

theorem continuousOn_resonance_one : ContinuousOn (resonance 1) (Ioi 1) := by
  have h : ContinuousOn (fun r => √r / 2 * log ((√r + 1) / (√r - 1)) - 1) (Ioi 1) := by
    have hs : ∀ r ∈ Ioi (1 : ℝ), 1 < √r := fun r hr => by
      rw [lt_sqrt zero_le_one, one_pow]
      exact hr
    have h1 : ContinuousOn (fun r => (√r + 1) / (√r - 1)) (Ioi 1) :=
      (continuous_sqrt.add continuous_const).continuousOn.div
        (continuous_sqrt.sub continuous_const).continuousOn
        fun r hr => (sub_pos.2 (hs r hr)).ne'
    refine ((continuous_sqrt.div_const 2).continuousOn.mul (h1.log fun r hr => ?_)).sub
      continuousOn_const
    exact (div_pos (by linarith [hs r hr]) (sub_pos.2 (hs r hr))).ne'
  refine h.congr fun r (hr : 1 < r) => ?_
  have h1 : 1 < √r := by
    rw [lt_sqrt zero_le_one, one_pow]
    exact hr
  have h2 := resonance_one_sq h1
  rwa [sq_sqrt (by linarith)] at h2

/-- `r I₁(r) → 1/3` for `r → ∞`. -/
theorem tendsto_mul_resonance_one : Tendsto (fun r => r * resonance 1 r) atTop (𝓝 (1 / 3)) := by
  have h2 : Tendsto (resonance 2) atTop (𝓝 0) := by
    have hb : Tendsto (fun r : ℝ => (r - 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
    · filter_upwards [eventually_gt_atTop 1] with r hr using (resonance_pos hr 2).le
    · filter_upwards [eventually_gt_atTop 1] with r hr
      have h := integral_mono_on zero_le_one (intervalIntegrable_resonance hr 2)
        (intervalIntegrable_const (μ := volume) (c := (r - 1)⁻¹)) fun x hx => by
          have h1 : x ^ 2 ≤ 1 := pow_le_one₀ hx.1 hx.2
          rw [inv_eq_one_div]
          exact div_le_div₀ zero_le_one (pow_le_one₀ hx.1 hx.2) (by linarith) (by linarith)
      simpa [resonance] using h
  have h := h2.const_add (1 / 3 : ℝ)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with r hr
  rw [mul_resonance hr]
  norm_num

theorem tendsto_resonance_one_atTop : Tendsto (resonance 1) atTop (𝓝 0) := by
  have h := tendsto_mul_resonance_one.mul tendsto_inv_atTop_zero
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [mul_comm r, mul_inv_cancel_right₀ hr.ne']

/-- `I₁` diverges at the edge of the cut. -/
theorem tendsto_resonance_one_nhdsGT : Tendsto (resonance 1) (𝓝[>] 1) atTop := by
  have hlim : Tendsto (fun r : ℝ => 1 / 8 * log (1 + (r - 1)⁻¹)) (𝓝[>] 1) atTop := by
    have h1 : Tendsto (fun r : ℝ => r - 1) (𝓝[>] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hc : Continuous fun r : ℝ => r - 1 := continuous_id.sub continuous_const
        simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
        exact sub_pos.2 hr
    exact (tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 1
      h1.inv_tendsto_nhdsGT_zero)).const_mul_atTop (by norm_num)
  refine tendsto_atTop_mono' _ ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
  have hd : ∀ x ∈ uIcc (1 / 2 : ℝ) 1, HasDerivAt (fun x => -(1 / 8) * log (r - 1 + 2 * (1 - x)))
      ((1 / 4) / (r - 1 + 2 * (1 - x))) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    have h0 : r - 1 + 2 * (1 - x) ≠ 0 := by linarith [hx.2]
    refine ((((hasDerivAt_id' x).const_sub 1).const_mul 2).const_add (r - 1) |>.log h0
      |>.const_mul (-(1 / 8))).congr_deriv ?_
    field_simp
    ring
  have hg : ContinuousOn (fun x : ℝ => (1 / 4) / (r - 1 + 2 * (1 - x))) (Icc (1 / 2) 1) :=
    continuousOn_const.div (by fun_prop) fun x hx => by
      exact (by linarith [hx.2] : 0 < r - 1 + 2 * (1 - x)).ne'
  have hgi := hg.intervalIntegrable_of_Icc (μ := volume) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hf := intervalIntegrable_resonance hr 1
  have hsub : uIcc (1 / 2 : ℝ) 1 ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc (by norm_num) le_rfl
  have step1 : ∫ x in (1 / 2 : ℝ)..1, (1 / 4) / (r - 1 + 2 * (1 - x))
      ≤ ∫ x in (1 / 2 : ℝ)..1, x ^ (2 * 1) / (r - x ^ 2) := by
    refine integral_mono_on (by norm_num) hgi (hf.mono_set hsub) fun x hx => ?_
    have h1 : x ^ 2 ≤ 1 := pow_le_one₀ (by linarith [hx.1]) hx.2
    refine div_le_div₀ (pow_nonneg (by linarith [hx.1]) _) ?_ ?_ ?_
    · nlinarith [hx.1]
    · nlinarith [hx.1, hx.2]
    · nlinarith [sq_nonneg (1 - x)]
  have step2 : ∫ x in (1 / 2 : ℝ)..1, x ^ (2 * 1) / (r - x ^ 2) ≤ resonance 1 r := by
    refine integral_mono_interval (by norm_num) (by norm_num) le_rfl ?_ hf
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx => ?_)
    have h1 : x ^ 2 ≤ 1 := pow_le_one₀ hx.1.le hx.2
    exact div_nonneg (pow_nonneg hx.1.le _) (by linarith)
  refine le_trans ?_ (step1.trans step2)
  rw [integral_eq_sub_of_hasDerivAt hd hgi]
  have h0 : (0 : ℝ) < r - 1 := sub_pos.2 hr
  have e : r - 1 + 2 * (1 - 1 / 2) = (r - 1) * (1 + (r - 1)⁻¹) := by
    field_simp
    ring
  rw [e, log_mul h0.ne' (by positivity)]
  norm_num
  linarith

/-- `I₁` takes every positive value exactly once above the cut. -/
theorem existsUnique_resonance_one_eq {y : ℝ} (hy : 0 < y) :
    ∃! r, 1 < r ∧ resonance 1 r = y := by
  obtain ⟨a, ha, ha1⟩ := ((tendsto_resonance_one_nhdsGT.eventually_ge_atTop y).and
    self_mem_nhdsWithin).exists
  obtain ⟨b, hb, hba⟩ := ((tendsto_resonance_one_atTop.eventually_le_const hy).and
    (eventually_gt_atTop a)).exists
  have ha1' : 1 < a := ha1
  have hsub : Icc a b ⊆ Ioi 1 := fun x hx => ha1'.trans_le hx.1
  obtain ⟨r, hr, h⟩ := intermediate_value_Icc' hba.le (continuousOn_resonance_one.mono hsub)
    ⟨hb, ha⟩
  exact ⟨r, ⟨hsub hr, h⟩, fun q hq =>
    (strictAntiOn_resonance 1).injOn hq.1 (hsub hr) (hq.2.trans h.symm)⟩

/-! ### Negative arguments -/

/-- `I₁(-σ²) = σ arctan(1/σ) - 1`. -/
theorem resonance_one_neg_sq (hσ : σ ≠ 0) :
    resonance 1 (-σ ^ 2) = σ * arctan σ⁻¹ - 1 := by
  have h : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x => σ * arctan (x / σ) - x)
      (x ^ (2 * 1) / (-σ ^ 2 - x ^ 2)) x := by
    intro x _
    refine ((((hasDerivAt_id' x).div_const σ).arctan.const_mul σ).sub
      (hasDerivAt_id' x)).congr_deriv ?_
    have h1 : σ ^ 2 + x ^ 2 ≠ 0 := by positivity
    rw [show -σ ^ 2 - x ^ 2 = -(σ ^ 2 + x ^ 2) by ring]
    field_simp
    ring
  have hi : IntervalIntegrable (fun x : ℝ => x ^ (2 * 1) / (-σ ^ 2 - x ^ 2)) volume 0 1 := by
    refine (Continuous.div (continuous_pow _) (continuous_const.sub (continuous_pow 2))
      fun x => ?_).intervalIntegrable _ _
    have : 0 < σ ^ 2 := by positivity
    exact (by linarith [sq_nonneg x] : -σ ^ 2 - x ^ 2 < 0).ne
  rw [resonance, integral_eq_sub_of_hasDerivAt h hi]
  simp [one_div]

/-- `1 - σ arctan(1/σ) = ∫₀¹ x²/(x² + σ²) dx`. -/
theorem one_sub_mul_arctan_inv_eq_integral (hσ : σ ≠ 0) :
    1 - σ * arctan σ⁻¹ = ∫ x in (0 : ℝ)..1, x ^ 2 / (x ^ 2 + σ ^ 2) := by
  have h : resonance 1 (-σ ^ 2) = -∫ x in (0 : ℝ)..1, x ^ 2 / (x ^ 2 + σ ^ 2) := by
    rw [resonance, ← intervalIntegral.integral_neg]
    refine integral_congr fun x _ => ?_
    rw [mul_one, show -σ ^ 2 - x ^ 2 = -(x ^ 2 + σ ^ 2) by ring, div_neg]
  rw [resonance_one_neg_sq hσ] at h
  linear_combination -h

/-! ### Two points above the cut -/

/-- Chebyshev's inequality for the weight `x²` and the increasing functions `1/(p - x²)` and
`1/(q - x²)`. -/
theorem three_mul_resonance_one_mul_le {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    3 * resonance 1 p * resonance 1 q
      ≤ ∫ x in (0 : ℝ)..1, x ^ 2 / ((p - x ^ 2) * (q - x ^ 2)) := by
  have den : ∀ {r : ℝ}, 1 < r → ∀ x ∈ Icc (0 : ℝ) 1, 0 < r - x ^ 2 := fun hr x hx => by
    have : x ^ 2 ≤ 1 := pow_le_one₀ hx.1 hx.2
    linarith
  set m := 3 * resonance 1 q with hm
  have hm0 : 0 < m := mul_pos three_pos (resonance_pos hq 1)
  -- `1/(q - x²)` takes the value `m`, its mean with the weight `3x²`, at `x² = t`
  set t := q - m⁻¹ with ht
  have htq : 0 < q - t := by
    rw [ht, sub_sub_cancel]
    exact inv_pos.2 hm0
  have hmq : m = (q - t)⁻¹ := by rw [ht, sub_sub_cancel, inv_inv]
  have hm1 : m ≤ (q - 1)⁻¹ := by
    have h := integral_mono_on zero_le_one (intervalIntegrable_resonance hq 1)
      (Continuous.intervalIntegrable (μ := volume)
        (show Continuous fun x : ℝ => x ^ 2 / (q - 1) by fun_prop) 0 1) fun x hx => by
        rw [mul_one]
        exact div_le_div_of_nonneg_left (sq_nonneg x) (by linarith)
          (by linarith [pow_le_one₀ (n := 2) hx.1 hx.2])
    rw [← resonance, intervalIntegral.integral_div, integral_pow] at h
    norm_num at h
    rw [show (1 : ℝ) / 3 / (q - 1) = (q - 1)⁻¹ / 3 by ring] at h
    rw [hm]
    linarith
  have ht1 : t ≤ 1 := by
    have := inv_anti₀ hm0 hm1
    rw [inv_inv] at this
    linarith
  have htp : 0 < p - t := by linarith
  have hi1 := intervalIntegrable_resonance hp 1
  have hi2 := intervalIntegrable_resonance hq 1
  have hi0 : IntervalIntegrable (fun x : ℝ => x ^ 2) volume 0 1 :=
    (continuous_pow 2).intervalIntegrable _ _
  have hK : IntervalIntegrable (fun x : ℝ => x ^ 2 / ((p - x ^ 2) * (q - x ^ 2))) volume 0 1 :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx =>
      (mul_pos (den hp x hx) (den hq x hx)).ne').intervalIntegrable_of_Icc zero_le_one
  have h0 : 0 ≤ ∫ x in (0 : ℝ)..1, (x ^ 2 / ((p - x ^ 2) * (q - x ^ 2))
      - m * (x ^ (2 * 1) / (p - x ^ 2)) - (p - t)⁻¹ * (x ^ (2 * 1) / (q - x ^ 2))
      + (p - t)⁻¹ * m * x ^ 2) := by
    refine integral_nonneg zero_le_one fun x hx => ?_
    have a1 := (den hp x hx).ne'
    have a2 := (den hq x hx).ne'
    have e : x ^ 2 / ((p - x ^ 2) * (q - x ^ 2)) - m * (x ^ (2 * 1) / (p - x ^ 2))
        - (p - t)⁻¹ * (x ^ (2 * 1) / (q - x ^ 2)) + (p - t)⁻¹ * m * x ^ 2
        = x ^ 2 * (x ^ 2 - t) ^ 2
          / ((p - x ^ 2) * (q - x ^ 2) * ((p - t) * (q - t))) := by
      rw [hmq]
      have := htp.ne'
      have := htq.ne'
      field_simp
      ring
    rw [e]
    exact div_nonneg (mul_nonneg (sq_nonneg x) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (den hp x hx).le (den hq x hx).le) (mul_nonneg htp.le htq.le))
  rw [integral_add ((hK.sub (hi1.const_mul _)).sub (hi2.const_mul _)) (hi0.const_mul _),
    integral_sub (hK.sub (hi1.const_mul _)) (hi2.const_mul _),
    integral_sub hK (hi1.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    ← resonance, ← resonance] at h0
  have e : m * resonance 1 p + (p - t)⁻¹ * resonance 1 q
      - (p - t)⁻¹ * m * ((1 ^ (2 + 1) - 0 ^ (2 + 1)) / ((2 : ℕ) + 1))
      = 3 * resonance 1 p * resonance 1 q := by
    rw [hm]
    norm_num
    ring
  linarith

/-- `1/I₁(r) - g r` increases above the cut for every slope `g < 3`. -/
theorem strictMonoOn_inv_resonance_one_sub {g : ℝ} (hg : g < 3) :
    StrictMonoOn (fun r => (resonance 1 r)⁻¹ - g * r) (Ioi 1) := by
  intro p (hp : 1 < p) q (hq : 1 < q) hpq
  have den : ∀ {r : ℝ}, 1 < r → ∀ x ∈ Icc (0 : ℝ) 1, 0 < r - x ^ 2 := fun hr x hx => by
    have : x ^ 2 ≤ 1 := pow_le_one₀ hx.1 hx.2
    linarith
  have hP := resonance_pos hp 1
  have hQ := resonance_pos hq 1
  have hdiff : resonance 1 p - resonance 1 q
      = (q - p) * ∫ x in (0 : ℝ)..1, x ^ 2 / ((p - x ^ 2) * (q - x ^ 2)) := by
    rw [resonance, resonance, ← integral_sub (intervalIntegrable_resonance hp 1)
      (intervalIntegrable_resonance hq 1), ← intervalIntegral.integral_const_mul]
    refine integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    have a1 := (den hp x hx).ne'
    have a2 := (den hq x hx).ne'
    field_simp
    ring
  have h := mul_le_mul_of_nonneg_left (three_mul_resonance_one_mul_le hp hq) (sub_pos.2 hpq).le
  rw [← hdiff] at h
  have h3 := mul_lt_mul_of_pos_left hg (mul_pos (sub_pos.2 hpq) (mul_pos hP hQ))
  have e : (resonance 1 q)⁻¹ - (resonance 1 p)⁻¹
      = (resonance 1 p - resonance 1 q) / (resonance 1 p * resonance 1 q) := by
    field_simp
  have key : g * (q - p) < (resonance 1 q)⁻¹ - (resonance 1 p)⁻¹ := by
    rw [e, lt_div_iff₀ (mul_pos hP hQ)]
    linarith
  dsimp only
  linarith

/-! ### The moments of `x/(s - x)` over `[-1, 1]` -/

/-- A complex number off `[-1, 1]` has its square off `[0, 1]`. -/
theorem sq_ne_sq_of_off_interval {s : ℂ} (hs : ∀ x ∈ Icc (-1 : ℝ) 1, s ≠ x) :
    ∀ x ∈ Icc (0 : ℝ) 1, s ^ 2 ≠ (x : ℂ) ^ 2 := by
  intro x hx h
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · exact hs x ⟨by linarith [hx.1], hx.2⟩ h
  · exact hs (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by rw [h, Complex.ofReal_neg])

/-- Folding an integral over `[-1, 1]` onto `[0, 1]`. -/
private theorem integral_fold {f : ℝ → ℂ} (hf : ContinuousOn f (Icc (-1) 1)) :
    ∫ x in (-1 : ℝ)..1, f x = ∫ x in (0 : ℝ)..1, (f x + f (-x)) := by
  have h1 : IntervalIntegrable f volume 0 1 :=
    (hf.mono (Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable_of_Icc zero_le_one
  have h2 : IntervalIntegrable f volume (-1) 0 :=
    (hf.mono (Icc_subset_Icc le_rfl (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
  have h3 : IntervalIntegrable (fun x => f (-x)) volume 0 1 := by
    have h := ((IntervalIntegrable.iff_comp_neg).1 h2).symm
    rwa [neg_zero, neg_neg] at h
  rw [intervalIntegral.integral_add h1 h3, intervalIntegral.integral_comp_neg, neg_zero, add_comm,
    intervalIntegral.integral_add_adjacent_intervals h2 h1]

section Moments

variable {s : ℂ} (hs : ∀ x ∈ Icc (-1 : ℝ) 1, s ≠ x)

include hs

theorem continuousOn_pow_div_sub (k : ℕ) :
    ContinuousOn (fun x : ℝ => (x : ℂ) ^ k / (s - x)) (Icc (-1) 1) :=
  (Complex.continuous_ofReal.pow k).continuousOn.div
    (continuous_const.sub Complex.continuous_ofReal).continuousOn
    fun x hx => sub_ne_zero.2 (hs x hx)

private theorem integral_pow_div_sub {k m : ℕ} {c : ℂ}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) ^ k / (s - x) + ((-x : ℝ) : ℂ) ^ k / (s - (-x : ℝ))
      = c * ((x : ℂ) ^ (2 * m) / (s ^ 2 - (x : ℂ) ^ 2))) :
    ∫ x in (-1 : ℝ)..1, (x : ℂ) ^ k / (s - x) = c * resonanceIntegral m (s ^ 2) := by
  rw [integral_fold (continuousOn_pow_div_sub hs k), resonanceIntegral,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx => h x ?_
  rwa [uIcc_of_le zero_le_one] at hx

private theorem ne_of_unit {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : s - x ≠ 0 ∧ s + x ≠ 0 := by
  refine ⟨sub_ne_zero.2 (hs x ⟨by linarith [hx.1], hx.2⟩), fun h => ?_⟩
  refine hs (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ ?_
  rw [Complex.ofReal_neg]
  exact eq_neg_of_add_eq_zero_left h

/-- `∫_{-1}^{1} x/(s - x) dx = 2 I₁(s²)`. -/
theorem integral_id_div_sub :
    ∫ x in (-1 : ℝ)..1, (x : ℂ) ^ 1 / (s - x) = 2 * resonanceIntegral 1 (s ^ 2) := by
  refine integral_pow_div_sub hs fun x hx => ?_
  obtain ⟨h1, h2⟩ := ne_of_unit hs hx
  have h3 : s ^ 2 - (x : ℂ) ^ 2 ≠ 0 := sub_ne_zero.2 (sq_ne_sq_of_off_interval hs x hx)
  rw [Complex.ofReal_neg, sub_neg_eq_add]
  field_simp
  ring

/-- `∫_{-1}^{1} x²/(s - x) dx = 2s I₁(s²)`. -/
theorem integral_sq_div_sub :
    ∫ x in (-1 : ℝ)..1, (x : ℂ) ^ 2 / (s - x) = 2 * s * resonanceIntegral 1 (s ^ 2) := by
  refine integral_pow_div_sub hs fun x hx => ?_
  obtain ⟨h1, h2⟩ := ne_of_unit hs hx
  have h3 : s ^ 2 - (x : ℂ) ^ 2 ≠ 0 := sub_ne_zero.2 (sq_ne_sq_of_off_interval hs x hx)
  rw [Complex.ofReal_neg, sub_neg_eq_add]
  field_simp
  ring

/-- `∫_{-1}^{1} x³/(s - x) dx = 2 I₂(s²)`. -/
theorem integral_cube_div_sub :
    ∫ x in (-1 : ℝ)..1, (x : ℂ) ^ 3 / (s - x) = 2 * resonanceIntegral 2 (s ^ 2) := by
  refine integral_pow_div_sub hs fun x hx => ?_
  obtain ⟨h1, h2⟩ := ne_of_unit hs hx
  have h3 : s ^ 2 - (x : ℂ) ^ 2 ≠ 0 := sub_ne_zero.2 (sq_ne_sq_of_off_interval hs x hx)
  rw [Complex.ofReal_neg, sub_neg_eq_add]
  field_simp
  ring

end Moments

end PhysicsMath.Mathematics
