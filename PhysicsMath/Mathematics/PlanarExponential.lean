module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import PhysicsMath.Mathematics.PlanarRadialBound

/-!
# The functions `z^m e^{-β|z|}` in the plane

Their Laplacian and the integrals of exponentials that depend on the radius only. Pure analysis; no
physical assumption is used.

## Main results
- `laplacian_pow_mul_exp_norm`: `Δ (z^m e^{-β|z|}) = (β² - (2m+1) β/|z|) z^m e^{-β|z|}`
- `integrable_norm_pow_mul_exp_norm`
- `integral_exp_neg_mul_norm`, `integral_exp_neg_mul_norm_div`
-/

@[expose] public section

open Complex MeasureTheory Set Filter Laplacian
open scoped Topology ComplexConjugate ContDiff

namespace PhysicsMath.Mathematics

variable {β : ℝ} {m : ℕ} {z v : ℂ}

/-- The function `z^m e^{-β|z|}`, that is `r^m e^{imφ} e^{-βr}` in polar coordinates. -/
noncomputable def powExpNorm (m : ℕ) (β : ℝ) (z : ℂ) : ℂ := z ^ m * (Real.exp (-β * ‖z‖) : ℂ)

theorem contDiffAt_powExpNorm (m : ℕ) (β : ℝ) (hz : z ≠ 0) :
    ContDiffAt ℝ 2 (powExpNorm m β) z := by
  unfold powExpNorm
  refine (contDiffAt_id.pow m).mul (ofRealCLM.contDiff.contDiffAt.comp z ?_)
  exact (contDiffAt_const.mul (contDiffAt_norm ℝ hz)).exp

/-- The derivative of the radius along the line `z + t v`. -/
private theorem hasDerivAt_norm_line (hz : z ≠ 0) (v : ℂ) :
    HasDerivAt (fun t : ℝ => ‖z + (t : ℂ) * v‖) (inner ℝ z v / ‖z‖) 0 := by
  have h : HasDerivAt (fun t : ℝ => z + (t : ℂ) * v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const v).const_add z
  have h2 := h.norm_sq.sqrt (by simpa using hz)
  simp only [Real.sqrt_sq (norm_nonneg _), ofReal_zero, zero_mul, add_zero] at h2
  refine h2.congr_deriv ?_
  rw [mul_div_mul_left _ _ two_ne_zero]

private theorem hasDerivAt_exp_line (β : ℝ) (hz : z ≠ 0) (v : ℂ) :
    HasDerivAt (fun t : ℝ => (Real.exp (-β * ‖z + (t : ℂ) * v‖) : ℂ))
      ((Real.exp (-β * ‖z‖) * (-β * (inner ℝ z v / ‖z‖)) : ℝ) : ℂ) 0 := by
  have h := ((hasDerivAt_norm_line hz v).const_mul (-β)).exp
  simp only [ofReal_zero, zero_mul, add_zero] at h
  exact h.ofReal_comp

private theorem hasDerivAt_pow_line (n : ℕ) (z v : ℂ) :
    HasDerivAt (fun t : ℝ => (z + (t : ℂ) * v) ^ n) (n * z ^ (n - 1) * v) 0 := by
  have h : HasDerivAt (fun w : ℂ => (z + w * v) ^ n) (n * z ^ (n - 1) * v) ((0 : ℝ) : ℂ) := by
    simpa using (((hasDerivAt_id (0 : ℂ)).mul_const v).const_add z).fun_pow n
  exact h.comp_ofReal

/-- The first derivative of `z^m e^{-β|z|}` in the direction `v`, away from `0`. -/
private noncomputable def powExpDeriv (m : ℕ) (β : ℝ) (v z : ℂ) : ℂ :=
  (m * z ^ (m - 1) * v - z ^ m * (β * (inner ℝ z v / ‖z‖) : ℝ)) * (Real.exp (-β * ‖z‖) : ℂ)

private theorem fderiv_powExpNorm (m : ℕ) (β : ℝ) (hz : z ≠ 0) (v : ℂ) :
    fderiv ℝ (powExpNorm m β) z v = powExpDeriv m β v z := by
  have h1 := ((contDiffAt_powExpNorm m β hz).differentiableAt two_ne_zero).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => powExpNorm m β (z + (t : ℂ) * v))
      (fderiv ℝ (powExpNorm m β) z v) 0 := by
    have h : HasDerivAt (fun t : ℝ => z + (t : ℂ) * v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const v).const_add z
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using h1) h
  refine h2.unique (((hasDerivAt_pow_line m z v).mul (hasDerivAt_exp_line β hz v)).congr_deriv ?_)
  simp only [powExpDeriv, ofReal_zero, zero_mul, add_zero]
  push_cast
  ring

private theorem fderiv_fderiv_powExpNorm (m : ℕ) (β : ℝ) (hz : z ≠ 0) (v : ℂ) :
    fderiv ℝ (fun w => fderiv ℝ (powExpNorm m β) w v) z v
      = (m * ((m - 1 : ℕ) * z ^ (m - 1 - 1) * v) * v
          - (m * z ^ (m - 1) * v) * (β * (inner ℝ z v / ‖z‖) : ℝ)
          - z ^ m * (β * (‖v‖ ^ 2 / ‖z‖ - inner ℝ z v ^ 2 / ‖z‖ ^ 3) : ℝ))
          * (Real.exp (-β * ‖z‖) : ℂ)
        + (m * z ^ (m - 1) * v - z ^ m * (β * (inner ℝ z v / ‖z‖) : ℝ))
          * ((Real.exp (-β * ‖z‖) * (-β * (inner ℝ z v / ‖z‖)) : ℝ) : ℂ) := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have hline : HasDerivAt (fun t : ℝ => z + (t : ℂ) * v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const v).const_add z
  have hev : (fun w => fderiv ℝ (powExpNorm m β) w v) =ᶠ[𝓝 z] powExpDeriv m β v := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact fderiv_powExpNorm m β hw v
  have hd : DifferentiableAt ℝ (fun w => fderiv ℝ (powExpNorm m β) w v) z :=
    (((contDiffAt_powExpNorm m β hz).fderiv_right (m := 1) le_rfl).clm_apply
      contDiffAt_const).differentiableAt one_ne_zero
  have h1 : HasDerivAt (fun t : ℝ => powExpDeriv m β v (z + (t : ℂ) * v))
      (fderiv ℝ (fun w => fderiv ℝ (powExpNorm m β) w v) z v) 0 := by
    have h := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (by simpa using hd.hasFDerivAt) hline
    refine h.congr_of_eventuallyEq ?_
    have ht : Tendsto (fun t : ℝ => z + (t : ℂ) * v) (𝓝 0) (𝓝 z) := by
      simpa using hline.continuousAt.tendsto
    filter_upwards [ht.eventually hev] with t ht'
    exact ht'.symm
  have hinner : HasDerivAt (fun t : ℝ => inner ℝ (z + (t : ℂ) * v) v) (‖v‖ ^ 2) 0 := by
    have h := hline.inner ℝ (hasDerivAt_const (0 : ℝ) v)
    simpa only [inner_zero_right, zero_add, real_inner_self_eq_norm_sq] using h
  have hquot : HasDerivAt (fun t : ℝ => inner ℝ (z + (t : ℂ) * v) v / ‖z + (t : ℂ) * v‖)
      (‖v‖ ^ 2 / ‖z‖ - inner ℝ z v ^ 2 / ‖z‖ ^ 3) 0 := by
    refine (hinner.div (hasDerivAt_norm_line hz v) (by simpa using hz)).congr_deriv ?_
    simp only [ofReal_zero, zero_mul, add_zero]
    field_simp
  have h2 := (((hasDerivAt_pow_line (m - 1) z v).const_mul (m : ℂ)).mul_const v).sub
    ((hasDerivAt_pow_line m z v).mul (hquot.const_mul β).ofReal_comp)
  have h3 := h2.mul (hasDerivAt_exp_line β hz v)
  refine h1.unique (h3.congr_deriv ?_)
  simp only [Pi.sub_apply, Pi.mul_apply, ofReal_zero, zero_mul, add_zero]
  ring

/-- **The Laplacian of `z^m e^{-β|z|}`** away from the origin. -/
theorem laplacian_powExpNorm (m : ℕ) (β : ℝ) (hz : z ≠ 0) :
    Δ (powExpNorm m β) z = (β ^ 2 - (2 * m + 1) * β / ‖z‖ : ℝ) * powExpNorm m β z := by
  have h2 : ∀ v : ℂ, iteratedFDeriv ℝ 2 (powExpNorm m β) z ![v, v]
      = fderiv ℝ (fun w => fderiv ℝ (powExpNorm m β) w v) z v := fun v => by
    rw [iteratedFDeriv_two_apply, fderiv_clm_apply
      (((contDiffAt_powExpNorm m β hz).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
      (differentiableAt_const _)]
    simp
  have hn : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  have h1 : inner ℝ z 1 = z.re := by simp [Complex.inner]
  have hI : inner ℝ z I = z.im := by simp [Complex.inner]
  have hzz : (z.re : ℂ) + z.im * I = z := re_add_im z
  have hsq : (z.re : ℂ) ^ 2 + (z.im : ℂ) ^ 2 = (‖z‖ : ℂ) ^ 2 := by
    have h : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, normSq_apply]
      ring
    exact_mod_cast h
  have hm : (m : ℂ) * z ^ (m - 1) * z = m * z ^ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hm]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [h2]
  rw [fderiv_fderiv_powExpNorm m β hz, fderiv_fderiv_powExpNorm m β hz, h1, hI, norm_one,
    norm_I, powExpNorm]
  push_cast
  set E := Complex.exp (-β * ‖z‖) with hE
  set r := (‖z‖ : ℂ) with hr
  set x := (z.re : ℂ) with hx
  set y := (z.im : ℂ) with hy
  have key : (β : ℂ) * z ^ m * E * (x ^ 2 + y ^ 2) / r ^ 3 = β * z ^ m * E / r := by
    rw [hsq]
    field_simp
  have key2 : (β : ℂ) ^ 2 * z ^ m * E * (x ^ 2 + y ^ 2) / r ^ 2 = β ^ 2 * z ^ m * E := by
    rw [hsq]
    field_simp
  have key3 : (β : ℂ) * E * (m * z ^ (m - 1) * (x + y * I)) / r = β * E * (m * z ^ m) / r := by
    rw [hzz, hm]
  linear_combination key + key2 - 2 * key3
    + ((m : ℂ) * (m - 1 : ℕ) * z ^ (m - 1 - 1) * E) * I_sq

/-! ### Integrals -/

private theorem volume_real_ball_one : volume.real (Metric.ball (0 : ℂ) 1) = Real.pi := by
  rw [measureReal_def, Complex.volume_ball]
  simp

/-- The integral of a function of the radius: `2π ∫₀^∞ r f(r) dr`. -/
theorem integral_comp_norm_plane (f : ℝ → ℝ) :
    ∫ z : ℂ, f ‖z‖ = 2 * Real.pi * ∫ r in Ioi (0 : ℝ), r * f r := by
  rw [integral_fun_norm_addHaar volume f, volume_real_ball_one, Complex.finrank_real_complex]
  simp only [Nat.add_one_sub_one, pow_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- `‖z‖^k e^{-b‖z‖}` is integrable over the plane. -/
theorem integrable_norm_pow_mul_exp_norm (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable fun z : ℂ => ‖z‖ ^ k * Real.exp (-b * ‖z‖) := by
  rw [integrable_fun_norm_addHaar volume (f := fun r => r ^ k * Real.exp (-b * r)),
    Complex.finrank_real_complex]
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (k + 1 : ℕ)) (p := 1) (b := b)
    (by exact_mod_cast (show (-1 : ℤ) < (k + 1 : ℕ) by omega)) zero_lt_one hb
  refine h.congr_fun (fun r _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_natCast, Real.rpow_one, smul_eq_mul, Nat.add_one_sub_one, pow_one]
  ring

/-- `∫ e^{-b|z|} = 2π/b²`. -/
theorem integral_exp_neg_mul_norm {b : ℝ} (hb : 0 < b) :
    ∫ z : ℂ, Real.exp (-b * ‖z‖) = 2 * Real.pi / b ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi two_pos hb
  have hG : Real.Gamma 2 = 1 := by
    rw [← one_add_one_eq_two, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  rw [hG, mul_one] at h
  rw [integral_comp_norm_plane fun r => Real.exp (-b * r)]
  have e : ∫ r in Ioi (0 : ℝ), r * Real.exp (-b * r) = (1 / b) ^ (2 : ℝ) := by
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, neg_mul]
  rw [e, Real.rpow_two]
  ring

/-- `∫ e^{-b|z|}/|z| = 2π/b`. -/
theorem integral_exp_neg_mul_norm_div {b : ℝ} (hb : 0 < b) :
    ∫ z : ℂ, Real.exp (-b * ‖z‖) / ‖z‖ = 2 * Real.pi / b := by
  rw [integral_comp_norm_plane fun r => Real.exp (-b * r) / r]
  have e : ∫ r in Ioi (0 : ℝ), r * (Real.exp (-b * r) / r)
      = ∫ r in Ioi (0 : ℝ), Real.exp (-b * r) :=
    setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => mul_div_cancel₀ _ hr.ne'
  rw [e, integral_exp_mul_Ioi (neg_neg_of_pos hb), mul_zero, Real.exp_zero, neg_div_neg_eq]
  ring

end PhysicsMath.Mathematics
