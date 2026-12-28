module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Trial functions for the harmonic oscillator with compact support

For every `c ≥ 0` there are smooth compactly supported functions whose energy
`∫ (f'² + c² x² f²)` is arbitrarily close to `c ∫ f²`, the bottom of the spectrum of the harmonic
oscillator (of the free particle for `c = 0`): a Gaussian with a wide cut-off. Pure analysis; no
physical assumption is used.

## Main results
- `integral_cutoff_gaussian`: `∫ (f'² + c²x²f²) = c ∫ f² + ∫ χ'² e^{-cx²}` for `f = χ e^{-cx²/2}`
- `exists_oscillator_trial`
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

namespace PhysicsMath.Mathematics

variable {χ : ℝ → ℝ} {c : ℝ}

/-- For `f = χ exp(-cx²/2)` with compactly supported `χ`,
`∫ (f'² + c²x²f²) = c ∫ f² + ∫ χ'² exp(-cx²)`. -/
theorem integral_cutoff_gaussian (hχ : ContDiff ℝ 1 χ) (hs : HasCompactSupport χ) (c : ℝ) :
    (∫ x, deriv (fun y => χ y * Real.exp (-(c * y ^ 2 / 2))) x ^ 2)
        + c ^ 2 * ∫ x, x ^ 2 * (χ x * Real.exp (-(c * x ^ 2 / 2))) ^ 2
      = c * (∫ x, (χ x * Real.exp (-(c * x ^ 2 / 2))) ^ 2)
        + ∫ x, deriv χ x ^ 2 * Real.exp (-(c * x ^ 2)) := by
  set e : ℝ → ℝ := fun x => Real.exp (-(c * x ^ 2 / 2)) with he
  have hχc : Continuous χ := hχ.continuous
  have hdχ : Continuous (deriv χ) := hχ.continuous_deriv le_rfl
  have hec : Continuous e := by
    simp only [he]
    fun_prop
  have hed : ∀ x, HasDerivAt e (-(c * x) * e x) x := by
    intro x
    have h := (((hasDerivAt_pow 2 x).const_mul c).div_const 2).neg.exp
    refine h.congr_deriv ?_
    simp only [he, Pi.neg_apply, Nat.cast_ofNat]
    ring
  have hfd : deriv (fun y => χ y * e y) = fun x => (deriv χ x - c * x * χ x) * e x := by
    funext x
    have h : HasDerivAt (fun y => χ y * e y) (deriv χ x * e x + χ x * (-(c * x) * e x)) x :=
      (hχ.differentiable one_ne_zero x).hasDerivAt.mul (hed x)
    rw [h.deriv]
    ring
  have hee : ∀ x, Real.exp (-(c * x ^ 2)) = e x ^ 2 := by
    intro x
    simp only [he]
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  have hds : HasCompactSupport (deriv χ) := hs.deriv
  have I : ∀ {g : ℝ → ℝ}, Continuous g → (∀ x, χ x = 0 → deriv χ x = 0 → g x = 0) →
      Integrable g := by
    intro g hg h0
    refine hg.integrable_of_hasCompactSupport (HasCompactSupport.intro (hs.union hds)
      fun x hx => ?_)
    rw [mem_union, not_or] at hx
    exact h0 x (image_eq_zero_of_notMem_tsupport hx.1) (image_eq_zero_of_notMem_tsupport hx.2)
  have I1 : Integrable fun x => ((deriv χ x - c * x * χ x) * e x) ^ 2 :=
    I (by fun_prop) fun x h1 h2 => by simp [h1, h2]
  have I2 : Integrable fun x => x ^ 2 * (χ x * e x) ^ 2 :=
    I (by fun_prop) fun x h1 _ => by simp [h1]
  have I3 : Integrable fun x => (χ x * e x) ^ 2 := I (by fun_prop) fun x h1 _ => by simp [h1]
  have I4 : Integrable fun x => deriv χ x ^ 2 * e x ^ 2 :=
    I (by fun_prop) fun x _ h2 => by simp [h2]
  set F : ℝ → ℝ := fun x => x * (χ x * e x) ^ 2 with hF
  set F' : ℝ → ℝ := fun x => (χ x * e x) ^ 2
    + x * (2 * (χ x * e x) * ((deriv χ x - c * x * χ x) * e x)) with hF'
  have hFd : ∀ x, HasDerivAt F (F' x) x := by
    intro x
    have h : HasDerivAt (fun y => χ y * e y) ((deriv χ x - c * x * χ x) * e x) x := by
      have h := (hχ.differentiable one_ne_zero x).hasDerivAt.mul (hed x)
      exact h.congr_deriv (by ring)
    refine ((hasDerivAt_id x).mul (h.pow 2)).congr_deriv ?_
    simp only [hF', id_eq, Pi.pow_apply, Nat.cast_ofNat]
    ring
  have IF : Integrable F := I (by simp only [hF]; fun_prop) fun x h1 _ => by simp [hF, h1]
  have IF' : Integrable F' := I (by simp only [hF']; fun_prop) fun x h1 _ => by simp [hF', h1]
  have h0 : ∫ x, F' x = 0 := integral_eq_zero_of_hasDerivAt_of_integrable hFd IF' IF
  have hsum : (fun x => ((deriv χ x - c * x * χ x) * e x) ^ 2
        + c ^ 2 * (x ^ 2 * (χ x * e x) ^ 2))
      = fun x => c * (χ x * e x) ^ 2 + deriv χ x ^ 2 * e x ^ 2 + (-c) * F' x := by
    funext x
    simp only [hF']
    ring
  have h := congrArg (fun g : ℝ → ℝ => ∫ x, g x) hsum
  have J1 := I2.const_mul (c ^ 2)
  have J2 := I3.const_mul c
  have J3 := IF'.const_mul (-c)
  have J4 : Integrable fun x => c * (χ x * e x) ^ 2 + deriv χ x ^ 2 * e x ^ 2 := J2.add I4
  rw [integral_add I1 J1, integral_add J4 J3, integral_add J2 I4] at h
  simp only [integral_const_mul, h0, mul_zero, add_zero] at h
  simp only [he] at hfd hee h ⊢
  simp only [hfd, hee]
  exact h

/-- **Trial functions**: for `c ≥ 0` and `ε > 0` there is a smooth compactly supported `f ≠ 0`
with `∫ f'² + c² ∫ x²f² ≤ (c + ε) ∫ f²`. -/
theorem exists_oscillator_trial (hc : 0 ≤ c) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ 0 < ∫ x, f x ^ 2 ∧
      (∫ x, deriv f x ^ 2) + c ^ 2 * (∫ x, x ^ 2 * f x ^ 2) ≤ (c + ε) * ∫ x, f x ^ 2 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  have h1 : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have hbc : Continuous (deriv b) := hb.continuous_deriv h1
  obtain ⟨C, hC⟩ := b.hasCompactSupport.deriv.exists_bound_of_continuous hbc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ 2 * C ^ 2 ≤ ε * R ^ 2 := by
    refine ⟨max 1 (2 * C ^ 2 / ε), lt_max_of_lt_left one_pos, ?_⟩
    have h2 : 2 * C ^ 2 ≤ max 1 (2 * C ^ 2 / ε) * ε := (div_le_iff₀ hε).1 (le_max_right _ _)
    refine h2.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    exact le_self_pow₀ (le_max_left _ _) two_ne_zero
  set χ : ℝ → ℝ := fun x => b (x / R) with hχ
  have hχs : ContDiff ℝ ∞ χ := hb.comp (contDiff_id.div_const R)
  have hχcs : HasCompactSupport χ := by
    have h := b.hasCompactSupport.comp_homeomorph (Homeomorph.mulRight₀ R⁻¹ (inv_ne_zero hR0.ne'))
    have he : χ = b ∘ Homeomorph.mulRight₀ R⁻¹ (inv_ne_zero hR0.ne') := by
      funext x
      simp [hχ, div_eq_mul_inv]
    rwa [he]
  have hχ1 : ∀ x ∈ Icc (-R) R, χ x = 1 := by
    intro x hx
    refine b.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos hR0]
    exact (div_le_one hR0).2 (abs_le.2 hx)
  have hdχ : ∀ x, deriv χ x = deriv b (x / R) / R := by
    intro x
    have h : HasDerivAt χ (deriv b (x / R) * (1 / R)) x :=
      ((hb.differentiable (ne_of_gt (lt_of_lt_of_le one_pos h1)) _).hasDerivAt).comp x
        ((hasDerivAt_id x).div_const R)
    rw [h.deriv, mul_one_div]
  have hdχ0 : ∀ x ∉ Icc (-(2 * R)) (2 * R), deriv χ x = 0 := by
    intro x hx
    have h2 : x / R ∉ tsupport b := by
      rw [b.tsupport_eq, mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos hR0,
        div_le_iff₀ hR0]
      intro h
      exact hx (abs_le.1 h)
    have h3 : deriv b (x / R) = 0 := by
      rw [← fderiv_apply_one_eq_deriv, fderiv_of_notMem_tsupport ℝ h2, _root_.zero_apply]
    rw [hdχ, h3, zero_div]
  set w : ℝ → ℝ := fun x => Real.exp (-(c * x ^ 2)) with hw
  have hwc : Continuous w := by
    simp only [hw]
    fun_prop
  set f : ℝ → ℝ := fun x => χ x * Real.exp (-(c * x ^ 2 / 2)) with hf
  have hfs : ContDiff ℝ ∞ f :=
    hχs.mul (((contDiff_const.mul (contDiff_id.pow 2)).div_const 2).neg.exp)
  have hfcs : HasCompactSupport f := hχcs.mul_right
  have hf2 : Integrable fun x => f x ^ 2 := by
    refine (hfs.continuous.pow 2).integrable_of_hasCompactSupport ?_
    exact hfcs.comp_left (g := fun t : ℝ => t ^ 2) (zero_pow two_ne_zero)
  have hfw : ∀ x ∈ Icc (-R) R, f x ^ 2 = w x := by
    intro x hx
    simp only [hf, hw, hχ1 x hx, one_mul]
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  set J : ℝ := ∫ x in (-R)..R, w x with hJ
  have hRR : -R ≤ R := by linarith
  have hJ0 : 0 < J :=
    intervalIntegral.intervalIntegral_pos_of_pos (hwc.intervalIntegrable _ _)
      (fun x => Real.exp_pos _) (by linarith)
  have hlow : J ≤ ∫ x, f x ^ 2 := by
    have h : ∫ x in (-R)..R, f x ^ 2 = J :=
      intervalIntegral.integral_congr fun x hx => hfw x (by rwa [uIcc_of_le hRR] at hx)
    rw [← h, intervalIntegral.integral_of_le hRR]
    exact setIntegral_le_integral hf2 (Filter.Eventually.of_forall fun x => sq_nonneg _)
  have hbig : ∫ x in (-(2 * R))..(2 * R), w x ≤ 2 * J := by
    have h : ∫ x in (-(2 * R))..(2 * R), w x = 2 * ∫ x in (-R)..R, w (2 * x) := by
      rw [intervalIntegral.integral_comp_mul_left w two_ne_zero, smul_eq_mul, mul_neg,
        mul_inv_cancel_left₀ two_ne_zero]
    rw [h]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    refine intervalIntegral.integral_mono_on hRR
      ((hwc.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
      (hwc.intervalIntegrable _ _) fun x _ => ?_
    simp only [hw]
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hc))
    have : (2 * x) ^ 2 = 4 * x ^ 2 := by ring
    rw [this]
    exact le_mul_of_one_le_left (sq_nonneg x) (by norm_num)
  have herr : ∫ x, deriv χ x ^ 2 * w x ≤ ε * J := by
    have h2R : -(2 * R) ≤ 2 * R := by linarith
    have h : ∫ x, deriv χ x ^ 2 * w x = ∫ x in (-(2 * R))..(2 * R), deriv χ x ^ 2 * w x := by
      rw [intervalIntegral.integral_of_le h2R, ← integral_Icc_eq_integral_Ioc,
        setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      rw [hdχ0 x hx, zero_pow two_ne_zero, zero_mul]
    have hdc : Continuous (deriv χ) := hχs.continuous_deriv h1
    have hbound : ∀ x, deriv χ x ^ 2 ≤ C ^ 2 / R ^ 2 := by
      intro x
      rw [hdχ, div_pow]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg R)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC _) 2
    rw [h]
    refine le_trans (intervalIntegral.integral_mono_on (g := fun x => C ^ 2 / R ^ 2 * w x) h2R
      (((hdc.pow 2).mul hwc).intervalIntegrable _ _)
      ((continuous_const.mul hwc).intervalIntegrable _ _)
      fun x _ => mul_le_mul_of_nonneg_right (hbound x) (Real.exp_pos _).le) ?_
    rw [intervalIntegral.integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hbig (div_nonneg (sq_nonneg C) (sq_nonneg R))).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hJ0.le
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hR0 2), mul_comm (C ^ 2)]
    exact hR
  refine ⟨f, hfs, hfcs, hJ0.trans_le hlow, ?_⟩
  have h := integral_cutoff_gaussian (hχs.of_le h1) hχcs c
  have he : (∫ x, deriv f x ^ 2) + c ^ 2 * (∫ x, x ^ 2 * f x ^ 2)
      = c * (∫ x, f x ^ 2) + ∫ x, deriv χ x ^ 2 * w x := by
    simp only [hf, hw]
    exact h
  rw [he, add_mul]
  exact add_le_add le_rfl (herr.trans (mul_le_mul_of_nonneg_left hlow hε.le))

end PhysicsMath.Mathematics
