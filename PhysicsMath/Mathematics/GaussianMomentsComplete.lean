module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import PhysicsMath.Mathematics.GaussianSchwartz

/-!
# The functions `xⁿ e^{-cx²}` are complete in `L²(ℝ)`

A square integrable function orthogonal to every `xⁿ e^{-cx²}` vanishes. With `w = g e^{-cx²}` all
moments of `w` vanish. The exponential series of `e^{itx}` converges under the integral against
`w`, so the Fourier transform of `w` is zero, and hence `w = 0`. Pure mathematics; no physical
assumption is used.

## Main results
- `eq_zero_of_inner_polyGaussian_eq_zero`
-/

@[expose] public section

open Polynomial MeasureTheory
open scoped ContDiff SchwartzMap FourierTransform InnerProductSpace

namespace PhysicsMath.Mathematics

variable {c : ℝ}

/-- **Completeness of the functions `xⁿ e^{-cx²}`**: an element of `L²(ℝ)` orthogonal to all of
them is zero. -/
theorem eq_zero_of_inner_polyGaussian_eq_zero (hc : 0 < c) (g : Lp ℂ 2 (volume : Measure ℝ))
    (h : ∀ n : ℕ, ⟪(polyGaussian hc (X ^ n)).toLp 2, g⟫_ℂ = 0) : g = 0 := by
  set w : ℝ → ℂ := fun x => Complex.exp (-c * x ^ 2) * g x with hw
  have hg : MemLp (g : ℝ → ℂ) 2 volume := Lp.memLp g
  have hint : ∀ f : 𝓢(ℝ, ℂ), Integrable (fun x => f x * g x) := fun f =>
    (f.memLp 2 two_ne_zero).integrable_mul hg
  have hmom : ∀ n : ℕ, ∫ x : ℝ, (x : ℂ) ^ n * w x = 0 := by
    intro n
    rw [← h n, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(polyGaussian hc (X ^ n)).coeFn_toLp two_ne_zero volume] with x hx
    rw [hx, RCLike.inner_apply, polyGaussian_apply, hw]
    have : (starRingEnd ℂ) ((X ^ n : ℂ[X]).eval (x : ℂ) * Complex.exp (-c * x ^ 2))
        = (x : ℂ) ^ n * Complex.exp (-c * x ^ 2) := by
      rw [eval_pow, eval_X, map_mul, map_pow, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
        map_neg, map_pow, Complex.conj_ofReal, Complex.conj_ofReal]
    rw [this]
    ring
  have hw_int : Integrable w := by
    refine (hint (polyGaussian hc 1)).congr (Filter.Eventually.of_forall fun x => ?_)
    simp [polyGaussian_apply, hw]
  -- The Fourier transform of `w` vanishes.
  have hexp : ∀ t : ℝ, ∫ x : ℝ, Complex.exp ((t * x : ℝ) * Complex.I) * w x = 0 := by
    intro t
    set F : ℕ → ℝ → ℂ := fun n x => (((t * x : ℝ) * Complex.I) ^ n / n.factorial) * w x with hF
    have hbound : Integrable (fun x => Real.exp (|t * x|) * ‖w x‖) := by
      have hc2 : 0 < c / 2 := half_pos hc
      have hmaj : Integrable
          (fun x => Real.exp (t ^ 2 / (2 * c)) * ‖polyGaussian hc2 1 x * g x‖) :=
        (hint (polyGaussian hc2 1)).norm.const_mul _
      refine hmaj.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · exact (by fun_prop : Continuous fun x : ℝ => Real.exp (|t * x|)).aestronglyMeasurable.mul
          hw_int.aestronglyMeasurable.norm
      have hn : ∀ d : ℝ, ‖Complex.exp (-d * x ^ 2)‖ = Real.exp (-d * x ^ 2) := by
        intro d
        rw [Complex.norm_exp]
        congr 1
        norm_cast
      rw [Real.norm_of_nonneg (by positivity), polyGaussian_apply, eval_one, one_mul, hw,
        norm_mul, norm_mul, hn, hn, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      have key : 0 ≤ (c * |x| - |t|) ^ 2 / (2 * c) := by positivity
      have : (c * |x| - |t|) ^ 2 / (2 * c) = c / 2 * x ^ 2 - |t * x| + t ^ 2 / (2 * c) := by
        rw [abs_mul, ← sq_abs x, ← sq_abs t]
        field_simp
        ring
      linarith
    have hsum : HasSum (fun n => ∫ x, F n x)
        (∫ x, Complex.exp ((t * x : ℝ) * Complex.I) * w x) := by
      refine hasSum_integral_of_dominated_convergence
        (fun n x => |t * x| ^ n / n.factorial * ‖w x‖) (fun n => ?_) (fun n => ?_) ?_ ?_ ?_
      · exact (by fun_prop : Continuous fun x : ℝ =>
          ((t * x : ℝ) * Complex.I) ^ n / (n.factorial : ℂ)).aestronglyMeasurable.mul
          hw_int.aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun x => le_of_eq ?_
        rw [hF, norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
      · exact Filter.Eventually.of_forall fun x =>
          (Real.summable_pow_div_factorial _).mul_right _
      · refine hbound.congr (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [tsum_mul_right, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      · refine Filter.Eventually.of_forall fun x => ?_
        refine HasSum.mul_right _ ?_
        rw [Complex.exp_eq_exp_ℂ]
        exact NormedSpace.expSeries_div_hasSum_exp _
    have hzero : ∀ n, ∫ x, F n x = 0 := by
      intro n
      have : F n = fun x : ℝ =>
          (((t : ℂ) * Complex.I) ^ n / n.factorial) * ((x : ℂ) ^ n * w x) := by
        funext x
        rw [hF]
        push_cast
        ring
      rw [this, integral_const_mul, hmom, mul_zero]
    simp only [hzero] at hsum
    exact hsum.unique hasSum_zero
  have hfourier : 𝓕 w = 0 := by
    funext ξ
    rw [Real.fourier_real_eq_integral_exp_smul, Pi.zero_apply, ← hexp (-2 * Real.pi * ξ)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul]
    congr 3
    push_cast
    ring
  -- Hence the integral of `w` against every test function vanishes.
  have htest : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → ∫ x, χ x • w x = 0 := by
    intro χ hχ hsupp
    have h1 : HasCompactSupport fun x => (χ x : ℂ) := hsupp.comp_left Complex.ofReal_zero
    have h2 : ContDiff ℝ ∞ fun x => (χ x : ℂ) := Complex.ofRealCLM.contDiff.comp hχ
    set f : 𝓢(ℝ, ℂ) := h1.toSchwartzMap h2
    set k : 𝓢(ℝ, ℂ) := 𝓕⁻ f with hk
    have hfk : 𝓕 (k : ℝ → ℂ) = fun x => (χ x : ℂ) := by
      rw [← SchwartzMap.fourier_coe, hk, FourierTransform.fourier_fourierInv_eq]
      rfl
    have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      (f := (k : ℝ → ℂ)) (g := w) (μ := volume) (ν := volume) Real.continuous_fourierChar
      continuous_inner k.integrable hw_int
    have hl : (VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) (k : ℝ → ℂ))
        = fun x => (χ x : ℂ) := hfk
    have hr : (VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ).flip w) = 0 := by
      rw [flip_innerₗ]
      exact hfourier
    rw [hl, hr] at hflip
    simpa only [Pi.zero_apply, smul_zero, integral_zero, smul_eq_mul, Complex.real_smul,
      mul_zero] using hflip
  have hw0 : ∀ᵐ x : ℝ, w x = 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero hw_int.locallyIntegrable htest
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [hw0] with x hx
  exact (mul_eq_zero.mp hx).resolve_left (Complex.exp_ne_zero _)

end PhysicsMath.Mathematics
