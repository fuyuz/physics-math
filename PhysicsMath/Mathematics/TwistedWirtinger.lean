module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Wirtinger's inequality with a twist

For a continuously differentiable complex function on `[0, 2π]` with equal values at both ends and
a real number `a`, `∫ ‖ψ' - i a ψ‖² ≥ d ∫ ‖ψ‖²` if `d ≤ (n - a)²` for all integers `n`: the
Fourier coefficients of `ψ' - i a ψ` are `i (n - a)` times those of `ψ`, and Parseval's identity
applies. Pure analysis; no physical assumption is used.

## Main results
- `twisted_wirtinger`
-/

@[expose] public section

open MeasureTheory Complex Real Set
open scoped ComplexConjugate

namespace PhysicsMath.Mathematics

/-- **Wirtinger's inequality with a twist** for functions with equal values at `0` and `2π`. -/
theorem twisted_wirtinger {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 1 ψ) (hp : ψ (2 * π) = ψ 0) {a d : ℝ}
    (hd : ∀ n : ℤ, d ≤ (n - a) ^ 2) :
    d * ∫ x in (0 : ℝ)..(2 * π), ‖ψ x‖ ^ 2
      ≤ ∫ x in (0 : ℝ)..(2 * π), ‖deriv ψ x - I * a * ψ x‖ ^ 2 := by
  have hab : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have hc : Continuous ψ := hψ.continuous
  have hc' : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
  set g : ℝ → ℂ := fun x => deriv ψ x - I * a * ψ x with hg
  have hgc : Continuous g := hc'.sub (continuous_const.mul hc)
  have hL : ∀ f : ℝ → ℂ, Continuous f → MemLp f 2 (volume.restrict (Ioc 0 (2 * π))) := by
    intro f hf
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf.continuousOn (s := Icc (0 : ℝ) (2 * π)))
    refine MemLp.of_bound hf.aestronglyMeasurable C ?_
    exact (ae_restrict_iff' measurableSet_Ioc).2
      (ae_of_all _ fun x hx => hC x (Ioc_subset_Icc_self hx))
  have hcoeff : ∀ n : ℤ,
      AddCircle.fourierCoeffOn hab g n = I * (n - a) * AddCircle.fourierCoeffOn hab ψ n := by
    intro n
    have hlin : AddCircle.fourierCoeffOn hab g n
        = AddCircle.fourierCoeffOn hab (deriv ψ) n - I * a * AddCircle.fourierCoeffOn hab ψ n := by
      have hi : ∀ f : ℝ → ℂ, Continuous f → IntervalIntegrable
          (fun x => AddCircle.fourier (-n) (x : AddCircle (2 * π - 0)) • f x) volume 0 (2 * π) :=
        fun f hf => (((map_continuous (AddCircle.fourier (-n))).comp
          (AddCircle.continuous_mk' _)).smul hf).intervalIntegrable _ _
      simp only [AddCircle.fourierCoeffOn_eq_integral, hg, smul_sub]
      rw [intervalIntegral.integral_sub (hi _ hc')
        (hi (fun x => I * a * ψ x) (continuous_const.mul hc)), smul_sub]
      congr 1
      simp only [smul_eq_mul, mul_left_comm _ (I * a)]
      rw [intervalIntegral.integral_const_mul]
      simp only [Complex.real_smul]
      ring
    have hder : AddCircle.fourierCoeffOn hab (deriv ψ) n
        = I * n * AddCircle.fourierCoeffOn hab ψ n := by
      rcases eq_or_ne n 0 with rfl | hn
      · have h0 : ∫ x in (0 : ℝ)..(2 * π), deriv ψ x = 0 := by
          rw [intervalIntegral.integral_deriv_eq_sub
            (fun x _ => hψ.differentiable one_ne_zero x) (hc'.intervalIntegrable _ _), hp,
            sub_self]
        simp [AddCircle.fourierCoeffOn_eq_integral, h0]
      · have h := AddCircle.fourierCoeffOn_of_hasDerivAt hab hn
          (fun x _ => (hψ.differentiable one_ne_zero x).hasDerivAt) (hc'.intervalIntegrable _ _)
        rw [hp, sub_self, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero] at h
        have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
        have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
        rw [h]
        push_cast
        field_simp
    rw [hlin, hder]
    ring
  have h1 := AddCircle.hasSum_sq_fourierCoeffOn hab (hL ψ hc)
  have h2 := AddCircle.hasSum_sq_fourierCoeffOn hab (hL g hgc)
  have h := hasSum_le (fun n => ?_) (h1.mul_left d) h2
  · rw [sub_zero, smul_eq_mul, smul_eq_mul, mul_left_comm] at h
    exact le_of_mul_le_mul_left h (inv_pos.2 hab)
  · have e : ‖I * ((n : ℂ) - a)‖ ^ 2 = ((n : ℝ) - a) ^ 2 := by
      rw [norm_mul, norm_I, one_mul, show (n : ℂ) - a = ((n - a : ℝ) : ℂ) by push_cast; rfl,
        norm_real, Real.norm_eq_abs, sq_abs]
    rw [hcoeff, norm_mul, mul_pow, e]
    exact mul_le_mul_of_nonneg_right (hd n) (sq_nonneg _)

end PhysicsMath.Mathematics
