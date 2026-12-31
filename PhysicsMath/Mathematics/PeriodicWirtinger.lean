module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Fourier.AddCircle

/-!
# The inequality of Wirtinger for periodic functions

A continuously differentiable function with the period `L` and mean zero obeys
`(2π/L)² ∫ f² ≤ ∫ f'²`, with the best constant. The proof uses Parseval's identity: the Fourier
coefficient of the derivative is `2πin/L` times that of the function. Pure analysis; no physical
assumption is used.

## Main results
- `wirtinger_periodic`

## References
- G. H. Hardy, J. E. Littlewood, G. Pólya, *Inequalities* (1934), Theorem 258
-/

@[expose] public section

open Real MeasureTheory Set Complex

namespace PhysicsMath.Mathematics

/-- **Wirtinger's inequality** for a periodic function with mean zero. -/
theorem wirtinger_periodic {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {L : ℝ} (hL : 0 < L)
    (hp : Function.Periodic f L) (h0 : ∫ x in (0 : ℝ)..L, f x = 0) :
    (2 * π / L) ^ 2 * ∫ x in (0 : ℝ)..L, f x ^ 2 ≤ ∫ x in (0 : ℝ)..L, deriv f x ^ 2 := by
  set g : ℝ → ℂ := fun x => ((f x : ℝ) : ℂ) with hg
  set g' : ℝ → ℂ := fun x => ((deriv f x : ℝ) : ℂ) with hg'
  have hd : ∀ x, HasDerivAt g (g' x) x := fun x =>
    (hf.differentiable one_ne_zero x).hasDerivAt.ofReal_comp
  have gc : Continuous g := continuous_ofReal.comp hf.continuous
  have gc' : Continuous g' := continuous_ofReal.comp (hf.continuous_deriv le_rfl)
  have memLp : ∀ {h : ℝ → ℂ}, Continuous h → MemLp h 2 (volume.restrict (Ioc 0 L)) := by
    intro h hh
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := L)).exists_bound_of_continuousOn
      hh.continuousOn
    refine MemLp.of_bound hh.aestronglyMeasurable C ?_
    exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx => hC x (Ioc_subset_Icc_self hx)
  have s := AddCircle.hasSum_sq_fourierCoeffOn hL (memLp gc)
  have s' := AddCircle.hasSum_sq_fourierCoeffOn hL (memLp gc')
  have coeff : ∀ n : ℤ, (2 * π / L) ^ 2 * ‖AddCircle.fourierCoeffOn hL g n‖ ^ 2
      ≤ ‖AddCircle.fourierCoeffOn hL g' n‖ ^ 2 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have z : AddCircle.fourierCoeffOn hL g 0 = 0 := by
        rw [AddCircle.fourierCoeffOn_eq_integral]
        simp only [neg_zero, AddCircle.fourier_zero, one_smul, hg]
        rw [intervalIntegral.integral_ofReal, h0, ofReal_zero, smul_zero]
      rw [z, norm_zero]
      simp
    have per : g L = g 0 := by
      have := hp 0
      rw [zero_add] at this
      simp only [hg, this]
    have e := AddCircle.fourierCoeffOn_of_hasDerivAt hL (f := g) (f' := g') hn (fun x _ => hd x)
      (gc'.intervalIntegrable _ _)
    rw [per, sub_self, mul_zero, zero_sub] at e
    have n1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have size : ‖AddCircle.fourierCoeffOn hL g n‖ * (2 * π * |(n : ℝ)|)
        = L * ‖AddCircle.fourierCoeffOn hL g' n‖ := by
      rw [e]
      simp only [one_div, norm_mul, norm_inv, norm_neg, norm_real, Real.norm_of_nonneg pi_pos.le,
        Real.norm_of_nonneg hL.le, ofReal_zero, sub_zero, Complex.norm_I, mul_one, norm_intCast,
        RCLike.norm_ofNat]
      have : |(n : ℝ)| ≠ 0 := by positivity
      field_simp
    have le : 2 * π / L * ‖AddCircle.fourierCoeffOn hL g n‖
        ≤ ‖AddCircle.fourierCoeffOn hL g' n‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hL, mul_comm ‖AddCircle.fourierCoeffOn hL g' n‖, ← size,
        mul_comm ‖AddCircle.fourierCoeffOn hL g n‖]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) n1) (norm_nonneg _)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) le 2
  have main := hasSum_le coeff (s.mul_left ((2 * π / L) ^ 2)) s'
  have sq : ∀ h : ℝ → ℝ, (fun x => ‖(h x : ℂ)‖ ^ 2) = fun x => h x ^ 2 := fun h =>
    funext fun x => by rw [norm_real, Real.norm_eq_abs, sq_abs]
  simp only [hg, hg', sq, sub_zero, smul_eq_mul] at main
  rw [mul_left_comm] at main
  exact le_of_mul_le_mul_left main (inv_pos.2 hL)

end PhysicsMath.Mathematics
