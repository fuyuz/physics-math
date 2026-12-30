module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Gamma
public import PhysicsMath.CondensedMatter.ElectronPhonon.Pekar
public import PhysicsMath.Mathematics.RadialNormThree

/-!
# Pekar's functional on Gaussians: the upper bound

For the Gaussian `φ_s(x) = (π s²)^{-3/4} e^{-|x|²/(2s²)}`: `∫ |∇φ|² = 3/(2s²)` and
`∬ φ²φ²/|x - y| = √2/(√π s)`, so `E_α(φ_s) = 3/(4s²) - α/(√π s)`. The best width is
`s = 3√π/(2α)` and gives the upper bound `inf E_α ≤ -α²/(3π)`. Together with `Pekar.lean`:

`-α²/4 ≤ inf E_α ≤ -α²/(3π)`.

## Physical input
Pekar's functional (`Pekar.lean`). No new postulate.

## Main definitions
- `pekarGaussian s`

## Main results
- `isPekarState_pekarGaussian`, `pekarKinetic_pekarGaussian`, `pekarCoulomb_pekarGaussian`
- `pekarEnergy_pekarGaussian`
- `neg_sq_div_four_le_pekarInfimum`, `pekarInfimum_le`: **the two bounds**

## References
- E. H. Lieb, *Existence and Uniqueness of the Minimizing Solution of Choquard's Nonlinear
  Equation*, Stud. Appl. Math. 57, 93 (1977)
-/

@[expose] public section

open MeasureTheory Set Real PhysicsMath.Mathematics

namespace PhysicsMath.CondensedMatter.ElectronPhonon

local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-- The normalized Gaussian `(π s²)^{-3/4} e^{-|x|²/(2s²)}` of the width `s`. -/
noncomputable def pekarGaussian (s : ℝ) (x : E₃) : ℝ :=
  (π * s ^ 2) ^ (-(3 / 4) : ℝ) * exp (-‖x‖ ^ 2 / (2 * s ^ 2))

variable {s : ℝ}

/-- `(π s²)^{3/2}`. -/
private theorem rpow_three_halves (hs : 0 < s) :
    (π * s ^ 2) ^ ((3 : ℝ) / 2) = π * √π * s ^ 3 := by
  have h : 0 < π * s ^ 2 := mul_pos pi_pos (pow_pos hs 2)
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, rpow_add h, rpow_one, ← sqrt_eq_rpow,
    sqrt_mul pi_pos.le, sqrt_sq hs.le]
  ring

private theorem pekarGaussian_sq (hs : 0 < s) (x : E₃) :
    pekarGaussian s x ^ 2 = (π * √π * s ^ 3)⁻¹ * exp (-(s ^ 2)⁻¹ * ‖x‖ ^ 2) := by
  have h : 0 < π * s ^ 2 := mul_pos pi_pos (pow_pos hs 2)
  have h1 : ((π * s ^ 2) ^ (-(3 / 4) : ℝ)) ^ 2 = (π * √π * s ^ 3)⁻¹ := by
    rw [sq, ← rpow_add h,
      show -(3 / 4) + -(3 / 4) = -((3 : ℝ) / 2) by norm_num, rpow_neg h.le,
      rpow_three_halves hs]
  rw [pekarGaussian, mul_pow, h1, sq (exp _), ← exp_add]
  congr 2
  have := hs.ne'
  field_simp
  ring

private theorem integral_gauss_three {b : ℝ} (hb : 0 < b) :
    ∫ x : E₃, exp (-b * ‖x‖ ^ 2) = (π / b) * √(π / b) := by
  have h : 0 < π / b := div_pos pi_pos hb
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb, finrank_euclideanSpace_fin,
    show ((3 : ℕ) : ℝ) / 2 = 1 + 1 / 2 by norm_num, rpow_add h, rpow_one, ← sqrt_eq_rpow]

private theorem integral_pekarGaussian_sq (hs : 0 < s) : ∫ x, pekarGaussian s x ^ 2 = 1 := by
  have h : π / (s ^ 2)⁻¹ = π * s ^ 2 := by rw [div_inv_eq_mul]
  simp only [pekarGaussian_sq hs]
  rw [integral_const_mul, integral_gauss_three (inv_pos.2 (pow_pos hs 2)), h,
    sqrt_mul pi_pos.le, sqrt_sq hs.le]
  have h1 := pi_ne_zero
  have h2 : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
  have := hs.ne'
  field_simp

private theorem contDiff_pekarGaussian (s : ℝ) : ContDiff ℝ 1 (pekarGaussian s) :=
  contDiff_const.mul (((contDiff_norm_sq ℝ).neg.div_const _).exp)

private theorem fderiv_pekarGaussian_sq (hs : 0 < s) (x : E₃) (i : Fin 3) :
    fderiv ℝ (pekarGaussian s) x (EuclideanSpace.single i 1) ^ 2
      = x i ^ 2 / s ^ 4 * pekarGaussian s x ^ 2 := by
  have h1 : HasFDerivAt (fun y : E₃ => -‖y‖ ^ 2 / (2 * s ^ 2))
      ((2 * s ^ 2)⁻¹ • -((2 : ℕ) • innerSL ℝ x)) x := by
    have h2 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.neg.mul_const (2 * s ^ 2)⁻¹
    simp only [div_eq_mul_inv]
    exact h2
  have h3 := (h1.exp.const_mul ((π * s ^ 2) ^ (-(3 / 4) : ℝ))).fderiv
  have h4 : fderiv ℝ (pekarGaussian s) x (EuclideanSpace.single i 1)
      = -(x i / s ^ 2) * pekarGaussian s x := by
    change fderiv ℝ (fun y : E₃ => (π * s ^ 2) ^ (-(3 / 4) : ℝ)
      * exp (-‖y‖ ^ 2 / (2 * s ^ 2))) x (EuclideanSpace.single i 1) = _
    have h5 : (innerSL ℝ x) (EuclideanSpace.single i 1) = x i := by
      rw [innerSL_apply_apply, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
    rw [h3, pekarGaussian]
    simp only [FunLike.coe_smul, FunLike.coe_neg, Pi.smul_apply, Pi.neg_apply, Pi.mul_apply,
      Pi.ofNat_apply, h5, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    have := hs.ne'
    field_simp
  rw [h4, mul_pow, neg_sq, div_pow, ← pow_mul]

private theorem gradientSq_pekarGaussian (hs : 0 < s) (x : E₃) :
    gradientSq (pekarGaussian s) x = ‖x‖ ^ 2 / s ^ 4 * pekarGaussian s x ^ 2 := by
  simp only [gradientSq, fderiv_pekarGaussian_sq hs, ← Finset.sum_mul, ← Finset.sum_div,
    EuclideanSpace.real_norm_sq_eq]

/-- `∫ |x|² e^{-|x|²/s²} = (3/2) π^{3/2} s⁵`. -/
private theorem integral_norm_sq_mul_gauss (hs : 0 < s) :
    ∫ x : E₃, ‖x‖ ^ 2 * exp (-(s ^ 2)⁻¹ * ‖x‖ ^ 2) = 3 / 2 * (π * √π * s ^ 5) := by
  have hb : 0 < (s ^ 2)⁻¹ := inv_pos.2 (pow_pos hs 2)
  rw [integral_comp_norm_fin_three (fun r => r ^ 2 * exp (-(s ^ 2)⁻¹ * r ^ 2))]
  have h1 : ∫ r in Ioi (0 : ℝ), r ^ 2 * (r ^ 2 * exp (-(s ^ 2)⁻¹ * r ^ 2))
      = ∫ r in Ioi (0 : ℝ), r ^ (4 : ℝ) * exp (-(s ^ 2)⁻¹ * r ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    simp only [rpow_two]
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]
    ring
  have hG : Gamma (5 / 2) = 3 / 4 * √π := by
    rw [show (5 : ℝ) / 2 = 3 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
      show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq]
    ring
  have hp : ((s ^ 2)⁻¹) ^ (-(4 + 1) / 2 : ℝ) = s ^ 5 := by
    rw [inv_rpow (pow_nonneg hs.le 2), ← rpow_neg (pow_nonneg hs.le 2), ← rpow_natCast_mul hs.le,
      show ((2 : ℕ) : ℝ) * -(-(4 + 1) / 2) = ((5 : ℕ) : ℝ) by norm_num, rpow_natCast]
  rw [h1, integral_rpow_mul_exp_neg_mul_rpow two_pos (by norm_num) hb, hp,
    show ((4 : ℝ) + 1) / 2 = 5 / 2 by norm_num, hG]
  ring

private theorem integrable_norm_sq_mul_gauss (hs : 0 < s) :
    Integrable fun x : E₃ => ‖x‖ ^ 2 * exp (-(s ^ 2)⁻¹ * ‖x‖ ^ 2) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_norm_sq_mul_gauss hs]
  have := sqrt_pos.2 pi_pos
  have := pi_pos
  positivity

/-- **The Gaussians are states.** -/
theorem isPekarState_pekarGaussian (hs : 0 < s) : IsPekarState (pekarGaussian s) := by
  have h1 := integral_pekarGaussian_sq hs
  have hi : Integrable fun x => pekarGaussian s x ^ 2 :=
    Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
  refine ⟨contDiff_pekarGaussian s, hi, h1, fun i => ?_⟩
  refine ((integrable_norm_sq_mul_gauss hs).const_mul
    ((s ^ 4)⁻¹ * (π * √π * s ^ 3)⁻¹)).mono' ?_ (ae_of_all _ fun x => ?_)
  · exact ((((contDiff_pekarGaussian s).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).pow 2).aestronglyMeasurable
  have h2 : x i ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  rw [Real.norm_of_nonneg (sq_nonneg _), fderiv_pekarGaussian_sq hs, pekarGaussian_sq hs]
  have h3 : 0 ≤ (s ^ 4)⁻¹ * ((π * √π * s ^ 3)⁻¹ * exp (-(s ^ 2)⁻¹ * ‖x‖ ^ 2)) := by
    have := pi_pos
    have := sqrt_pos.2 pi_pos
    positivity
  refine le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_right h2 h3).trans_eq (by ring))

/-- `∫ |∇φ_s|² = 3/(2s²)`. -/
theorem pekarKinetic_pekarGaussian (hs : 0 < s) :
    pekarKinetic (pekarGaussian s) = 3 / (2 * s ^ 2) := by
  have e : ∀ x : E₃, gradientSq (pekarGaussian s) x
      = (s ^ 4)⁻¹ * (π * √π * s ^ 3)⁻¹ * (‖x‖ ^ 2 * exp (-(s ^ 2)⁻¹ * ‖x‖ ^ 2)) := by
    intro x
    rw [gradientSq_pekarGaussian hs, pekarGaussian_sq hs]
    ring
  rw [pekarKinetic]
  simp only [e]
  rw [integral_const_mul, integral_norm_sq_mul_gauss hs]
  have h1 := pi_ne_zero
  have h2 : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
  have := hs.ne'
  field_simp

/-- `∫ e^{-|x|²/(2s²)}/|x| = 4π s²`. -/
private theorem integral_gauss_div_norm (hs : 0 < s) :
    ∫ z : E₃, exp (-(2 * s ^ 2)⁻¹ * ‖z‖ ^ 2) / ‖z‖ = 4 * π * s ^ 2 := by
  have hb : 0 < (2 * s ^ 2)⁻¹ := inv_pos.2 (mul_pos two_pos (pow_pos hs 2))
  rw [integral_comp_norm_fin_three (fun r => exp (-(2 * s ^ 2)⁻¹ * r ^ 2) / r)]
  have h1 : ∫ r in Ioi (0 : ℝ), r ^ 2 * (exp (-(2 * s ^ 2)⁻¹ * r ^ 2) / r)
      = ∫ r in Ioi (0 : ℝ), r ^ (1 : ℝ) * exp (-(2 * s ^ 2)⁻¹ * r ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : r ≠ 0 := (mem_Ioi.1 hr).ne'
    simp only [rpow_two, rpow_one]
    field_simp
  have hp : ((2 * s ^ 2)⁻¹) ^ (-(1 + 1) / 2 : ℝ) = 2 * s ^ 2 := by
    rw [show (-(1 + 1) / 2 : ℝ) = -1 by norm_num, rpow_neg_one, inv_inv]
  rw [h1, integral_rpow_mul_exp_neg_mul_rpow two_pos (by norm_num) hb, hp,
    show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Gamma_one]
  ring

/-- The overlap of the densities of two Gaussians at distance `z`. -/
private theorem integral_overlap (hs : 0 < s) (z : E₃) :
    Integrable (fun y => pekarGaussian s y ^ 2 * pekarGaussian s (z + y) ^ 2) ∧
      ∫ y, pekarGaussian s y ^ 2 * pekarGaussian s (z + y) ^ 2
        = (π * √π * s ^ 3)⁻¹ ^ 2 * ((π * s ^ 2 / 2) * √(π * s ^ 2 / 2))
          * exp (-(2 * s ^ 2)⁻¹ * ‖z‖ ^ 2) := by
  have hb : 0 < 2 * (s ^ 2)⁻¹ := mul_pos two_pos (inv_pos.2 (pow_pos hs 2))
  have e : ∀ y : E₃, pekarGaussian s y ^ 2 * pekarGaussian s (z + y) ^ 2
      = (π * √π * s ^ 3)⁻¹ ^ 2 * exp (-(2 * s ^ 2)⁻¹ * ‖z‖ ^ 2)
        * exp (-(2 * (s ^ 2)⁻¹) * ‖y + (2 : ℝ)⁻¹ • z‖ ^ 2) := by
    intro y
    have hn : ‖y‖ ^ 2 + ‖z + y‖ ^ 2 = 2 * ‖y + (2 : ℝ)⁻¹ • z‖ ^ 2 + ‖z‖ ^ 2 / 2 := by
      rw [norm_add_sq_real z, norm_add_sq_real y, real_inner_smul_right, norm_smul,
        real_inner_comm z y, mul_pow, norm_inv, Real.norm_two]
      ring
    have h1 : exp (-(s ^ 2)⁻¹ * ‖y‖ ^ 2) * exp (-(s ^ 2)⁻¹ * ‖z + y‖ ^ 2)
        = exp (-(2 * s ^ 2)⁻¹ * ‖z‖ ^ 2)
          * exp (-(2 * (s ^ 2)⁻¹) * ‖y + (2 : ℝ)⁻¹ • z‖ ^ 2) := by
      rw [← exp_add, ← exp_add]
      congr 1
      rw [mul_inv]
      linear_combination -(s ^ 2)⁻¹ * hn
    rw [pekarGaussian_sq hs, pekarGaussian_sq hs, mul_assoc ((π * √π * s ^ 3)⁻¹ ^ 2), ← h1]
    ring
  have h2 : π / (2 * (s ^ 2)⁻¹) = π * s ^ 2 / 2 := by
    have := hs.ne'
    field_simp
  have hI : ∫ y : E₃, exp (-(2 * (s ^ 2)⁻¹) * ‖y + (2 : ℝ)⁻¹ • z‖ ^ 2)
      = (π * s ^ 2 / 2) * √(π * s ^ 2 / 2) := by
    rw [integral_add_right_eq_self (fun y : E₃ => exp (-(2 * (s ^ 2)⁻¹) * ‖y‖ ^ 2)),
      integral_gauss_three hb, h2]
  simp only [e]
  refine ⟨(Integrable.of_integral_ne_zero ?_).const_mul _, ?_⟩
  · rw [hI]
    have h3 : 0 < π * s ^ 2 / 2 := div_pos (mul_pos pi_pos (pow_pos hs 2)) two_pos
    exact (mul_pos h3 (sqrt_pos.2 h3)).ne'
  · rw [integral_const_mul, hI]
    ring

/-- `∬ φ_s² φ_s²/|x - y| = √2/(√π s)`. -/
theorem pekarCoulomb_pekarGaussian (hs : 0 < s) :
    pekarCoulomb (pekarGaussian s) = √2 / (√π * s) := by
  set g : E₃ → ℝ := fun y => pekarGaussian s y ^ 2 with hg
  set K : ℝ := (π * √π * s ^ 3)⁻¹ ^ 2 * ((π * s ^ 2 / 2) * √(π * s ^ 2 / 2)) with hK
  set F : E₃ × E₃ → ℝ := fun p => g p.1 * g (p.2 + p.1) / ‖p.2‖ with hF
  have hgm : Measurable g := ((contDiff_pekarGaussian s).continuous.pow 2).measurable
  have hFm : AEStronglyMeasurable F (volume.prod volume) :=
    (((hgm.comp measurable_fst).mul (hgm.comp (measurable_snd.add measurable_fst))).div
      measurable_snd.norm).aestronglyMeasurable
  have hz : ∀ z, ∫ y, F (y, z) = K * (exp (-(2 * s ^ 2)⁻¹ * ‖z‖ ^ 2) / ‖z‖) := by
    intro z
    change ∫ y, g y * g (z + y) / ‖z‖ = _
    rw [integral_div, (integral_overlap hs z).2, ← hK, mul_div_assoc]
  have hI : Integrable (fun z : E₃ => exp (-(2 * s ^ 2)⁻¹ * ‖z‖ ^ 2) / ‖z‖) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [integral_gauss_div_norm hs]
    exact (mul_pos (mul_pos (by norm_num) pi_pos) (pow_pos hs 2)).ne'
  have hFi : Integrable F (volume.prod volume) := by
    refine (integrable_prod_iff' hFm).2
      ⟨ae_of_all _ fun z => (integral_overlap hs z).1.div_const ‖z‖, ?_⟩
    refine (hI.const_mul K).congr (ae_of_all _ fun z => ?_)
    change K * (exp (-(2 * s ^ 2)⁻¹ * ‖z‖ ^ 2) / ‖z‖) = ∫ y, ‖F (y, z)‖
    rw [← hz]
    exact integral_congr_ae (ae_of_all _ fun y => (Real.norm_of_nonneg
      (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (norm_nonneg _))).symm)
  have h1 : pekarCoulomb (pekarGaussian s) = ∫ y, ∫ z, F (y, z) := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change g y * ∫ x, g x / ‖x - y‖ = ∫ z, g y * g (z + y) / ‖z‖
    rw [← integral_add_right_eq_self (fun x => g x / ‖x - y‖) y, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [add_sub_cancel_right, mul_div_assoc]
  rw [h1, integral_integral_swap (f := fun y z => F (y, z)) hFi]
  simp only [hz]
  rw [integral_const_mul, integral_gauss_div_norm hs]
  have h2 : √(π * s ^ 2 / 2) = √π * s / √2 := by
    rw [sqrt_div (mul_nonneg pi_pos.le (sq_nonneg _)), sqrt_mul pi_pos.le, sqrt_sq hs.le]
  have h3 : √π ^ 2 = π := sq_sqrt pi_pos.le
  have h4 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  have h5 := pi_ne_zero
  have h6 : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
  have h7 : √2 ≠ 0 := (sqrt_pos.2 two_pos).ne'
  have := hs.ne'
  rw [hK, h2]
  field_simp
  rw [h4]
  ring

/-- `E_α(φ_s) = 3/(4s²) - α/(√π s)`. -/
theorem pekarEnergy_pekarGaussian (α : ℝ) (hs : 0 < s) :
    pekarEnergy α (pekarGaussian s) = 3 / (4 * s ^ 2) - α / (√π * s) := by
  rw [pekarEnergy, pekarKinetic_pekarGaussian hs, pekarCoulomb_pekarGaussian hs]
  have h6 : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
  have h7 : √2 ≠ 0 := (sqrt_pos.2 two_pos).ne'
  have := hs.ne'
  field_simp
  ring

/-- **The lower bound** `inf E_α ≥ -α²/4`. -/
theorem neg_sq_div_four_le_pekarInfimum (α : ℝ) : -α ^ 2 / 4 ≤ pekarInfimum α := by
  refine le_csInf ⟨_, pekarGaussian 1, isPekarState_pekarGaussian one_pos, rfl⟩ ?_
  rintro _ ⟨φ, hφ, rfl⟩
  exact neg_sq_div_four_le_pekarEnergy α hφ

/-- **The upper bound** `inf E_α ≤ -α²/(3π)`, from the Gaussian of the best width. -/
theorem pekarInfimum_le {α : ℝ} (hα : 0 < α) : pekarInfimum α ≤ -α ^ 2 / (3 * π) := by
  have h6 : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
  have hs : 0 < 3 * √π / (2 * α) :=
    div_pos (mul_pos three_pos (sqrt_pos.2 pi_pos)) (mul_pos two_pos hα)
  refine csInf_le ⟨-α ^ 2 / 4, ?_⟩ ⟨_, isPekarState_pekarGaussian hs, ?_⟩
  · rintro _ ⟨φ, hφ, rfl⟩
    exact neg_sq_div_four_le_pekarEnergy α hφ
  · have h3 : √π ^ 2 = π := sq_sqrt pi_pos.le
    have := hα.ne'
    rw [pekarEnergy_pekarGaussian α hs]
    simp only [div_pow, mul_pow, h3]
    have := pi_ne_zero
    field_simp
    rw [h3]
    ring

end PhysicsMath.CondensedMatter.ElectronPhonon
