module

public import PhysicsMath.Mathematics.GaussianIntegrationByParts
public import PhysicsMath.Mathematics.GaussianProduct
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The length of a standard Gaussian vector

The distribution of `√(∑ g_i²)` for independent standard Gaussian variables: the radial density
in `n` dimensions, and in particular `r e^{-r²/2}` in the plane (Rayleigh) and
`√(2/π) r² e^{-r²/2}` in space (Maxwell). Pure probability theory; no physical assumption is
used.

## Main results
- `integral_length_stdGaussianPi`: in any dimension
- `integral_length_two`, `integral_length_three`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set Real

namespace PhysicsMath.Mathematics

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The average of a function of the length of a standard Gaussian vector as a radial integral. -/
theorem integral_length_stdGaussianPi {n : ℕ} [NeZero n] (f : ℝ → F) :
    ∫ g, f (√(∑ i, g i ^ 2)) ∂stdGaussianPi (Fin n)
      = (n : ℝ) • volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) •
        ∫ r in Ioi (0 : ℝ), r ^ (n - 1) • ((√(2 * π))⁻¹ ^ n * exp (-r ^ 2 / 2)) • f r := by
  have hpdf : ∀ g : Fin n → ℝ, ∏ i, gaussianPDFReal 0 1 (g i)
      = (√(2 * π))⁻¹ ^ n * exp (-(√(∑ i, g i ^ 2)) ^ 2 / 2) := fun g => by
    rw [sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), ← Finset.sum_neg_distrib,
      Finset.sum_div, exp_sum]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : ∫ g, f (√(∑ i, g i ^ 2)) ∂stdGaussianPi (Fin n)
      = ∫ g : Fin n → ℝ, ((√(2 * π))⁻¹ ^ n * exp (-(√(∑ i, g i ^ 2)) ^ 2 / 2))
          • f (√(∑ i, g i ^ 2)) := by
    rw [stdGaussianPi, pi_gaussianReal_eq_withDensity one_ne_zero,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun g => ?_)
    simp only
    rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _),
      hpdf]
  have h2 : ∫ x : EuclideanSpace ℝ (Fin n), ((√(2 * π))⁻¹ ^ n * exp (-‖x‖ ^ 2 / 2)) • f ‖x‖
      = ∫ g : Fin n → ℝ, ((√(2 * π))⁻¹ ^ n * exp (-(√(∑ i, g i ^ 2)) ^ 2 / 2))
          • f (√(∑ i, g i ^ 2)) := by
    rw [← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
    refine integral_congr_ae (.of_forall fun g => ?_)
    simp only [EuclideanSpace.norm_eq, norm_eq_abs, sq_abs]
  rw [h1, ← h2, integral_fun_norm_addHaar volume
    fun r => ((√(2 * π))⁻¹ ^ n * exp (-r ^ 2 / 2)) • f r, finrank_euclideanSpace_fin,
    ← Nat.cast_smul_eq_nsmul ℝ]

/-- **The length of a Gaussian vector in the plane** has the density `r e^{-r²/2}`. -/
theorem integral_length_two (f : ℝ → F) :
    ∫ g, f (√(∑ i, g i ^ 2)) ∂stdGaussianPi (Fin 2)
      = ∫ r in Ioi (0 : ℝ), (r * exp (-r ^ 2 / 2)) • f r := by
  have h : volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = π := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two]
    simp [pi_pos.le]
  rw [integral_length_stdGaussianPi, h, smul_smul, ← integral_smul]
  refine integral_congr_ae (.of_forall fun r => ?_)
  simp only [smul_smul]
  congr 1
  rw [inv_pow, sq_sqrt two_pi_pos.le]
  have := pi_ne_zero
  push_cast
  field_simp

/-- **The length of a Gaussian vector in space** has the density `√(2/π) r² e^{-r²/2}`. -/
theorem integral_length_three (f : ℝ → F) :
    ∫ g, f (√(∑ i, g i ^ 2)) ∂stdGaussianPi (Fin 3)
      = ∫ r in Ioi (0 : ℝ), (√(2 / π) * r ^ 2 * exp (-r ^ 2 / 2)) • f r := by
  have h : volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = π * 4 / 3 := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal (by positivity)]
  have hc : ((3 : ℕ) : ℝ) * (π * 4 / 3) * (√(2 * π))⁻¹ ^ 3 = √(2 / π) := by
    have hs : √(2 * π) ^ 2 = 2 * π := sq_sqrt two_pi_pos.le
    have h2 : √(2 / π) * √(2 * π) = 2 := by
      rw [← sqrt_mul (by positivity)]
      have : 2 / π * (2 * π) = 2 ^ 2 := by
        field_simp
      rw [this, sqrt_sq zero_le_two]
    have h0 : √(2 * π) ≠ 0 := (sqrt_pos.2 two_pi_pos).ne'
    rw [eq_div_of_mul_eq h0 h2, inv_pow, pow_succ, hs]
    have := pi_ne_zero
    push_cast
    field_simp
    norm_num
  rw [integral_length_stdGaussianPi, h, smul_smul, ← integral_smul]
  refine integral_congr_ae (.of_forall fun r => ?_)
  simp only [smul_smul]
  congr 1
  rw [← hc]
  ring

end PhysicsMath.Mathematics
