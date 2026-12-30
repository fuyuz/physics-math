module

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.NumberTheory.Harmonic.Defs

/-!
# Integrals that give harmonic numbers

Pure analysis; nothing is assumed about nature.

## Main results
- `one_sub_pow_div_one_sub`: `(1 - zᵐ)/(1 - z) = ∑_{j<m} zʲ`
- `integral_one_add_sq_mul_one_sub_pow_div`:
  `∫₀¹ (1+z²)(1-zᵐ)/(1-z) dz = H_m + H_{m+2} - 3/2`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Set

theorem one_sub_pow_div_one_sub {z : ℝ} (hz : z ≠ 1) (m : ℕ) :
    (1 - z ^ m) / (1 - z) = ∑ j ∈ Finset.range m, z ^ j := by
  rw [geom_sum_eq hz, ← neg_div_neg_eq, neg_sub, neg_sub]

/-- **`∫₀¹ (1+z²)(1-zᵐ)/(1-z) dz = H_m + H_{m+2} - 3/2`.** -/
theorem integral_one_add_sq_mul_one_sub_pow_div (m : ℕ) :
    ∫ z in (0 : ℝ)..1, (1 + z ^ 2) * (1 - z ^ m) / (1 - z)
      = (harmonic m : ℝ) + (harmonic (m + 2) : ℝ) - 3 / 2 := by
  have h1 : ∫ z in (0 : ℝ)..1, (1 + z ^ 2) * (1 - z ^ m) / (1 - z)
      = ∫ z in (0 : ℝ)..1, ∑ j ∈ Finset.range m, (z ^ j + z ^ (j + 2)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with z hz _
    rw [mul_div_assoc, one_sub_pow_div_one_sub hz, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∀ n : ℕ, (harmonic n : ℝ) = ∑ j ∈ Finset.range n, ((j : ℝ) + 1)⁻¹ := fun n => by
    simp [harmonic]
  have h3 : ∀ j : ℕ, ∫ z in (0 : ℝ)..1, (z ^ j + z ^ (j + 2))
      = ((j : ℝ) + 1)⁻¹ + (((j + 2 : ℕ) : ℝ) + 1)⁻¹ := fun j => by
    rw [intervalIntegral.integral_add ((continuous_pow j).intervalIntegrable _ _)
      ((continuous_pow (j + 2)).intervalIntegrable _ _), integral_pow, integral_pow]
    simp
  rw [h1, intervalIntegral.integral_finsetSum fun j _ => by
    exact Continuous.intervalIntegrable (by fun_prop) _ _]
  simp only [h3, Finset.sum_add_distrib, h2]
  have h4 : ∑ j ∈ Finset.range (m + 2), ((j : ℝ) + 1)⁻¹
      = 3 / 2 + ∑ j ∈ Finset.range m, (((j + 2 : ℕ) : ℝ) + 1)⁻¹ := by
    rw [add_comm m 2, Finset.sum_range_add]
    congr 1
    · norm_num [Finset.sum_range_succ]
    · exact Finset.sum_congr rfl fun j _ => by rw [add_comm 2 j]
  rw [h4]
  ring

end PhysicsMath.Mathematics
