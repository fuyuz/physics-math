module

public import PhysicsMath.Mathematics.LogCosIntegral
public import PhysicsMath.StatisticalMechanics.IsingModel.Onsager.FreeEnergy

/-!
# Onsager's formula as a double integral

`½ log (2 sinh 2K₁) + (1/2π) ∫₀^π ε(q) dq
  = log 2 + ½ (2π)⁻² ∫∫ log (cosh 2K₁ cosh 2K₂ - sinh 2K₁ cos θ₁ - sinh 2K₂ cos θ₂) dθ₁ dθ₂`,

the integrals over `[0, 2π]`.

## Physical assumptions
Those of `FreeEnergy`.

## Main definitions
- `onsagerArg`: the argument of the logarithm

## Main results
- `onsagerArg_nonneg`: the argument of the logarithm is not negative
- `onsagerFreeEntropy_eq_integral`: the double integral

## References
- L. Onsager, *Crystal statistics. I. A two-dimensional model with an order-disorder transition*,
  Phys. Rev. **65**, 117 (1944)
-/

@[expose] public section

namespace PhysicsMath.StatisticalMechanics.IsingModel

open Real MeasureTheory intervalIntegral PhysicsMath.Mathematics

variable {K₁ K₂ : ℝ}

/-- `cosh 2K₁ cosh 2K₂ - sinh 2K₁ cos θ₁ - sinh 2K₂ cos θ₂`. -/
noncomputable def onsagerArg (K₁ K₂ θ₁ θ₂ : ℝ) : ℝ :=
  cosh (2 * K₁) * cosh (2 * K₂) - sinh (2 * K₁) * cos θ₁ - sinh (2 * K₂) * cos θ₂

theorem onsagerArg_comm (K₁ K₂ θ₁ θ₂ : ℝ) : onsagerArg K₁ K₂ θ₁ θ₂ = onsagerArg K₂ K₁ θ₂ θ₁ := by
  rw [onsagerArg, onsagerArg]
  ring

theorem onsagerArg_eq (hK₁ : 0 < K₁) (hK₂ : 0 ≤ K₂) (θ₁ q : ℝ) :
    onsagerArg K₁ K₂ θ₁ q
      = sinh (2 * K₁) * (cosh (onsagerEnergy K₁ K₂ q) - cos θ₁) := by
  have hs : sinh (2 * K₁) ≠ 0 := (sinh_pos_iff.mpr (mul_pos two_pos hK₁)).ne'
  rw [cosh_onsagerEnergy hK₁ hK₂, dispersionArg, cosh_two_dualCoupling hK₁,
    sinh_two_dualCoupling hK₁, onsagerArg]
  field_simp
  ring

/-- The argument of the logarithm is not negative. -/
theorem onsagerArg_nonneg (hK₁ : 0 < K₁) (hK₂ : 0 ≤ K₂) (θ₁ θ₂ : ℝ) :
    0 ≤ onsagerArg K₁ K₂ θ₁ θ₂ := by
  rw [onsagerArg_eq hK₁ hK₂]
  exact mul_nonneg (sinh_nonneg_iff.mpr (by positivity))
    (sub_nonneg.mpr ((cos_le_one θ₁).trans (one_le_cosh _)))

/-- The integral over `θ₁` gives the one-particle energy. -/
theorem integral_log_onsagerArg (hK₁ : 0 < K₁) (hK₂ : 0 ≤ K₂) (q : ℝ) (hq : cos q ≠ 1) :
    ∫ θ in (0 : ℝ)..2 * π, log (onsagerArg K₁ K₂ θ q)
      = 2 * π * (onsagerEnergy K₁ K₂ q + log (sinh (2 * K₁)) - log 2) := by
  have hs : 0 < sinh (2 * K₁) := sinh_pos_iff.mpr (mul_pos two_pos hK₁)
  have he := onsagerEnergy_pos hK₁ hK₂ hq
  have h : ∀ θ : ℝ, log (onsagerArg K₁ K₂ θ q)
      = log (sinh (2 * K₁)) + log (cosh (onsagerEnergy K₁ K₂ q) - cos θ) := fun θ => by
    have hpos : 0 < cosh (onsagerEnergy K₁ K₂ q) - cos θ :=
      sub_pos.mpr ((cos_le_one θ).trans_lt (one_lt_cosh.mpr he.ne'))
    rw [onsagerArg_eq hK₁ hK₂, log_mul hs.ne' hpos.ne']
  simp only [h]
  rw [integral_add intervalIntegrable_const (intervalIntegrable_log_cosh_sub_cos _),
    intervalIntegral.integral_const, integral_log_cosh_sub_cos he.le, smul_eq_mul]
  ring

/-- **Onsager's formula** as a double integral. -/
theorem onsagerFreeEntropy_eq_integral (hK₁ : 0 < K₁) (hK₂ : 0 ≤ K₂) :
    onsagerFreeEntropy K₁ K₂ = log 2
      + (∫ θ₂ in (0 : ℝ)..2 * π, ∫ θ₁ in (0 : ℝ)..2 * π, log (onsagerArg K₁ K₂ θ₁ θ₂))
        / (2 * (2 * π) ^ 2) := by
  have hs : 0 < sinh (2 * K₁) := sinh_pos_iff.mpr (mul_pos two_pos hK₁)
  have hae : ∀ᵐ q : ℝ, q ∈ Set.uIoc 0 (2 * π) →
      (∫ θ₁ in (0 : ℝ)..2 * π, log (onsagerArg K₁ K₂ θ₁ q))
        = 2 * π * (onsagerEnergy K₁ K₂ q + (log (sinh (2 * K₁)) - log 2)) := by
    have hc : {q : ℝ | cos q = 1}.Countable := by
      refine (Set.countable_range fun n : ℤ => (n : ℝ) * (2 * π)).mono fun q h => ?_
      exact (cos_eq_one_iff q).mp h
    filter_upwards [hc.ae_notMem volume] with q hq _
    rw [integral_log_onsagerArg hK₁ hK₂ q hq, add_sub_assoc]
  rw [integral_congr_ae hae, intervalIntegral.integral_const_mul,
    integral_add ((continuous_onsagerEnergy hK₁ hK₂).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const,
    integral_onsagerEnergy_two_pi hK₁ hK₂,
    onsagerFreeEntropy, log_mul two_ne_zero hs.ne', smul_eq_mul]
  have hπ := pi_ne_zero
  field_simp
  ring

end PhysicsMath.StatisticalMechanics.IsingModel
