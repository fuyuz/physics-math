module

public import PhysicsMath.Mathematics.GaussianMellin
public import PhysicsMath.QuantumMechanics.LandauZener.ExactSolution

/-!
# Weber functions on the diagonal of the complex plane

`U_s((1 + i) τ)` for real `τ`, the waves of a constant field: their derivative, and their decay
for `τ → ∞`. Pure analysis; no physical assumption is used.

## Main results
- `hasDerivAt_weberFunction_diagonal`
- `tendsto_weberFunction_diagonal`

## Not covered
The leading term of `U_s((1 + i) τ)` and the behaviour for `τ → -∞`.

## References
- F. Sauter, *Über das Verhalten eines Elektrons im homogenen elektrischen Feld nach der
  relativistischen Theorie Diracs*, Z. Phys. 69, 742 (1931)
-/

@[expose] public section

open Complex Filter PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.LandauZener
open scoped Topology

namespace PhysicsMath.QuantumFieldTheory.ParticleCreation

/-- The derivative of `U_s((1 + i) τ)` with respect to `τ`. -/
theorem hasDerivAt_weberFunction_diagonal {s : ℂ} (hs : 0 < s.re) (τ : ℝ) :
    HasDerivAt (fun τ : ℝ => weberFunction s ((1 + I) * τ))
      ((1 + I) * (-((1 + I) * τ / 2) * weberFunction s ((1 + I) * τ)
        - weberFunction (s + 1) ((1 + I) * τ))) τ := by
  have h := (hasDerivAt_weberFunction hs ((1 + I) * τ)).comp (τ : ℂ)
    ((hasDerivAt_id (τ : ℂ)).const_mul (1 + I))
  rw [mul_one, mul_comm _ (1 + I)] at h
  exact h.comp_ofReal

/-- `U_s((1 + i) τ) → 0` for `τ → ∞`, if `Re s > 0`. -/
theorem tendsto_weberFunction_diagonal {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun τ : ℝ => weberFunction s ((1 + I) * τ)) atTop (𝓝 0) := by
  have hw : 0 < (1 + I : ℂ).re := by simp
  have h := (tendsto_cpow_mul_gaussianMellin hs hw).norm.mul (tendsto_rpow_neg_atTop hs)
  rw [mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_gt_atTop 0] with τ hτ
  have he : ‖cexp (-(((1 + I) * τ) ^ 2 / 4))‖ = 1 := by
    have e : -(((1 + I) * τ) ^ 2 / 4) = ((-(τ ^ 2 / 2) : ℝ) : ℂ) * I := by
      push_cast
      linear_combination (-(τ : ℂ) ^ 2 / 4) * I_sq
    rw [e, norm_exp_ofReal_mul_I]
  rw [weberFunction, norm_mul, he, one_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hτ,
    mul_right_comm, ← Real.rpow_add hτ, add_neg_cancel, Real.rpow_zero, one_mul]

end PhysicsMath.QuantumFieldTheory.ParticleCreation
