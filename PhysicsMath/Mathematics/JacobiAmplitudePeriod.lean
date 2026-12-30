module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import PhysicsMath.Mathematics.JacobiAmplitude

/-!
# The period of Jacobi's amplitude

The integrand of `F` has the period `π`, so that `F(u + π) = F(u) + 2K` and
`am(x + 2K) = am x + π`. Pure analysis; no physical assumption is used.

## Main results
- `ellipticF_add_pi`, `jacobiAm_add_two_mul`
-/

@[expose] public section

open Real MeasureTheory

namespace PhysicsMath.Mathematics

variable {k : ℝ}

/-- `F(u + π) = F(u) + 2 F(π/2)`. -/
theorem ellipticF_add_pi (hk : k ^ 2 < 1) (u : ℝ) :
    ellipticF k (u + π) = ellipticF k u + 2 * ellipticF k (π / 2) := by
  have hc : Continuous fun ψ => (√(1 - k ^ 2 * sin ψ ^ 2))⁻¹ := by
    refine (by fun_prop : Continuous fun ψ => √(1 - k ^ 2 * sin ψ ^ 2)).inv₀ fun ψ => ?_
    refine (sqrt_pos.2 (sub_pos.2 ?_)).ne'
    exact (mul_le_of_le_one_right (sq_nonneg k) (sin_sq_le_one ψ)).trans_lt hk
  have hp : Function.Periodic (fun ψ => (√(1 - k ^ 2 * sin ψ ^ 2))⁻¹) π := fun ψ => by
    simp only [sin_add_pi, neg_sq]
  have h := Function.Periodic.intervalIntegral_add_eq hp u 0
  rw [zero_add] at h
  rw [← ellipticF_pi hk, ellipticF, ellipticF, ellipticF,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 u)
      (hc.intervalIntegrable u (u + π)), h]

/-- `am(x + 2K) = am x + π`, where `K = F(π/2)`. -/
theorem jacobiAm_add_two_mul (hk : k ^ 2 < 1) (x : ℝ) :
    jacobiAm k (x + 2 * ellipticF k (π / 2)) = jacobiAm k x + π := by
  have h := jacobiAm_ellipticF hk (jacobiAm k x + π)
  rwa [ellipticF_add_pi hk, ellipticF_jacobiAm hk] at h

end PhysicsMath.Mathematics
