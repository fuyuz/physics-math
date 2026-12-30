module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds

/-!
# Taylor bounds of the cosine and moments of the sine

The two facts from which the signs of integrals of the form `∫₀^{2π} w(θ) cos (u sin θ) dθ`
follow, as for Bessel's integrals. Pure analysis; no physical assumption is used.

## Main results
- `sum_le_cos`: the partial sums of the series of the cosine with an even number of terms are
  lower bounds
- `integral_sin_pow_add_two_two_pi`: the recursion of the moments of `sin θ` over a period
-/

@[expose] public section

open Real
open scoped Nat

namespace PhysicsMath.Mathematics

/-- A partial sum of the cosine series with an even number of terms is at most the cosine. -/
theorem sum_le_cos (x : ℝ) {n : ℕ} (hn : Even n) (hn0 : n ≠ 0) :
    ∑ m ∈ Finset.range n, (-1) ^ m * x ^ (2 * m) / (2 * m)! ≤ cos x := by
  rcases eq_or_ne x 0 with rfl | hx
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    simp [Finset.sum_range_succ']
  exact (sum_lt_cos hx hn hn0).le

/-- `∫₀^{2π} sin^{n+2} = (n+1)/(n+2) ∫₀^{2π} sinⁿ`. -/
theorem integral_sin_pow_add_two_two_pi (n : ℕ) :
    ∫ θ in (0 : ℝ)..2 * π, sin θ ^ (n + 2)
      = (n + 1) / (n + 2) * ∫ θ in (0 : ℝ)..2 * π, sin θ ^ n := by
  rw [integral_sin_pow]
  simp

end PhysicsMath.Mathematics
