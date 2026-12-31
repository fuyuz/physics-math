module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds

/-!
# Taylor bounds of the cosine and moments of the sine

The two facts from which the signs of integrals of the form `∫₀^{2π} w(θ) cos (u sin θ) dθ`
follow, as for Bessel's integrals,
and an integral of powers of the cosine. Pure analysis; no physical assumption is used.

## Main results
- `integral_quartic_cos`: the integral of a quartic polynomial in `cos (k x)` over whole periods
- `sum_le_cos`: the partial sums of the series of the cosine with an even number of terms are
  lower bounds
- `integral_sin_pow_add_two_two_pi`: the recursion of the moments of `sin θ` over a period
-/

@[expose] public section

open Real intervalIntegral MeasureTheory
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

/-- The integral of a polynomial of degree four in `cos (k x)` over an interval that holds a
whole number of periods. -/
theorem integral_quartic_cos {L k : ℝ} {m : ℕ} (hm : m ≠ 0) (hL : 0 < L)
    (hk : k = 2 * Real.pi * m / L) (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    ∫ x in (0 : ℝ)..L, (c₀ + c₁ * cos (k * x) + c₂ * cos (k * x) ^ 2
        + c₃ * cos (k * x) ^ 3 + c₄ * cos (k * x) ^ 4)
      = L * (c₀ + c₂ / 2 + 3 * c₄ / 8) := by
  have k0 : k ≠ 0 := by
    have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
    have := Real.pi_ne_zero
    have := hL.ne'
    rw [hk]
    positivity
  have kL : k * L = (2 * m : ℕ) * Real.pi := by
    rw [hk, div_mul_cancel₀ _ hL.ne']
    push_cast
    ring
  have s : sin (k * L) = 0 := by rw [kL]; exact sin_nat_mul_pi _
  have pow : ∀ n : ℕ, ∫ x in (0 : ℝ)..L, cos (k * x) ^ n
      = k⁻¹ * ∫ x in (0 : ℝ)..(k * L), cos x ^ n := fun n => by
    rw [integral_comp_mul_left (fun x => cos x ^ n) k0, mul_zero, smul_eq_mul]
  have I0 : ∫ x in (0 : ℝ)..L, cos (k * x) ^ 0 = L := by simp
  have I1 : ∫ x in (0 : ℝ)..L, cos (k * x) ^ 1 = 0 := by
    rw [pow]
    simp [s]
  have I2 : ∫ x in (0 : ℝ)..L, cos (k * x) ^ 2 = L / 2 := by
    rw [pow, integral_cos_sq, s, sin_zero]
    field_simp
    ring
  have I3 : ∫ x in (0 : ℝ)..L, cos (k * x) ^ 3 = 0 := by
    rw [pow, integral_cos_pow, s, sin_zero]
    simp [s]
  have I4 : ∫ x in (0 : ℝ)..L, cos (k * x) ^ 4 = 3 * L / 8 := by
    rw [pow, integral_cos_pow, integral_cos_sq, s, sin_zero]
    push_cast
    field_simp
    ring
  have i : ∀ (c : ℝ) (n : ℕ),
      IntervalIntegrable (fun x => c * cos (k * x) ^ n) volume 0 L := fun c n =>
    (by fun_prop : Continuous fun x => c * cos (k * x) ^ n).intervalIntegrable _ _
  have e : (fun x => c₀ + c₁ * cos (k * x) + c₂ * cos (k * x) ^ 2
        + c₃ * cos (k * x) ^ 3 + c₄ * cos (k * x) ^ 4)
      = fun x => c₀ * cos (k * x) ^ 0 + c₁ * cos (k * x) ^ 1
        + c₂ * cos (k * x) ^ 2 + c₃ * cos (k * x) ^ 3 + c₄ * cos (k * x) ^ 4 := by
    funext x
    ring
  rw [e, integral_add ((((i c₀ 0).add (i c₁ 1)).add (i c₂ 2)).add (i c₃ 3)) (i c₄ 4),
    integral_add (((i c₀ 0).add (i c₁ 1)).add (i c₂ 2)) (i c₃ 3),
    integral_add ((i c₀ 0).add (i c₁ 1)) (i c₂ 2), integral_add (i c₀ 0) (i c₁ 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, I0, I1, I2, I3, I4]
  ring

end PhysicsMath.Mathematics
