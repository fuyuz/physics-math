module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhysicsMath.Mathematics.BoseIntegrals
public import PhysicsMath.Mathematics.FermiIntegrals

/-!
# Fermi integrals from Bose integrals

Since `1/(eˣ + 1) = 1/(eˣ - 1) - 2/(e^(2x) - 1)`, for `n ≥ 1`
`∫₀^∞ xⁿ/(eˣ + 1) = (1 - 2^(-n)) ∫₀^∞ xⁿ/(eˣ - 1)`. Pure analysis; no physical assumption is used.

## Main results
- `integral_pow_mul_fermi`
- `integral_cube_mul_fermi`: `∫₀^∞ x³/(eˣ + 1) dx = 7π⁴/120`
- `integral_sq_mul_fermi_eq`: `∫₀^∞ x²/(eˣ + 1) = (3/4) ∫₀^∞ x²/(eˣ - 1)`
-/

@[expose] public section

open Real MeasureTheory Set

namespace PhysicsMath.Mathematics

private theorem integrableOn_pow_div_exp_sub_one {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (fun x : ℝ => x ^ n / (exp x - 1)) (Ioi 0) := by
  have hs : (1 : ℝ) < n + 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  by_contra h
  have h1 := integral_rpow_div_exp_sub_one hs
  simp only [add_sub_cancel_right, rpow_natCast] at h1
  rw [integral_undef h] at h1
  have hsum : Summable fun k : ℕ => 1 / (k : ℝ) ^ ((n : ℝ) + 1) :=
    summable_one_div_nat_rpow.2 hs
  have h2 : 0 < ∑' k : ℕ, 1 / (k : ℝ) ^ ((n : ℝ) + 1) :=
    hsum.tsum_pos (fun k => by positivity) 1 (by simp)
  exact (mul_pos (Gamma_pos_of_pos (by positivity)) h2).ne h1

/-- **The Fermi integrals are fractions of the Bose integrals**:
`∫ xⁿ/(eˣ + 1) = (1 - 2^(-n)) ∫ xⁿ/(eˣ - 1)` for `n ≥ 1`. -/
theorem integral_pow_mul_fermi {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in Ioi (0 : ℝ), x ^ n * fermi x
      = (1 - (2 ^ n)⁻¹) * ∫ x in Ioi (0 : ℝ), x ^ n / (exp x - 1) := by
  have h1 := integrableOn_pow_div_exp_sub_one hn
  -- the Bose integrand at `2x`
  have h2 : IntegrableOn (fun x : ℝ => (2 * x) ^ n / (exp (2 * x) - 1)) (Ioi 0) := by
    refine (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ => x ^ n / (exp x - 1)) 0
      two_pos).2 ?_
    rwa [mul_zero]
  have h3 : ∫ x in Ioi (0 : ℝ), (2 * x) ^ n / (exp (2 * x) - 1)
      = 2⁻¹ * ∫ x in Ioi (0 : ℝ), x ^ n / (exp x - 1) := by
    rw [integral_comp_mul_left_Ioi (fun x : ℝ => x ^ n / (exp x - 1)) 0 two_pos, mul_zero,
      smul_eq_mul]
  have e : EqOn (fun x : ℝ => x ^ n * fermi x)
      (fun x => x ^ n / (exp x - 1)
        - (2 / 2 ^ n) * ((2 * x) ^ n / (exp (2 * x) - 1))) (Ioi 0) := fun x (hx : 0 < x) => by
    have hm : exp x - 1 ≠ 0 := (sub_pos.2 (one_lt_exp_iff.2 hx)).ne'
    have hp : exp x + 1 ≠ 0 := by positivity
    have h4 : exp (2 * x) - 1 = (exp x - 1) * (exp x + 1) := by
      rw [two_mul, exp_add]
      ring
    simp only [fermi]
    rw [h4, mul_pow]
    have : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_sub h1 (h2.const_mul _),
    integral_const_mul, h3]
  ring

/-- `∫₀^∞ x³/(eˣ + 1) dx = 7π⁴/120 = (7/8) π⁴/15`. -/
theorem integral_cube_mul_fermi : ∫ x in Ioi (0 : ℝ), x ^ 3 * fermi x = 7 * π ^ 4 / 120 := by
  rw [integral_pow_mul_fermi (by norm_num), integral_cube_div_exp_sub_one]
  ring

/-- `∫₀^∞ x²/(eˣ + 1) = (3/4) ∫₀^∞ x²/(eˣ - 1)`. -/
theorem integral_sq_mul_fermi_eq :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * fermi x = 3 / 4 * ∫ x in Ioi (0 : ℝ), x ^ 2 / (exp x - 1) := by
  rw [integral_pow_mul_fermi one_le_two]
  norm_num

end PhysicsMath.Mathematics
