module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bessel's integral of order one, and its first zero

`J₁ u = (1/2π) ∫₀^{2π} cos (θ - u sin θ) dθ`, Bessel's integral, as `J₀` in
`Mathematics/BesselZero`. Integration by parts gives `J₁ u = (u/2π) ∫₀^{2π} cos² θ cos (u sin θ)
dθ`, and Taylor's polynomials of the cosine locate the first positive zero. Pure analysis; no
physical assumption is used.

## Main definitions
- `besselOne u`: `J₁ u`
- `cosSqIntegral u`: `∫₀^{2π} cos² θ cos (u sin θ) dθ = 2π J₁ u/u`

## Main results
- `two_pi_mul_besselOne`: `2π J₁ u = u ∫₀^{2π} cos² θ cos (u sin θ) dθ`
- `cosSqIntegral_pos`: it is positive for `0 ≤ u ≤ 3.8`
- `exists_cosSqIntegral_eq_zero`: **the first zero of `J₁` lies between `3.8` and `3.9`**
-/

@[expose] public section

open Real intervalIntegral Set
open scoped Nat

namespace PhysicsMath.Mathematics

/-- **Bessel's integral** `J₁ u = (1/2π) ∫₀^{2π} cos (θ - u sin θ) dθ`. -/
noncomputable def besselOne (u : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, cos (θ - u * sin θ)

/-- `∫₀^{2π} cos² θ cos (u sin θ) dθ`, which is `2π J₁ u/u`. -/
noncomputable def cosSqIntegral (u : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * π, cos θ ^ 2 * cos (u * sin θ)

theorem continuous_cosSqIntegral : Continuous cosSqIntegral :=
  continuous_parametric_intervalIntegral_of_continuous'
    (f := fun u θ => cos θ ^ 2 * cos (u * sin θ)) (by fun_prop) 0 (2 * π)

theorem two_pi_mul_besselOne (u : ℝ) : 2 * π * besselOne u = u * cosSqIntegral u := by
  have h1 : 2 * π * besselOne u = ∫ θ in (0 : ℝ)..2 * π, cos (θ - u * sin θ) := by
    rw [besselOne, mul_inv_cancel_left₀ two_pi_pos.ne']
  have h2 : ∫ θ in (0 : ℝ)..2 * π, cos θ * cos (u * sin θ) = 0 := by
    have h := integral_comp_mul_deriv (a := 0) (b := 2 * π) (f := sin) (f' := cos)
      (g := fun x => cos (u * x)) (fun x _ => hasDerivAt_sin x) continuous_cos.continuousOn
      (by fun_prop)
    simp only [Function.comp_apply, sin_zero, sin_two_pi, integral_same] at h
    simpa only [mul_comm] using h
  have h3 : ∫ θ in (0 : ℝ)..2 * π, sin θ * sin (u * sin θ) = u * cosSqIntegral u := by
    have hv : ∀ θ : ℝ, HasDerivAt (fun θ => sin (u * sin θ)) (cos (u * sin θ) * (u * cos θ)) θ :=
      fun θ => ((hasDerivAt_sin θ).const_mul u).sin
    have h := integral_mul_deriv_eq_deriv_mul (a := 0) (b := 2 * π)
      (u := fun θ => sin (u * sin θ)) (v := fun θ => -cos θ)
      (u' := fun θ => cos (u * sin θ) * (u * cos θ)) (v' := sin)
      (fun θ _ => hv θ) (fun θ _ => by simpa using (hasDerivAt_cos θ).fun_neg)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    simp only [sin_two_pi, sin_zero, mul_zero, zero_mul, sub_zero, zero_sub] at h
    rw [cosSqIntegral, ← intervalIntegral.integral_const_mul]
    simp only [mul_comm (sin _) (sin (u * sin _))]
    rw [h, ← intervalIntegral.integral_neg]
    exact integral_congr fun θ _ => by ring
  rw [h1]
  simp only [cos_sub]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), h2, h3, zero_add]

/-! ### The first zero -/

private theorem integral_cos_sq_mul_sin_pow (n : ℕ) :
    ∫ θ in (0 : ℝ)..2 * π, cos θ ^ 2 * sin θ ^ n
      = (∫ θ in (0 : ℝ)..2 * π, sin θ ^ n) / (n + 2) := by
  have h : ∫ θ in (0 : ℝ)..2 * π, cos θ ^ 2 * sin θ ^ n
      = (∫ θ in (0 : ℝ)..2 * π, sin θ ^ n) - ∫ θ in (0 : ℝ)..2 * π, sin θ ^ (n + 2) := by
    rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine integral_congr fun θ _ => ?_
    rw [cos_sq']
    ring
  have h2 : ∫ θ in (0 : ℝ)..2 * π, sin θ ^ (n + 2)
      = (n + 1) / (n + 2) * ∫ θ in (0 : ℝ)..2 * π, sin θ ^ n := by
    rw [integral_sin_pow]
    simp
  have hn : (n : ℝ) + 2 ≠ 0 := by positivity
  rw [h, h2]
  field_simp
  ring

/-- The integrals `∫₀^{2π} cos² θ sin^{2m} θ dθ` for `m ≤ 6`. -/
private theorem integral_moments :
    (∫ θ in (0 : ℝ)..2 * π, cos θ ^ 2 * sin θ ^ 0) = π
    ∧ (∫ θ in (0 : ℝ)..2 * π, cos θ ^ 2 * sin θ ^ 2) = π / 4
    ∧ (∫ θ in (0 : ℝ)..2 * π, cos θ ^ 2 * sin θ ^ 4) = π / 8
    ∧ (∫ θ in (0 : ℝ)..2 * π, cos θ ^ 2 * sin θ ^ 6) = 5 * π / 64
    ∧ (∫ θ in (0 : ℝ)..2 * π, cos θ ^ 2 * sin θ ^ 8) = 7 * π / 128
    ∧ (∫ θ in (0 : ℝ)..2 * π, cos θ ^ 2 * sin θ ^ 10) = 21 * π / 512
    ∧ (∫ θ in (0 : ℝ)..2 * π, cos θ ^ 2 * sin θ ^ 12) = 33 * π / 1024 := by
  have step : ∀ (n : ℕ) (c : ℝ), ∫ θ in (0 : ℝ)..2 * π, sin θ ^ n = c →
      ∫ θ in (0 : ℝ)..2 * π, sin θ ^ (n + 2) = (n + 1) / (n + 2) * c := by
    intro n c h
    rw [integral_sin_pow, h]
    simp
  have h0 : ∫ θ in (0 : ℝ)..2 * π, sin θ ^ 0 = 2 * π := by simp
  have h2 : ∫ θ in (0 : ℝ)..2 * π, sin θ ^ 2 = π :=
    (step 0 _ h0).trans (by push_cast; ring)
  have h4 : ∫ θ in (0 : ℝ)..2 * π, sin θ ^ 4 = 3 * π / 4 :=
    (step 2 _ h2).trans (by push_cast; ring)
  have h6 : ∫ θ in (0 : ℝ)..2 * π, sin θ ^ 6 = 5 * π / 8 :=
    (step 4 _ h4).trans (by push_cast; ring)
  have h8 : ∫ θ in (0 : ℝ)..2 * π, sin θ ^ 8 = 35 * π / 64 :=
    (step 6 _ h6).trans (by push_cast; ring)
  have h10 : ∫ θ in (0 : ℝ)..2 * π, sin θ ^ 10 = 63 * π / 128 :=
    (step 8 _ h8).trans (by push_cast; ring)
  have h12 : ∫ θ in (0 : ℝ)..2 * π, sin θ ^ 12 = 231 * π / 512 :=
    (step 10 _ h10).trans (by push_cast; ring)
  simp only [integral_cos_sq_mul_sin_pow, h0, h2, h4, h6, h8, h10, h12]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring

private theorem integral_cos_sq_mul_polynomial (a : ℕ → ℝ) (N : ℕ) :
    ∫ θ in (0 : ℝ)..2 * π, cos θ ^ 2 * ∑ m ∈ Finset.range N, a m * sin θ ^ (2 * m)
      = ∑ m ∈ Finset.range N, a m * ∫ θ in (0 : ℝ)..2 * π, cos θ ^ 2 * sin θ ^ (2 * m) := by
  simp only [Finset.mul_sum]
  rw [integral_finsetSum fun m _ => Continuous.intervalIntegrable (by fun_prop) _ _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  exact integral_congr fun θ _ => by ring

private theorem taylor_ten_le_cos (x : ℝ) :
    ∑ m ∈ Finset.range 6, (-1) ^ m / (2 * m)! * x ^ (2 * m) ≤ cos x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Finset.sum_range_succ]
  have h := sum_lt_cos hx (n := 6) (by decide) (by norm_num)
  refine le_of_eq_of_le (Finset.sum_congr rfl fun m _ => ?_) h.le
  ring

private theorem cos_le_taylor_twelve (x : ℝ) :
    cos x ≤ ∑ m ∈ Finset.range 7, (-1) ^ m / (2 * m)! * x ^ (2 * m) := by
  refine (cos_le_sum x (n := 7) (by decide)).trans_eq (Finset.sum_congr rfl fun m _ => ?_)
  ring

private theorem integral_taylor (u : ℝ) (N : ℕ) :
    ∫ θ in (0 : ℝ)..2 * π,
        cos θ ^ 2 * ∑ m ∈ Finset.range N, (-1) ^ m / (2 * m)! * (u * sin θ) ^ (2 * m)
      = ∑ m ∈ Finset.range N, (-1) ^ m / (2 * m)! * u ^ (2 * m)
          * ∫ θ in (0 : ℝ)..2 * π, cos θ ^ 2 * sin θ ^ (2 * m) := by
  rw [← integral_cos_sq_mul_polynomial fun m => (-1) ^ m / (2 * m)! * u ^ (2 * m)]
  refine integral_congr fun θ _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_pow]
  ring

/-- `J₁ u/u > 0` for `0 ≤ u ≤ 3.8`. -/
theorem cosSqIntegral_pos {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 3.8) : 0 < cosSqIntegral u := by
  have h : ∫ θ in (0 : ℝ)..2 * π,
        cos θ ^ 2 * ∑ m ∈ Finset.range 6, (-1) ^ m / (2 * m)! * (u * sin θ) ^ (2 * m)
      ≤ cosSqIntegral u := by
    refine integral_mono_on two_pi_pos.le (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ _ => ?_
    exact mul_le_mul_of_nonneg_left (taylor_ten_le_cos (u * sin θ)) (sq_nonneg _)
  rw [integral_taylor] at h
  refine lt_of_lt_of_le ?_ h
  obtain ⟨m0, m2, m4, m6, m8, m10, -⟩ := integral_moments
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceMul, Nat.factorial, m0, m2,
    m4, m6, m8, m10]
  have hs : 0 ≤ 14.44 - u ^ 2 := by
    have := pow_le_pow_left₀ hu hu' 2
    norm_num at this ⊢
    linarith
  -- a polynomial in `14.44 - u²` with positive coefficients
  have hP : 0 < 1 - u ^ 2 / 8 + (u ^ 2) ^ 2 / 192 - (u ^ 2) ^ 3 / 9216 + (u ^ 2) ^ 4 / 737280
      - (u ^ 2) ^ 5 / 88473600 := by
    set t := u ^ 2 with ht
    set s := 14.44 - t with hs'
    have e : t = 14.44 - s := by rw [hs']; ring
    rw [e]
    norm_num
    ring_nf
    nlinarith [hs, pow_nonneg hs 2, pow_nonneg hs 3, pow_nonneg hs 4, pow_nonneg hs 5]
  refine lt_of_lt_of_eq (mul_pos pi_pos hP) ?_
  norm_num [Nat.succ_eq_add_one]
  ring

/-- `J₁ 3.9/3.9 < 0`. -/
theorem cosSqIntegral_neg : cosSqIntegral 3.9 < 0 := by
  have h : cosSqIntegral 3.9 ≤ ∫ θ in (0 : ℝ)..2 * π,
      cos θ ^ 2 * ∑ m ∈ Finset.range 7, (-1) ^ m / (2 * m)! * (3.9 * sin θ) ^ (2 * m) := by
    refine integral_mono_on two_pi_pos.le (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ _ => ?_
    exact mul_le_mul_of_nonneg_left (cos_le_taylor_twelve (3.9 * sin θ)) (sq_nonneg _)
  rw [integral_taylor] at h
  refine lt_of_le_of_lt h ?_
  obtain ⟨m0, m2, m4, m6, m8, m10, m12⟩ := integral_moments
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceMul, Nat.factorial, m0, m2,
    m4, m6, m8, m10, m12]
  refine lt_of_eq_of_lt (b := π * -(139 / 10000 : ℝ)
    + π * (139 / 10000 + (1 - 3.9 ^ 2 / 8 + 3.9 ^ 4 / 192 - 3.9 ^ 6 / 9216 + 3.9 ^ 8 / 737280
      - 3.9 ^ 10 / 88473600 + 3.9 ^ 12 / 14863564800))) ?_ ?_
  · norm_num [Nat.succ_eq_add_one]
    ring
  · rw [← mul_add]
    exact mul_neg_of_pos_of_neg pi_pos (by norm_num)

/-- **The first positive zero of `J₁` lies between `3.8` and `3.9`** (it is `3.8317…`). -/
theorem exists_cosSqIntegral_eq_zero : ∃ u ∈ Ioo (3.8 : ℝ) 3.9, cosSqIntegral u = 0 :=
  intermediate_value_Ioo' (by norm_num) continuous_cosSqIntegral.continuousOn
    ⟨cosSqIntegral_neg, cosSqIntegral_pos (by norm_num) le_rfl⟩

end PhysicsMath.Mathematics
