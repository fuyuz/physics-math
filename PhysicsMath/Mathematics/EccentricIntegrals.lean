module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import PhysicsMath.Mathematics.EllipseAngleIntegral

/-!
# The integrals `∫₀^{2π} du/(1 - e cos u)ⁿ`

For `|e| < 1` and `n = 1, …, 5`. Pure analysis; no physical assumption is used.

## Main results
- `integral_inv_one_sub_mul_cos_pow_one`: `2π/√(1 - e²)`
- `integral_inv_one_sub_mul_cos_recursion`
- `integral_inv_one_sub_mul_cos_pow_two` … `pow_five`
-/

@[expose] public section

open Real intervalIntegral

namespace PhysicsMath.Mathematics

variable {e : ℝ}

theorem one_sub_mul_cos_pos_of_abs_lt_one (he : |e| < 1) (u : ℝ) : 0 < 1 - e * cos u := by
  have h : |e * cos u| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one u)).trans_lt he
  linarith [le_abs_self (e * cos u)]

/-- The integrand `(1 - e cos u)⁻ⁿ`. -/
noncomputable def invOneSubMulCos (e : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  ((1 - e * cos u) ^ n)⁻¹

theorem continuous_invOneSubMulCos (he : |e| < 1) (n : ℕ) : Continuous (invOneSubMulCos e n) :=
  Continuous.inv₀ (by fun_prop) fun u =>
    pow_ne_zero _ (one_sub_mul_cos_pos_of_abs_lt_one he u).ne'

theorem periodic_invOneSubMulCos (e : ℝ) (n : ℕ) :
    Function.Periodic (invOneSubMulCos e n) (2 * π) := fun u => by
  simp only [invOneSubMulCos, cos_add_two_pi]

theorem integral_inv_one_sub_mul_cos_pow_one (he : |e| < 1) :
    ∫ u in (0 : ℝ)..2 * π, invOneSubMulCos e 1 u = 2 * π / √(1 - e ^ 2) := by
  have h1 := abs_lt.1 he
  have h := integral_inv_add_mul_cos_sin_sq (a := 1 - e) (b := 1 + e) (by linarith [h1.2])
    (by linarith [h1.1])
  rw [show (1 - e) * (1 + e) = 1 - e ^ 2 by ring] at h
  rw [← h]
  set f : ℝ → ℝ := fun θ => ((1 - e) * cos θ ^ 2 + (1 + e) * sin θ ^ 2)⁻¹ with hf
  have hfg : ∀ θ, f θ = invOneSubMulCos e 1 (2 * θ) := fun θ => by
    simp only [hf, invOneSubMulCos, pow_one, cos_two_mul']
    congr 1
    linear_combination sin_sq_add_cos_sq θ
  have hper : Function.Periodic f π := fun θ => by
    simp only [hf, cos_add_pi, sin_add_pi, neg_sq]
  have hc : Continuous f := by
    rw [funext hfg]
    exact (continuous_invOneSubMulCos he 1).comp (continuous_const.mul continuous_id)
  have h2 : ∫ θ in (0 : ℝ)..2 * π, f θ = 2 * ∫ θ in (0 : ℝ)..π, f θ := by
    have hp := hper.intervalIntegral_add_eq π 0
    rw [zero_add, ← two_mul] at hp
    rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 π)
      (hc.intervalIntegrable π (2 * π)), hp, two_mul]
  have h3 : ∫ u in (0 : ℝ)..2 * π, invOneSubMulCos e 1 u = 2 * ∫ θ in (0 : ℝ)..π, f θ := by
    have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := π) (invOneSubMulCos e 1)
      (two_ne_zero (α := ℝ))
    rw [mul_zero] at h
    simp only [← hfg, smul_eq_mul] at h
    rw [h]
    ring
  rw [h2, h3]

/-- **The recursion** `n (1 - e²) J_{n+1} = (2n - 1) J_n - (n - 1) J_{n-1}`, here with
`n = m + 1`. -/
theorem integral_inv_one_sub_mul_cos_recursion (he : |e| < 1) (m : ℕ) :
    (m + 1) * (1 - e ^ 2) * ∫ u in (0 : ℝ)..2 * π, invOneSubMulCos e (m + 2) u
      = (2 * m + 1) * (∫ u in (0 : ℝ)..2 * π, invOneSubMulCos e (m + 1) u)
        - m * ∫ u in (0 : ℝ)..2 * π, invOneSubMulCos e m u := by
  have hD := fun u => (one_sub_mul_cos_pos_of_abs_lt_one he u).ne'
  have hd : ∀ u, HasDerivAt (fun u => e * sin u * invOneSubMulCos e (m + 1) u)
      ((m + 1) * (1 - e ^ 2) * invOneSubMulCos e (m + 2) u
        - (2 * m + 1) * invOneSubMulCos e (m + 1) u + m * invOneSubMulCos e m u) u := by
    intro u
    have h1 : HasDerivAt (fun u => 1 - e * cos u) (e * sin u) u :=
      (((hasDerivAt_cos u).const_mul e).const_sub 1).congr_deriv (by ring)
    have h2 := (h1.fun_pow (m + 1)).fun_inv (pow_ne_zero _ (hD u))
    refine (((hasDerivAt_sin u).const_mul e).fun_mul h2).congr_deriv ?_
    have hs : sin u ^ 2 = 1 - cos u ^ 2 := sin_sq u
    have := hD u
    simp only [invOneSubMulCos, Nat.add_sub_cancel, pow_succ]
    push_cast
    field_simp
    linear_combination (-(e ^ 2) * (m + 1)) * hs
  have hi : ∀ n : ℕ, IntervalIntegrable (invOneSubMulCos e n) MeasureTheory.volume 0 (2 * π) :=
    fun n => (continuous_invOneSubMulCos he n).intervalIntegrable _ _
  have i1 := (hi (m + 2)).const_mul ((m + 1) * (1 - e ^ 2))
  have i2 := (hi (m + 1)).const_mul (2 * m + 1)
  have i3 := (hi m).const_mul (m : ℝ)
  have h := integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π) (fun u _ => hd u)
    ((i1.sub i2).add i3)
  rw [intervalIntegral.integral_add (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, sin_two_pi, sin_zero] at h
  simp only [mul_zero, zero_mul, sub_self] at h
  linear_combination h

private theorem integral_pow_zero : ∫ u in (0 : ℝ)..2 * π, invOneSubMulCos e 0 u = 2 * π := by
  simp [invOneSubMulCos]

private theorem sq_sqrt_pos (he : |e| < 1) :
    0 < √(1 - e ^ 2) ∧ √(1 - e ^ 2) ^ 2 = 1 - e ^ 2 := by
  have h : 0 < 1 - e ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one e).2 he)
  exact ⟨sqrt_pos.2 h, sq_sqrt h.le⟩

theorem integral_inv_one_sub_mul_cos_pow_two (he : |e| < 1) :
    ∫ u in (0 : ℝ)..2 * π, invOneSubMulCos e 2 u
      = 2 * π / √(1 - e ^ 2) ^ 3 := by
  obtain ⟨hs, hs2⟩ := sq_sqrt_pos he
  have h := integral_inv_one_sub_mul_cos_recursion he 0
  rw [integral_inv_one_sub_mul_cos_pow_one he] at h
  set s := √(1 - e ^ 2)
  simp only [← hs2] at h ⊢
  norm_num only [Nat.cast_zero] at h
  have := hs.ne'
  field_simp at h ⊢
  linear_combination h

theorem integral_inv_one_sub_mul_cos_pow_three (he : |e| < 1) :
    ∫ u in (0 : ℝ)..2 * π, invOneSubMulCos e 3 u
      = π * (2 + e ^ 2) / √(1 - e ^ 2) ^ 5 := by
  obtain ⟨hs, hs2⟩ := sq_sqrt_pos he
  have h := integral_inv_one_sub_mul_cos_recursion he 1
  rw [integral_inv_one_sub_mul_cos_pow_one he, integral_inv_one_sub_mul_cos_pow_two he] at h
  have he2 : e ^ 2 = 1 - √(1 - e ^ 2) ^ 2 := by linear_combination hs2
  set s := √(1 - e ^ 2)
  simp only [← hs2] at h ⊢
  simp only [he2] at h ⊢
  norm_num only [Nat.cast_one] at h
  have := hs.ne'
  field_simp at h ⊢
  linear_combination h

theorem integral_inv_one_sub_mul_cos_pow_four (he : |e| < 1) :
    ∫ u in (0 : ℝ)..2 * π, invOneSubMulCos e 4 u
      = π * (2 + 3 * e ^ 2) / √(1 - e ^ 2) ^ 7 := by
  obtain ⟨hs, hs2⟩ := sq_sqrt_pos he
  have h := integral_inv_one_sub_mul_cos_recursion he 2
  rw [integral_inv_one_sub_mul_cos_pow_two he, integral_inv_one_sub_mul_cos_pow_three he] at h
  have he2 : e ^ 2 = 1 - √(1 - e ^ 2) ^ 2 := by linear_combination hs2
  set s := √(1 - e ^ 2)
  simp only [← hs2] at h ⊢
  simp only [he2] at h ⊢
  norm_num only [Nat.cast_ofNat] at h
  have := hs.ne'
  field_simp at h ⊢
  linear_combination h / 3

theorem integral_inv_one_sub_mul_cos_pow_five (he : |e| < 1) :
    ∫ u in (0 : ℝ)..2 * π, invOneSubMulCos e 5 u
      = π * (8 + 24 * e ^ 2 + 3 * e ^ 4) / (4 * √(1 - e ^ 2) ^ 9) := by
  obtain ⟨hs, hs2⟩ := sq_sqrt_pos he
  have h := integral_inv_one_sub_mul_cos_recursion he 3
  rw [integral_inv_one_sub_mul_cos_pow_three he, integral_inv_one_sub_mul_cos_pow_four he] at h
  have he2 : e ^ 2 = 1 - √(1 - e ^ 2) ^ 2 := by linear_combination hs2
  have he4 : e ^ 4 = (1 - √(1 - e ^ 2) ^ 2) ^ 2 := by
    rw [← he2]
    ring
  set s := √(1 - e ^ 2)
  simp only [← hs2, he4] at h ⊢
  simp only [he2] at h ⊢
  norm_num only [Nat.cast_ofNat] at h
  have := hs.ne'
  field_simp at h ⊢
  linear_combination h

end PhysicsMath.Mathematics
