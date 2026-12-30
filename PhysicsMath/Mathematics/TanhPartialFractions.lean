module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# The partial fractions of the hyperbolic tangent

`π coth (π y) = 1/y + ∑ 2y / (y² + (n+1)²)` and
`tanh x = ∑ 2x / (x² + π² (n + 1/2)²)`, from the partial fractions of the cotangent.
Pure analysis; no physical assumption is used.

## Main results
- `hasSum_coth`, `hasSum_tanh`
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- `π coth (π y) = 1/y + ∑ 2y / (y² + (n+1)²)`, from the partial fractions of the cotangent. -/
theorem hasSum_coth {y : ℝ} (hy : y ≠ 0) :
    HasSum (fun n : ℕ => 2 * y / (y ^ 2 + (n + 1) ^ 2))
      (π * cosh (π * y) / sinh (π * y) - 1 / y) := by
  set z : ℂ := y * Complex.I with hz
  have hzm : z ∈ Complex.integerComplement := by
    rintro ⟨m, hm⟩
    have := congrArg Complex.im hm
    rw [Complex.intCast_im, hz, Complex.im_ofReal_mul, Complex.I_im, mul_one] at this
    exact hy this.symm
  -- the series of the cotangent at `z = iy`
  have hterm : ∀ n : ℕ, cotTerm z n
      = -Complex.I * ((2 * y / (y ^ 2 + (n + 1) ^ 2) : ℝ) : ℂ) := by
    intro n
    have h1 : z - (n + 1) ≠ 0 := by
      intro h
      exact hzm ⟨(n + 1 : ℕ), by push_cast; linear_combination -h⟩
    have h2 : z + (n + 1) ≠ 0 := by
      intro h
      exact hzm ⟨-(n + 1 : ℕ), by push_cast; linear_combination -h⟩
    have h3 : (y : ℂ) ^ 2 + (n + 1) ^ 2 ≠ 0 := by
      have : (0 : ℝ) < y ^ 2 + (n + 1) ^ 2 := by positivity
      exact_mod_cast this.ne'
    rw [cotTerm]
    push_cast
    rw [div_add_div _ _ h1 h2, mul_div_assoc', div_eq_div_iff (mul_ne_zero h1 h2) h3, hz]
    linear_combination (2 * (y : ℂ) ^ 3 * Complex.I) * Complex.I_sq
  have hs := (summable_cotTerm hzm).hasSum
  have hval : ∑' n, cotTerm z n = π * Complex.cot (π * z) - 1 / z := (cot_series_rep' hzm).symm
  have hcot : (π : ℂ) * Complex.cot (π * z) - 1 / z
      = -Complex.I * ((π * cosh (π * y) / sinh (π * y) - 1 / y : ℝ) : ℂ) := by
    have h1 : (π : ℂ) * z = (π * y : ℝ) * Complex.I := by
      rw [hz]
      push_cast
      ring
    have hsinh : (sinh (π * y) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (sinh_ne_zero.2 (mul_ne_zero pi_ne_zero hy))
    have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy
    rw [h1, Complex.cot_eq_cos_div_sin, Complex.cos_mul_I, Complex.sin_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, hz]
    push_cast at hsinh ⊢
    field_simp
    rw [Complex.I_sq]
    ring
  rw [hval, hcot] at hs
  simp only [hterm] at hs
  exact Complex.hasSum_ofReal.1 ((hasSum_mul_left_iff (neg_ne_zero.2 Complex.I_ne_zero)).1 hs)

/-- **The partial fractions of the hyperbolic tangent**:
`tanh x = ∑ 2x / (x² + π² (n + 1/2)²)`. -/
theorem hasSum_tanh (x : ℝ) :
    HasSum (fun n : ℕ => 2 * x / (x ^ 2 + (π * (n + 1 / 2)) ^ 2)) (tanh x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  set y := x / π with hy
  have hy0 : y ≠ 0 := div_ne_zero hx pi_ne_zero
  have hxy : π * y = x := mul_div_cancel₀ _ pi_ne_zero
  set f : ℕ → ℝ := fun n => 2 * y / (y ^ 2 + ((n + 1) / 2) ^ 2) with hf
  set g : ℕ → ℝ := fun n => 2 * y / (y ^ 2 + (n + 1) ^ 2) with hg
  -- the series at `2y`, split into its even and odd terms
  have h2 : HasSum f (2 * (π * cosh (π * (2 * y)) / sinh (π * (2 * y)) - 1 / (2 * y))) := by
    have hfe : f = fun n : ℕ => 2 * (2 * (2 * y) / ((2 * y) ^ 2 + ((n : ℝ) + 1) ^ 2)) := by
      funext n
      have : (0 : ℝ) < (2 * y) ^ 2 + ((n : ℝ) + 1) ^ 2 := by positivity
      have : (0 : ℝ) < y ^ 2 + (((n : ℝ) + 1) / 2) ^ 2 := by positivity
      simp only [hf]
      field_simp
    rw [hfe]
    exact (hasSum_coth (mul_ne_zero two_ne_zero hy0)).mul_left 2
  have hodd : (fun n => f (2 * n + 1)) = g := by
    funext n
    simp only [hf, hg]
    push_cast
    ring
  have hg' := hasSum_coth hy0
  have heven : Summable fun n => f (2 * n) :=
    h2.summable.comp_injective (mul_right_injective₀ two_ne_zero)
  have hsum := tsum_even_add_odd (f := f) heven (by rw [hodd]; exact hg'.summable)
  rw [hodd, h2.tsum_eq, hg'.tsum_eq] at hsum
  have hE := heven.hasSum
  have hval : ∑' n, f (2 * n) = π * tanh x := by
    have hs : sinh x ≠ 0 := sinh_ne_zero.2 hx
    have hc : cosh x ≠ 0 := (cosh_pos x).ne'
    have h2x : π * (2 * y) = 2 * x := by
      rw [← hxy]
      ring
    rw [eq_sub_of_add_eq hsum, h2x, hxy, sinh_two_mul, cosh_two_mul, tanh_eq_sinh_div_cosh]
    field_simp
    ring
  rw [hval] at hE
  have hfin := hE.mul_left π⁻¹
  rw [inv_mul_cancel_left₀ pi_ne_zero] at hfin
  refine hfin.congr_fun fun n => ?_
  have : (0 : ℝ) < x ^ 2 + (π * (n + 1 / 2)) ^ 2 := by
    have := pi_pos
    positivity
  have h3 : (0 : ℝ) < y ^ 2 + ((((2 * n : ℕ) : ℝ) + 1) / 2) ^ 2 := by positivity
  simp only [hf]
  rw [hy] at h3 ⊢
  push_cast at h3 ⊢
  field_simp

end PhysicsMath.Mathematics
