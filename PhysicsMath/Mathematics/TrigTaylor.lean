module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Taylor's formula for sine and cosine near zero

The expansions with an error of the order `θ⁷`, and the limits that give the first two terms of
`θ - sin θ` and `1 - cos θ`. Pure analysis; no physical assumption is used.

## Main results
- `abs_cos_sin_sub_taylor_le`
- `tendsto_sub_sin_div_pow`, `tendsto_one_sub_cos_div_pow`
-/

@[expose] public section

open Real Filter Set
open scoped Topology

namespace PhysicsMath.Mathematics

/-- Taylor's formula for cosine and sine with an error of the order `θ⁷`, for `|θ| ≤ 1`. -/
theorem abs_cos_sin_sub_taylor_le {θ : ℝ} (hθ : |θ| ≤ 1) :
    |cos θ - (1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720)| ≤ |θ| ^ 7 ∧
      |sin θ - (θ - θ ^ 3 / 6 + θ ^ 5 / 120)| ≤ |θ| ^ 7 := by
  have hn : ‖(θ : ℂ) * Complex.I‖ = |θ| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h := Complex.exp_bound (x := θ * Complex.I) (hn.trans_le hθ) (n := 7) (by norm_num)
  have hs : ∑ m ∈ Finset.range 7, ((θ : ℂ) * Complex.I) ^ m / m.factorial
      = ((1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720 : ℝ) : ℂ)
        + ((θ - θ ^ 3 / 6 + θ ^ 5 / 120 : ℝ) : ℂ) * Complex.I := by
    have h2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, h2, neg_one_mul]
    have h4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
    have h5 : Complex.I ^ 5 = Complex.I := by rw [pow_succ, h4, one_mul]
    have h6 : Complex.I ^ 6 = -1 := by rw [pow_succ, h5, ← sq, h2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_pow, h2, h3, h4, h5, h6,
      Nat.factorial]
    push_cast
    ring
  rw [hs, hn, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
  have hb : |θ| ^ 7 * (((7 : ℕ).succ : ℝ) * (((7 : ℕ).factorial : ℝ) * (7 : ℕ))⁻¹) ≤ |θ| ^ 7 :=
    mul_le_of_le_one_right (pow_nonneg (abs_nonneg θ) 7) (by norm_num [Nat.factorial])
  have h' := h.trans hb
  generalize 1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720 = c at h' ⊢
  generalize θ - θ ^ 3 / 6 + θ ^ 5 / 120 = s at h' ⊢
  have e : (cos θ : ℂ) + (sin θ : ℂ) * Complex.I - ((c : ℂ) + (s : ℂ) * Complex.I)
      = ((cos θ - c : ℝ) : ℂ) + ((sin θ - s : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e] at h'
  constructor
  · refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans h')
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero,
      Complex.ofReal_re]
  · refine le_trans (le_of_eq ?_) ((Complex.abs_im_le_norm _).trans h')
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, Complex.ofReal_im,
      zero_add]

/-- `((θ - sin θ)/θ³ - 1/6)/θ² → -1/120` for `θ → 0⁺`. -/
theorem tendsto_sub_sin_div_pow :
    Tendsto (fun θ => ((θ - sin θ) / θ ^ 3 - 1 / 6) / θ ^ 2) (𝓝[>] 0) (𝓝 (-(1 / 120))) := by
  have hmem : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have h0 : Tendsto (fun θ : ℝ => θ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hsq : Tendsto (fun θ : ℝ => θ ^ 2) (𝓝[>] 0) (𝓝 0) := by simpa using h0.pow 2
  have hr : Tendsto (fun θ => (sin θ - (θ - θ ^ 3 / 6 + θ ^ 5 / 120)) / θ ^ 5) (𝓝[>] 0)
      (𝓝 0) := by
    refine squeeze_zero_norm' (hmem.mono fun θ hθ => ?_) hsq
    have h := (abs_cos_sin_sub_taylor_le (θ := θ) (by rw [abs_of_pos hθ.1]; exact hθ.2.le)).2
    rw [abs_of_pos hθ.1] at h
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hθ.1 5), div_le_iff₀ (pow_pos hθ.1 5),
      ← pow_add]
    exact h
  have h := hr.const_sub (-(1 / 120) : ℝ)
  rw [sub_zero] at h
  refine h.congr' (hmem.mono fun θ hθ => ?_)
  have := hθ.1.ne'
  field_simp
  ring

/-- `((1 - cos θ)/θ² - 1/2)/θ² → -1/24` for `θ → 0⁺`. -/
theorem tendsto_one_sub_cos_div_pow :
    Tendsto (fun θ => ((1 - cos θ) / θ ^ 2 - 1 / 2) / θ ^ 2) (𝓝[>] 0) (𝓝 (-(1 / 24))) := by
  have hmem : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have h0 : Tendsto (fun θ : ℝ => θ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hsq : Tendsto (fun θ : ℝ => θ ^ 2) (𝓝[>] 0) (𝓝 0) := by simpa using h0.pow 2
  have hcube : Tendsto (fun θ : ℝ => θ ^ 3) (𝓝[>] 0) (𝓝 0) := by simpa using h0.pow 3
  have hr' : Tendsto (fun θ => (cos θ - (1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720)) / θ ^ 4)
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (hmem.mono fun θ hθ => ?_) hcube
    have h := (abs_cos_sin_sub_taylor_le (θ := θ) (by rw [abs_of_pos hθ.1]; exact hθ.2.le)).1
    rw [abs_of_pos hθ.1] at h
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hθ.1 4), div_le_iff₀ (pow_pos hθ.1 4),
      ← pow_add]
    exact h
  have h := ((hsq.div_const 720).const_add (-(1 / 24) : ℝ)).sub hr'
  rw [zero_div, add_zero, sub_zero] at h
  refine h.congr' (hmem.mono fun θ hθ => ?_)
  have := hθ.1.ne'
  field_simp
  ring

end PhysicsMath.Mathematics
