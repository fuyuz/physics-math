module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The disc `|1 + 2ia| ≤ 1`

The complex numbers `a` with `|1 + 2ia| ≤ 1` form the disc of radius `½` about `i/2`. The diagonal
elements `⟨x, a x⟩` of a matrix `a` for which `1 + 2ia` is unitary lie in it.

## Main results
- `norm_sq_le_im_of_norm_one_add_le`, `norm_le_one_of_norm_one_add_le`,
  `abs_re_le_half_of_norm_one_add_le`
- `exists_norm_one_add_le_re_eq`: every real part between `-½` and `½` occurs
- `norm_one_add_expectation_le_one`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Complex Matrix

variable {a : ℂ}

/-- `|1 + 2ia| ≤ 1` means `|a|² ≤ Im a`. -/
theorem norm_sq_le_im_of_norm_one_add_le (h : ‖1 + 2 * I * a‖ ≤ 1) : ‖a‖ ^ 2 ≤ a.im := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [Complex.sq_norm, normSq_apply, one_pow] at h1
  simp only [add_re, one_re, mul_re, re_ofNat, I_re, mul_zero, im_ofNat, I_im, mul_one, sub_self,
    zero_mul, mul_im, add_zero, add_im, one_im, zero_add, zero_sub] at h1
  rw [Complex.sq_norm, normSq_apply]
  nlinarith

theorem norm_le_one_of_norm_one_add_le (h : ‖1 + 2 * I * a‖ ≤ 1) : ‖a‖ ≤ 1 := by
  have h1 := (norm_sq_le_im_of_norm_one_add_le h).trans (im_le_norm a)
  nlinarith [norm_nonneg a]

theorem abs_re_le_half_of_norm_one_add_le (h : ‖1 + 2 * I * a‖ ≤ 1) : |a.re| ≤ 1 / 2 := by
  have h1 := norm_sq_le_im_of_norm_one_add_le h
  rw [Complex.sq_norm, normSq_apply] at h1
  refine abs_le_of_sq_le_sq ?_ (by norm_num)
  nlinarith [sq_nonneg (a.im - 1 / 2)]

/-- Every real number between `-½` and `½` is the real part of a point of the circle. -/
theorem exists_norm_one_add_le_re_eq {t : ℝ} (ht : |t| ≤ 1 / 2) :
    ∃ a : ℂ, ‖1 + 2 * I * a‖ ≤ 1 ∧ a.re = t := by
  have h0 : 0 ≤ 1 / 4 - t ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs] at this
    linarith
  refine ⟨⟨t, 1 / 2 - √(1 / 4 - t ^ 2)⟩, ?_, rfl⟩
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (le_of_eq ?_)
  rw [Complex.sq_norm, normSq_apply, one_pow]
  simp only [add_re, one_re, mul_re, re_ofNat, I_re, mul_zero, im_ofNat, I_im, mul_one, sub_self,
    zero_mul, mul_im, add_zero, add_im, one_im, zero_add, zero_sub]
  linear_combination (4 : ℝ) * Real.sq_sqrt h0

/-- **The diagonal elements of a unitary matrix** `1 + 2ia`: for a unit vector `x` the number
`⟨x, a x⟩` satisfies `|1 + 2i⟨x, a x⟩| ≤ 1`. -/
theorem norm_one_add_expectation_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : Matrix ι ι ℂ} (hS : 1 + (2 * I) • a ∈ unitaryGroup ι ℂ) {x : ι → ℂ}
    (hx : star x ⬝ᵥ x = 1) : ‖1 + 2 * I * (star x ⬝ᵥ a *ᵥ x)‖ ≤ 1 := by
  set S := 1 + (2 * I) • a with hSdef
  have h1 : 1 + 2 * I * (star x ⬝ᵥ a *ᵥ x) = star x ⬝ᵥ S *ᵥ x := by
    rw [hSdef, add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, hx,
      smul_eq_mul]
  have hn : ∀ y : ι → ℂ, star y ⬝ᵥ y = 1 → ‖WithLp.toLp 2 y‖ = 1 := fun y hy => by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), EuclideanSpace.inner_toLp_toLp, dotProduct_comm, hy,
      RCLike.one_re, Real.sqrt_one]
  have h2 : star (S *ᵥ x) ⬝ᵥ (S *ᵥ x) = 1 := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff'.1 hS, one_mulVec, hx]
  have h3 := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 x) (WithLp.toLp 2 (S *ᵥ x))
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, hn x hx, hn _ h2, one_mul] at h3
  rwa [h1]

end PhysicsMath.Mathematics
