module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The disc `|1 + 2ia| ≤ 1` and the elements of a unitary matrix `1 + 2ia`

The complex numbers `a` with `|1 + 2ia| ≤ 1` form the disc of radius `½` about `i/2`. The diagonal
elements `⟨x, a x⟩` of a matrix `a` for which `1 + 2ia` is unitary lie in it, and the elements of
`a` off the diagonal have modulus at most `½`.

## Main results
- `norm_sq_le_im_of_norm_one_add_le`, `norm_le_one_of_norm_one_add_le`,
  `abs_re_le_half_of_norm_one_add_le`
- `exists_norm_one_add_le_re_eq`: every real part between `-½` and `½` occurs
- `norm_one_add_expectation_le_one`
- `norm_le_half_of_unitary`, `exists_unitary_norm_eq`: the elements of `a` off the diagonal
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

/-- **The elements of `a` off the diagonal**: if `1 + 2ia` is unitary, `|a_fi| ≤ ½` for `f ≠ i`,
since the elements of a unitary matrix have modulus at most one. -/
theorem norm_le_half_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] {a : Matrix ι ι ℂ}
    (hS : 1 + (2 * I) • a ∈ unitaryGroup ι ℂ) {f i : ι} (hfi : f ≠ i) : ‖a f i‖ ≤ 1 / 2 := by
  have h := entry_norm_bound_of_unitary hS f i
  rw [Matrix.add_apply, one_apply_ne hfi, zero_add, Matrix.smul_apply, smul_eq_mul, norm_mul,
    norm_mul, RCLike.norm_ofNat, norm_I, mul_one] at h
  linarith

/-- Every value between `0` and `½` occurs: the rotation by the angle with sine `2t`. -/
theorem exists_unitary_norm_eq {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 1 / 2) :
    ∃ a : Matrix (Fin 2) (Fin 2) ℂ, 1 + (2 * I) • a ∈ unitaryGroup (Fin 2) ℂ ∧ ‖a 1 0‖ = t := by
  set c := √(1 - (2 * t) ^ 2) with hc
  have hcs : c ^ 2 + (2 * t) ^ 2 = 1 := by
    have : 0 ≤ 1 - (2 * t) ^ 2 := by nlinarith
    rw [hc, Real.sq_sqrt this]
    ring
  have hC : (c : ℂ) ^ 2 + (2 * (t : ℂ)) ^ 2 = 1 := by exact_mod_cast hcs
  set R : Matrix (Fin 2) (Fin 2) ℂ := !![(c : ℂ), -(2 * t); 2 * t, c] with hR
  have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  have hS : 1 + (2 * I) • ((2 * I)⁻¹ • (R - 1)) = R := by
    rw [smul_inv_smul₀ h2I, add_sub_cancel]
  refine ⟨(2 * I)⁻¹ • (R - 1), ?_, ?_⟩
  · rw [hS, mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hR, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;>
      first
        | linear_combination hC
        | ring
  · have e : ((2 * I)⁻¹ • (R - 1)) 1 0 = (2 * I)⁻¹ * (2 * t) := by
      simp [hR]
    rw [e, norm_mul, norm_inv, norm_mul, norm_mul, RCLike.norm_ofNat, norm_I, norm_real,
      Real.norm_of_nonneg h0]
    ring

end PhysicsMath.Mathematics
