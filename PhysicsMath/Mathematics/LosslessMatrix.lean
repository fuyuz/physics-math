module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring

/-!
# `2 × 2` matrices with real diagonal, imaginary off-diagonal entries and determinant one

These matrices `[[a, ib], [ic, d]]` with `a, b, c, d` real and `ad + bc = 1` form a group (a form
of `SU(1,1)`) that preserves `Re (u v*)` for the pair `(u, v)` on which it acts. Pure algebra; no
physical assumption is used.

## Main results
- `IsLossless.mul`, `IsLossless.prod`: closedness under products
- `IsLossless.re_mul_conj_mulVec`: `Re (u v*)` is preserved
- `IsLossless.input_ne_inv_mul`: the growing part of a power does not cancel between positive
  admittances
-/

@[expose] public section

open Complex Matrix
open scoped ComplexConjugate

namespace PhysicsMath.Mathematics

/-- A matrix with real diagonal, imaginary off-diagonal entries and determinant `1`. -/
structure IsLossless (m : Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  /-- The first diagonal entry is real. -/
  im_zero_zero : (m 0 0).im = 0
  /-- The second diagonal entry is real. -/
  im_one_one : (m 1 1).im = 0
  /-- The upper off-diagonal entry is imaginary. -/
  re_zero_one : (m 0 1).re = 0
  /-- The lower off-diagonal entry is imaginary. -/
  re_one_zero : (m 1 0).re = 0
  /-- The determinant is `1`. -/
  det_eq_one : m.det = 1

namespace IsLossless

variable {m n : Matrix (Fin 2) (Fin 2) ℂ}

theorem one : IsLossless (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨by simp, by simp, by simp, by simp, det_one⟩

theorem mul (h : IsLossless m) (k : IsLossless n) : IsLossless (m * n) := by
  refine ⟨?_, ?_, ?_, ?_, by rw [det_mul, h.det_eq_one, k.det_eq_one, one_mul]⟩ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h.im_zero_zero, h.im_one_one, h.re_zero_one,
      h.re_one_zero, k.im_zero_zero, k.im_one_one, k.re_zero_one, k.re_one_zero]

theorem prod {l : List (Matrix (Fin 2) (Fin 2) ℂ)} (h : ∀ m ∈ l, IsLossless m) :
    IsLossless l.prod := by
  induction l with
  | nil => exact one
  | cons a l ih =>
    rw [List.prod_cons]
    exact (h a (by simp)).mul (ih fun m hm => h m (by simp [hm]))

/-- **`Re (u v*)` is preserved**. -/
theorem re_mul_conj_mulVec (h : IsLossless m) (w : Fin 2 → ℂ) :
    ((m *ᵥ w) 0 * conj ((m *ᵥ w) 1)).re = (w 0 * conj (w 1)).re := by
  have hd := congrArg Complex.re h.det_eq_one
  rw [det_fin_two] at hd
  simp only [Complex.sub_re, Complex.mul_re, h.im_zero_zero, h.re_zero_one, h.re_one_zero,
    mul_zero, zero_mul, sub_zero, zero_sub, one_re, sub_neg_eq_add] at hd
  simp only [mulVec, dotProduct, Fin.sum_univ_two, map_add, map_mul, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im, conj_re, conj_im, h.im_zero_zero,
    h.im_one_one, h.re_zero_one, h.re_one_zero]
  linear_combination ((w 0).re * (w 1).re + (w 0).im * (w 1).im) * hd

/-- **No cancellation of the growing part**: for a lossless matrix with a real eigenvalue `l`,
`|l| > 1`, and positive `y`, `z`, the number `(y, 1) m (1, z)ᵀ` differs from
`l⁻¹ (y, 1) (1, z)ᵀ`. -/
theorem input_ne_inv_mul (h : IsLossless m) {l y z : ℝ} (hl : 1 < |l|)
    (htr : m.trace = l + (l : ℂ)⁻¹) (hy : 0 < y) (hz : 0 < z) :
    y * (m 0 0 + m 0 1 * z) + (m 1 0 + m 1 1 * z) ≠ (l : ℂ)⁻¹ * (y + z) := by
  intro h0
  have hl0 : l ≠ 0 := by
    rintro rfl
    norm_num at hl
  set a := (m 0 0).re with ha
  set b := (m 0 1).im with hb
  set c := (m 1 0).im with hc
  set d := (m 1 1).re with hd
  have m00 : m 0 0 = a := Complex.ext rfl (by simp [h.im_zero_zero])
  have m11 : m 1 1 = d := Complex.ext rfl (by simp [h.im_one_one])
  have m01 : m 0 1 = b * I := Complex.ext (by simp [h.re_zero_one]) (by simp [hb])
  have m10 : m 1 0 = c * I := Complex.ext (by simp [h.re_one_zero]) (by simp [hc])
  have hdet : a * d + b * c = 1 := by
    have e := h.det_eq_one
    rw [det_fin_two, m00, m11, m01, m10] at e
    have e' : (((a * d + b * c : ℝ)) : ℂ) = 1 := by
      push_cast
      linear_combination e + (b : ℂ) * c * I_sq
    exact_mod_cast e'
  have htrace : a + d = l + l⁻¹ := by
    rw [trace_fin_two, m00, m11] at htr
    exact_mod_cast htr
  have e : (((a - l⁻¹) * y + (d - l⁻¹) * z : ℝ) : ℂ) + ((b * y * z + c : ℝ) : ℂ) * I = 0 := by
    rw [m00, m11, m01, m10] at h0
    push_cast
    linear_combination h0
  have hre := congrArg Complex.re e
  have him := congrArg Complex.im e
  simp only [add_re, add_im, ofReal_re, ofReal_im, re_ofReal_mul, im_ofReal_mul, I_re, I_im,
    mul_zero, mul_one, add_zero, zero_add, zero_re, zero_im] at hre him
  have hc' : c = -(b * y * z) := by linear_combination him
  have hroot : l⁻¹ ^ 2 - (a + d) * l⁻¹ + 1 = 0 := by
    rw [htrace]
    field_simp
    ring
  have hprod : (a - l⁻¹) * (d - l⁻¹) = b ^ 2 * y * z := by
    linear_combination hroot + hdet - b * hc'
  have hsq : y * (a - l⁻¹) ^ 2 + z * (b ^ 2 * y * z) = 0 := by
    linear_combination (a - l⁻¹) * hre - z * hprod
  have h1 : 0 ≤ y * (a - l⁻¹) ^ 2 := by positivity
  have h3 : 0 ≤ z * (b ^ 2 * y * z) := by positivity
  have hb0 : b = 0 := by
    have h4 : z * (b ^ 2 * y * z) = 0 := by linarith
    simpa [hz.ne', hy.ne'] using h4
  have ha0 : a = l⁻¹ := by
    have h4 : y * (a - l⁻¹) ^ 2 = 0 := by linarith
    simpa [hy.ne', sub_eq_zero] using h4
  have hd0 : d = l⁻¹ := by
    rw [ha0, sub_self, zero_mul, zero_add, mul_eq_zero, or_iff_left hz.ne', sub_eq_zero] at hre
    exact hre
  have : l = l⁻¹ := by linear_combination hd0 + ha0 - htrace
  have h5 : |l| * |l| = 1 := by
    rw [← abs_mul]
    nth_rw 2 [this]
    rw [mul_inv_cancel₀ hl0, abs_one]
  nlinarith

end IsLossless

end PhysicsMath.Mathematics
