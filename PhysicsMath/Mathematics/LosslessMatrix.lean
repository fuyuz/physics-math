module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Ring

/-!
# `2 × 2` matrices with real diagonal, imaginary off-diagonal entries and determinant one

These matrices `[[a, ib], [ic, d]]` with `a, b, c, d` real and `ad + bc = 1` form a group (a form
of `SU(1,1)`) that preserves `Re (u v*)` for the pair `(u, v)` on which it acts. Pure algebra; no
physical assumption is used.

## Main results
- `IsLossless.mul`, `IsLossless.prod`: closedness under products
- `IsLossless.re_mul_conj_mulVec`: `Re (u v*)` is preserved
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

end IsLossless

end PhysicsMath.Mathematics
