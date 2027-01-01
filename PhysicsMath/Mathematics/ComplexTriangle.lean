module

public import Mathlib.Analysis.Complex.Angle
public import Mathlib.Geometry.Euclidean.Triangle

/-!
# Triangles in the complex plane

Three complex numbers with `z₁ + z₂ + z₃ = 0` are the sides of a triangle. Its angles are the
arguments of `-z₂/z₁`, `-z₃/z₂` and `-z₁/z₃` up to their sign. For `x + y = z` the lengths of the
sides give the vertex `x/z` up to complex conjugation.

No physical assumption is used.

## Main results
- `abs_arg_add_abs_arg_add_abs_arg`: the angles of a triangle add up to `π`
- `coe_arg_add_arg_add_arg`: the oriented angles add up to `π` modulo `2π`
- `triangleVertex`, `div_eq_triangleVertex_or_conj`: a triangle is fixed by the lengths of its
  sides up to reflection
-/

@[expose] public section

open Complex InnerProductGeometry
open scoped ComplexConjugate

namespace PhysicsMath.Mathematics

variable {x y z z₁ z₂ z₃ : ℂ}

/-- **The angles of a triangle** with the sides `z₁`, `z₂`, `z₃` add up to `π`. -/
theorem abs_arg_add_abs_arg_add_abs_arg (h : z₁ + z₂ + z₃ = 0) (h1 : z₁ ≠ 0) (h2 : z₂ ≠ 0)
    (h3 : z₃ ≠ 0) :
    |arg (-z₂ / z₁)| + |arg (-z₃ / z₂)| + |arg (-z₁ / z₃)| = Real.pi := by
  have hs := angle_add_angle_sub_add_angle_sub_eq_pi z₁ (neg_ne_zero.2 h2)
  have e1 : z₁ - -z₂ = -z₃ := by linear_combination h
  have e2 : -z₂ - z₁ = z₃ := by linear_combination -h
  have a1 : angle z₁ (-z₂) = |arg (-z₂ / z₁)| := by
    rw [angle_comm, Complex.angle_eq_abs_arg (neg_ne_zero.2 h2) h1]
  have a2 : angle (-z₂) z₃ = |arg (-z₃ / z₂)| := by
    rw [angle_comm, ← angle_neg_neg, neg_neg, Complex.angle_eq_abs_arg (neg_ne_zero.2 h3) h2]
  have a3 : angle z₁ (-z₃) = |arg (-z₁ / z₃)| := by
    rw [← angle_neg_neg, neg_neg, Complex.angle_eq_abs_arg (neg_ne_zero.2 h1) h3]
  rw [e1, e2, a1, a2, a3] at hs
  linarith

/-- **The oriented angles** of a triangle add up to `π` modulo `2π`. -/
theorem coe_arg_add_arg_add_arg (h1 : z₁ ≠ 0) (h2 : z₂ ≠ 0) (h3 : z₃ ≠ 0) :
    (arg (-z₂ / z₁) : Real.Angle) + arg (-z₃ / z₂) + arg (-z₁ / z₃) = Real.pi := by
  have a : -z₂ / z₁ ≠ 0 := div_ne_zero (neg_ne_zero.2 h2) h1
  have b : -z₃ / z₂ ≠ 0 := div_ne_zero (neg_ne_zero.2 h3) h2
  have c : -z₁ / z₃ ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  rw [← arg_mul_coe_angle a b, ← arg_mul_coe_angle (mul_ne_zero a b) c,
    show -z₂ / z₁ * (-z₃ / z₂) * (-z₁ / z₃) = -1 by field_simp, arg_neg_one]

/-- The vertex of the triangle with the corners `0`, `1`, `w`, where `a = |w|` and `b = |1 - w|`,
in the upper half plane. -/
noncomputable def triangleVertex (a b : ℝ) : ℂ :=
  ((1 + a ^ 2 - b ^ 2) / 2 : ℝ) + √(a ^ 2 - ((1 + a ^ 2 - b ^ 2) / 2) ^ 2) * I

/-- **The lengths of the sides fix a triangle up to reflection**: if `x + y = z`, then `x/z` is the
vertex with `a = |x|/|z|` and `b = |y|/|z|`, or its complex conjugate. -/
theorem div_eq_triangleVertex_or_conj (h : x + y = z) (hz : z ≠ 0) :
    x / z = triangleVertex (‖x‖ / ‖z‖) (‖y‖ / ‖z‖) ∨
      x / z = conj (triangleVertex (‖x‖ / ‖z‖) (‖y‖ / ‖z‖)) := by
  set w := x / z with hw
  have hy : y / z = 1 - w := by
    rw [hw, ← h]
    rw [eq_sub_iff_add_eq, ← add_div, add_comm, div_self (h ▸ hz)]
  have ha : ‖x‖ / ‖z‖ = ‖w‖ := by rw [hw, norm_div]
  have hb : ‖y‖ / ‖z‖ = ‖1 - w‖ := by rw [← hy, norm_div]
  have hsq : ∀ u : ℂ, ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := fun u => by
    rw [Complex.sq_norm, normSq_apply]
    ring
  have hre : (1 + ‖w‖ ^ 2 - ‖1 - w‖ ^ 2) / 2 = w.re := by
    rw [hsq, hsq, sub_re, sub_im, one_re, one_im]
    ring
  have him : ‖w‖ ^ 2 - w.re ^ 2 = w.im ^ 2 := by
    rw [hsq]
    ring
  rw [ha, hb, triangleVertex, hre, him, Real.sqrt_sq_eq_abs]
  rcases abs_choice w.im with hc | hc
  · left
    rw [hc, re_add_im]
  · right
    rw [hc, map_add, map_mul, conj_ofReal, conj_ofReal, conj_I, ofReal_neg, neg_mul_neg,
      re_add_im]

end PhysicsMath.Mathematics
