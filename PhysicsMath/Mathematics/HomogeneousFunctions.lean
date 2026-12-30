module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Generalized homogeneous functions of two variables

A function with `f(b^p x, b^q y) = b^d f(x, y)` for all `b > 0` is a power along each axis, and so
are its derivatives with respect to the second variable. Pure mathematics; no physical assumption
is used.

## Main definitions
- `IsHomogeneousOfDegree f p q d`

## Main results
- `apply_mul_zero`, `apply_zero_mul`: power laws along the axes
- `hasDerivWithinAt_snd`, `hasDerivWithinAt_snd_snd`: the first and second derivative in `y`
  along the `x` axis
- `hasDerivAt_snd_axis`: the derivative in `y` along the `y` axis
-/

@[expose] public section

open Real Set
open scoped Topology

namespace PhysicsMath.Mathematics

/-- `f (b^p x) (b^q y) = b^d f x y` for all `b > 0`. -/
def IsHomogeneousOfDegree (f : ℝ → ℝ → ℝ) (p q d : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ x y, f (b ^ p * x) (b ^ q * y) = b ^ d * f x y

namespace IsHomogeneousOfDegree

variable {f : ℝ → ℝ → ℝ} {p q d s t : ℝ}

/-- Scaling with the factor `t^(1/p)`, which multiplies the first variable by `t`. -/
theorem apply_mul (hf : IsHomogeneousOfDegree f p q d) (hp : p ≠ 0) (ht : 0 < t) (x y : ℝ) :
    f (t * x) y = t ^ (d / p) * f x (t ^ (-q / p) * y) := by
  have h := hf (t ^ p⁻¹) (rpow_pos_of_pos ht _) x (t ^ (-q / p) * y)
  have h1 : (t ^ p⁻¹) ^ p = t := by rw [← rpow_mul ht.le, inv_mul_cancel₀ hp, rpow_one]
  have h2 : (t ^ p⁻¹) ^ q * t ^ (-q / p) = 1 := by
    rw [← rpow_mul ht.le, ← rpow_add ht, inv_mul_eq_div, neg_div, add_neg_cancel, rpow_zero]
  have h3 : (t ^ p⁻¹) ^ d = t ^ (d / p) := by rw [← rpow_mul ht.le, inv_mul_eq_div]
  rwa [h1, ← mul_assoc, h2, one_mul, h3] at h

/-- Along the first axis `f` is a power. -/
theorem apply_mul_zero (hf : IsHomogeneousOfDegree f p q d) (hp : p ≠ 0) (ht : 0 < t) (s : ℝ) :
    f (t * s) 0 = t ^ (d / p) * f s 0 := by
  rw [hf.apply_mul hp ht, mul_zero]

/-- Along the second axis `f` is a power. -/
theorem apply_zero_mul (hf : IsHomogeneousOfDegree f p q d) (hq : q ≠ 0) (ht : 0 < t) (s : ℝ) :
    f 0 (t * s) = t ^ (d / q) * f 0 s :=
  apply_mul_zero (f := fun x y => f y x) (fun b hb x y => hf b hb y x) hq ht s

/-- The derivative in `y` at `y = y₀` along the first axis, on a set of `y` that is invariant under
positive scalings. -/
theorem hasDerivWithinAt_snd (hf : IsHomogeneousOfDegree f p q d) (hp : p ≠ 0) (ht : 0 < t)
    {U : Set ℝ} (hU : ∀ c : ℝ, 0 < c → MapsTo (c * ·) U U) {s m y₀ : ℝ}
    (h : HasDerivWithinAt (f s) m U (t ^ (-q / p) * y₀)) :
    HasDerivWithinAt (f (t * s)) (t ^ ((d - q) / p) * m) U y₀ := by
  have hc : 0 < t ^ (-q / p) := rpow_pos_of_pos ht _
  have h1 := (h.comp y₀ ((hasDerivAt_id y₀).const_mul (t ^ (-q / p))).hasDerivWithinAt
    (hU _ hc)).const_mul (t ^ (d / p))
  have e : f (t * s) = fun y => t ^ (d / p) * f s (t ^ (-q / p) * y) :=
    funext fun y => hf.apply_mul hp ht s y
  rw [e]
  refine h1.congr_deriv ?_
  rw [sub_div, sub_eq_add_neg, ← neg_div, rpow_add ht]
  ring

/-- The second derivative in `y` at `y = 0` along the first axis. -/
theorem hasDerivWithinAt_snd_snd (hf : IsHomogeneousOfDegree f p q d) (hp : p ≠ 0) (ht : 0 < t)
    {U : Set ℝ} (hU : ∀ c : ℝ, 0 < c → MapsTo (c * ·) U U) (h0 : (0 : ℝ) ∈ U)
    (hu : UniqueDiffOn ℝ U) {s χ : ℝ} {m mt : ℝ → ℝ}
    (hm : ∀ y ∈ U, HasDerivWithinAt (f s) (m y) U y)
    (hmt : ∀ y ∈ U, HasDerivWithinAt (f (t * s)) (mt y) U y)
    (hχ : HasDerivWithinAt m χ U 0) :
    HasDerivWithinAt mt (t ^ ((d - 2 * q) / p) * χ) U 0 := by
  have hc : 0 < t ^ (-q / p) := rpow_pos_of_pos ht _
  have e : EqOn mt (fun y => t ^ ((d - q) / p) * m (t ^ (-q / p) * y)) U := fun y hy =>
    (hu y hy).eq_deriv _ (hmt y hy) (hf.hasDerivWithinAt_snd hp ht hU (hm _ (hU _ hc hy)))
  have h1 := (HasDerivWithinAt.comp (0 : ℝ) (h₂ := m) (by simpa using hχ)
    ((hasDerivAt_id (0 : ℝ)).const_mul (t ^ (-q / p))).hasDerivWithinAt
    (hU _ hc)).const_mul (t ^ ((d - q) / p))
  refine (h1.congr_of_mem e h0).congr_deriv ?_
  have h2 : t ^ ((d - 2 * q) / p) = t ^ ((d - q) / p) * t ^ (-q / p) := by
    rw [← rpow_add ht]
    ring_nf
  rw [h2]
  ring

/-- The derivative in `y` along the second axis. -/
theorem hasDerivAt_snd_axis (hf : IsHomogeneousOfDegree f p q d) (hq : q ≠ 0) (ht : 0 < t)
    {s m : ℝ} (h : HasDerivAt (f 0) m s) :
    HasDerivAt (f 0) (t ^ (d / q - 1) * m) (t * s) := by
  have h1 : HasDerivAt (fun y => t ^ (d / q) * f 0 (t⁻¹ * y)) (t ^ (d / q) * (m * t⁻¹))
      (t * s) := by
    have h2 : HasDerivAt (f 0) m (t⁻¹ * (t * s)) := by rwa [inv_mul_cancel_left₀ ht.ne']
    exact (h2.comp (t * s) (((hasDerivAt_id (t * s)).const_mul t⁻¹).congr_deriv
      (mul_one _))).const_mul _
  have e : f 0 = fun y => t ^ (d / q) * f 0 (t⁻¹ * y) := funext fun y => by
    rw [← hf.apply_zero_mul hq ht, mul_inv_cancel_left₀ ht.ne']
  rw [← e] at h1
  refine h1.congr_deriv ?_
  rw [rpow_sub ht, rpow_one]
  ring

end IsHomogeneousOfDegree

end PhysicsMath.Mathematics
