module

public import PhysicsMath.Mathematics.SecondOrderODE

/-!
# The equation `X'' = -k²X` on an interval

A `C²` function that solves the equation inside `[0, L]` is `X 0 cos kx + (X' 0/k) sin kx` there.
Pure analysis; no physical assumption is used.

## Main results
- `eqOn_cos_add_sin`
-/

@[expose] public section

open Real Set

namespace PhysicsMath.Mathematics

/-- The derivative of `a cos kx + b sin kx`. -/
theorem hasDerivAt_cos_add_sin (a b k x : ℝ) :
    HasDerivAt (fun x => a * cos (k * x) + b * sin (k * x))
      (-(a * k) * sin (k * x) + b * k * cos (k * x)) x := by
  have h := (hasDerivAt_id' x).const_mul k
  rw [mul_one] at h
  refine ((h.cos.const_mul a).add (h.sin.const_mul b)).congr_deriv ?_
  ring

/-- **The solutions of `X'' = -k²X` on `[0, L]`** and their derivatives. -/
theorem eqOn_cos_add_sin {X : ℝ → ℝ} {k L : ℝ} (hk : k ≠ 0) (hL : 0 < L) (hX : ContDiff ℝ 2 X)
    (h : ∀ x ∈ Ioo 0 L, deriv (deriv X) x = -k ^ 2 * X x) :
    EqOn X (fun x => X 0 * cos (k * x) + deriv X 0 / k * sin (k * x)) (Icc 0 L) ∧
      EqOn (deriv X) (fun x => -(X 0 * k) * sin (k * x) + deriv X 0 * cos (k * x)) (Icc 0 L) := by
  set g : ℝ → ℝ := fun x => X 0 * cos (k * x) + deriv X 0 / k * sin (k * x) with hg
  have hd : deriv g = fun x => -(X 0 * k) * sin (k * x) + deriv X 0 * cos (k * x) := by
    funext x
    rw [(hasDerivAt_cos_add_sin _ _ _ _).deriv, div_mul_cancel₀ _ hk]
  have hg2 : ContDiff ℝ 2 g := by
    rw [hg]
    fun_prop
  have hdd : ∀ x, deriv (deriv g) x = -k ^ 2 * g x := fun x => by
    have e : deriv g = fun x => deriv X 0 * cos (k * x) + -(X 0 * k) * sin (k * x) := by
      rw [hd]
      funext y
      ring
    rw [e, (hasDerivAt_cos_add_sin _ _ _ _).deriv]
    simp only [hg]
    field_simp
    ring
  have h0 : X 0 = g 0 := by simp [hg]
  have h1 : deriv X 0 = deriv g 0 := by simp [hd]
  have key := eqOn_of_deriv_deriv_eq_mul_left (m := -k ^ 2) hX hg2 hL h (fun x _ => hdd x) h0 h1
  rw [hd] at key
  exact key

end PhysicsMath.Mathematics
