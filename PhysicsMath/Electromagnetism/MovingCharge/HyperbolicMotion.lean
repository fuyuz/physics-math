module

public import PhysicsMath.Electromagnetism.MovingCharge.RetardedTime

/-!
# Paths that are slower than light only pointwise

For `|r'| < 1` at every time there is still at most one retarded time, but possibly none. The
charge with constant proper acceleration, `r(t) = (√(1 + t²), 0, 0)`, is always slower than light
and is never seen at events with `t + x₁ ≤ 0`. This is why `SlowerThanLight` asks for a margin.

## Physical assumptions
- None beyond the Maxwell theory. The path `r` describes the system.

## Main definitions
- `hyperbolicPath`: the charge with constant proper acceleration

## Main results
- `retardedTime_unique_of_radius_deriv_lt_one`: there is at most one retarded time
- `not_exists_retardedTime_hyperbolicPath`: there may be none

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §63
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Electrostatics

namespace PhysicsMath.Electromagnetism.MovingCharge

variable {r : ℝ → Space} {x : FourVector}

/-- For `|r'| < 1` alone there is still at most one retarded time. -/
theorem retardedTime_unique_of_radius_deriv_lt_one (hr : Differentiable ℝ r)
    (hv : ∀ t, radius (deriv r t) < 1) {a b : ℝ}
    (ha : x 0 - a = radius (spatial x - r a)) (hb : x 0 - b = radius (spatial x - r b)) :
    a = b := by
  have key : ∀ a b : ℝ, a < b → radius (r b - r a) < b - a := by
    intro a b hab
    set w := r b - r a with hw
    rcases eq_or_ne w 0 with h0 | h0
    · rw [h0, radius_zero]
      linarith
    set e := (radius w)⁻¹ • w with he
    have hew : e ⬝ᵥ w = radius w := by
      have := (radius_pos h0).ne'
      rw [he, smul_dotProduct, smul_eq_mul, ← radiusSq_eq_dotProduct, ← radius_sq]
      field_simp
    have he1 : radius e = 1 := by
      rw [he, radius_smul, abs_of_pos (inv_pos.2 (radius_pos h0)),
        inv_mul_cancel₀ (radius_pos h0).ne']
    have hd : ∀ t, HasDerivAt (fun t => e ⬝ᵥ r t - t) (e ⬝ᵥ deriv r t - 1) t := fun t => by
      have h1 := (hasDerivAt_const t e).dotProduct_fin (hr t).hasDerivAt
      rw [zero_dotProduct, zero_add] at h1
      exact h1.sub (hasDerivAt_id' t)
    have hanti : StrictAnti fun t => e ⬝ᵥ r t - t := by
      refine strictAnti_of_hasDerivAt_neg hd fun t => ?_
      have h1 := dotProduct_le_radius_mul e (deriv r t)
      rw [he1, one_mul] at h1
      linarith [hv t]
    have := hanti hab
    simp only at this
    rw [← hew, hw, dotProduct_sub]
    linarith
  have main : ∀ a b : ℝ, x 0 - a = radius (spatial x - r a) →
      x 0 - b = radius (spatial x - r b) → ¬a < b := by
    intro a b ha hb hab
    have h1 := key a b hab
    have h2 := radius_add_le (spatial x - r b) (r b - r a)
    rw [sub_add_sub_cancel] at h2
    linarith
  exact le_antisymm (not_lt.1 (main b a hb ha)) (not_lt.1 (main a b ha hb))

/-- The charge with constant proper acceleration, `r(t) = (√(1 + t²), 0, 0)`. -/
noncomputable def hyperbolicPath : ℝ → Space :=
  fun t => ![√(1 + t ^ 2), 0, 0]

theorem differentiable_hyperbolicPath : Differentiable ℝ hyperbolicPath := by
  refine differentiable_pi.2 fun i => ?_
  fin_cases i
  · simp only [hyperbolicPath, Fin.zero_eta, Matrix.cons_val_zero]
    exact Differentiable.sqrt (by fun_prop) fun t => by positivity
  · simp [hyperbolicPath]
  · simp [hyperbolicPath]

/-- It is slower than light at every time. -/
theorem radius_deriv_hyperbolicPath_lt_one (t : ℝ) : radius (deriv hyperbolicPath t) < 1 := by
  have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have h0 : HasDerivAt (fun t : ℝ => √(1 + t ^ 2)) (t / √(1 + t ^ 2)) t := by
    have h := ((hasDerivAt_pow 2 t).const_add 1).sqrt hpos.ne'
    refine h.congr_deriv ?_
    have := (Real.sqrt_pos.2 hpos).ne'
    push_cast
    field_simp
  have hd : HasDerivAt hyperbolicPath ![t / √(1 + t ^ 2), 0, 0] t := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact h0
    · exact hasDerivAt_const t (0 : ℝ)
    · exact hasDerivAt_const t (0 : ℝ)
  have hsq : radiusSq (deriv hyperbolicPath t) = t ^ 2 / (1 + t ^ 2) := by
    rw [hd.deriv, radiusSq, Fin.sum_univ_three]
    simp [div_pow, Real.sq_sqrt hpos.le]
  rw [radius, Real.sqrt_lt' one_pos, hsq, one_pow, div_lt_one hpos]
  linarith

/-- The charge with constant proper acceleration is never seen at events with `t + x₁ ≤ 0`. -/
theorem not_exists_retardedTime_hyperbolicPath (hx : x 0 + spatial x 0 ≤ 0) :
    ¬∃ s, x 0 - s = radius (spatial x - hyperbolicPath s) := by
  rintro ⟨s, hs⟩
  have h1 := (le_abs_self _).trans
    ((abs_sub_comm _ _).trans_le (abs_apply_le_radius (spatial x - hyperbolicPath s) 0))
  rw [← hs] at h1
  have h2 : hyperbolicPath s 0 = √(1 + s ^ 2) := by simp [hyperbolicPath]
  rw [h2] at h1
  have h3 : |s| < √(1 + s ^ 2) := by
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs]
    linarith
  have h4 := neg_abs_le s
  linarith

end PhysicsMath.Electromagnetism.MovingCharge
