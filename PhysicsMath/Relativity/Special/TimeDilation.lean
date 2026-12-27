module

public import PhysicsMath.Relativity.Special.Boost

/-!
# Time dilation

## Main results
- `time_dilation`: `Δt = γ Δt'` for a clock at rest in the moving frame

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §3
-/

@[expose] public section

namespace PhysicsMath.Relativity.Special

open PhysicsMath.SpaceTime.Minkowski

/-- **Time dilation**. `x` and `y` are two readings of a clock at rest in the frame `S'` moving with
velocity `v`, so they happen at the same place `x'` there. The time between them in `S` is longer
than the time shown by the clock by the factor `γ`: `c Δt = γ c Δt'`. A moving clock runs slow. -/
theorem time_dilation {c v : ℝ} (hc : 0 < c) (hv : |v| < c) {x y : FourVector}
    (same_place : boostFrame c v x 1 = boostFrame c v y 1) :
    y 0 - x 0 = lorentzFactor (v / c) * (boostFrame c v y 0 - boostFrame c v x 0) := by
  have hβ := abs_div_lt_one hc hv
  have hpos : 0 < 1 - (v / c) ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 hβ)
  have hγ : lorentzFactor (v / c) ^ 2 * (1 - (v / c) ^ 2) = 1 := by
    rw [lorentzFactor, div_pow, Real.sq_sqrt hpos.le, one_pow, one_div_mul_cancel hpos.ne']
  simp only [boostFrame_apply hc hv, Matrix.cons_val] at same_place ⊢
  have hplace : x 1 - v / c * x 0 = y 1 - v / c * y 0 :=
    mul_left_cancel₀ (lorentzFactor_pos hβ).ne' same_place
  have h1 : y 1 = x 1 + v / c * (y 0 - x 0) := by linear_combination -hplace
  rw [h1]
  linear_combination -(y 0 - x 0) * hγ

end PhysicsMath.Relativity.Special
