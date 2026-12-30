module

public import PhysicsMath.ClassicalFieldTheory.Solitons.SineGordonSolutions
public import PhysicsMath.Mathematics.Tanhc

/-!
# The collision of two sine-Gordon kinks

Followed along the line `x = ut + y` the two-kink solution becomes a single kink both for
`t → -∞` and for `t → +∞`. Before the collision it is the kink centred at `y = -δ`, after it the
one centred at `y = δ`, with `δ = log(1/u)/γ`: the kink keeps its shape and speed and is moved
forward by `(2/γ) log(1/u)`.

## Physical assumptions
The sine-Gordon equation is an input that describes the system.

## Main results
- `tendsto_twoKinks_atTop`, `tendsto_twoKinks_atBot`

## References
- J. K. Perring, T. H. R. Skyrme, *A model unified field equation*, Nucl. Phys. **31**, 550 (1962)
-/

@[expose] public section

open Real Filter PhysicsMath.Mathematics PhysicsMath.Elasticity.Dislocations
open scoped Topology

namespace PhysicsMath.ClassicalFieldTheory.Solitons

variable {u : ℝ}

/-- `sinh (a + b) / cosh a → ±e^{±b}` as `tanh a → ±1`. -/
private theorem tendsto_sinh_add_div_cosh {l : Filter ℝ} {c b : ℝ} {a : ℝ → ℝ}
    (h : Tendsto (fun t => tanh (a t)) l (𝓝 c)) :
    Tendsto (fun t => sinh (a t + b) / cosh (a t)) l (𝓝 (c * cosh b + sinh b)) := by
  refine ((h.mul_const (cosh b)).add_const (sinh b)).congr fun t => ?_
  have := (cosh_pos (a t)).ne'
  rw [sinh_add, tanh_eq_sinh_div_cosh]
  field_simp

private theorem twoKinks_along_eq (u y t : ℝ) :
    sineGordonTwoKinks u t (u * t + y)
      = 4 * arctan (u * (sinh ((√(1 - u ^ 2))⁻¹ * u * t + (√(1 - u ^ 2))⁻¹ * y)
          / cosh ((√(1 - u ^ 2))⁻¹ * u * t))) := by
  rw [sineGordonTwoKinks, mul_add, ← mul_assoc, mul_div_assoc]

/-- **After the collision** the kink that moves to the right is centred at `y = δ`,
`δ = log(1/u)/γ`. -/
theorem tendsto_twoKinks_atTop (hu0 : 0 < u) (hu1 : u < 1) (y : ℝ) :
    Tendsto (fun t => sineGordonTwoKinks u t (u * t + y)) atTop
      (𝓝 (kinkProfile ((√(1 - u ^ 2))⁻¹ * (y - log u⁻¹ / (√(1 - u ^ 2))⁻¹)))) := by
  have hu : u ^ 2 < 1 := by nlinarith
  simp only [twoKinks_along_eq]
  set γ := (√(1 - u ^ 2))⁻¹ with hγ
  have hγ0 : 0 < γ := lorentzFactor_pos hu
  have h := tendsto_sinh_add_div_cosh (b := γ * y)
    (tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop (mul_pos hγ0 hu0)))
  have h' := ((continuous_arctan.tendsto _).comp (h.const_mul u)).const_mul 4
  have hval : u * (1 * cosh (γ * y) + sinh (γ * y))
      = exp (γ * (y - log u⁻¹ / γ)) := by
    rw [one_mul, cosh_add_sinh, mul_sub, mul_div_cancel₀ _ hγ0.ne', log_inv, sub_neg_eq_add,
      exp_add, exp_log hu0, mul_comm]
  rw [hval] at h'
  exact h'

/-- **Before the collision** the same kink is centred at `y = -δ`, and the field is lower by the
`2π` of the other kink. -/
theorem tendsto_twoKinks_atBot (hu0 : 0 < u) (hu1 : u < 1) (y : ℝ) :
    Tendsto (fun t => sineGordonTwoKinks u t (u * t + y)) atBot
      (𝓝 (kinkProfile ((√(1 - u ^ 2))⁻¹ * (y + log u⁻¹ / (√(1 - u ^ 2))⁻¹)) - 2 * π)) := by
  have hu : u ^ 2 < 1 := by nlinarith
  simp only [twoKinks_along_eq]
  set γ := (√(1 - u ^ 2))⁻¹ with hγ
  have hγ0 : 0 < γ := lorentzFactor_pos hu
  have h := tendsto_sinh_add_div_cosh (b := γ * y)
    (tendsto_tanh_atBot.comp (tendsto_id.const_mul_atBot (mul_pos hγ0 hu0)))
  have h' := ((continuous_arctan.tendsto _).comp (h.const_mul u)).const_mul 4
  have hval : u * (-1 * cosh (γ * y) + sinh (γ * y))
      = -(exp (γ * (y + log u⁻¹ / γ)))⁻¹ := by
    rw [mul_add γ, mul_div_cancel₀ _ hγ0.ne', exp_add, exp_log (inv_pos.2 hu0),
      neg_one_mul, neg_add_eq_sub, sinh_sub_cosh, exp_neg, mul_inv, inv_inv]
    ring
  have hlim : 4 * arctan (u * (-1 * cosh (γ * y) + sinh (γ * y)))
      = kinkProfile (γ * (y + log u⁻¹ / γ)) - 2 * π := by
    rw [hval, arctan_neg, arctan_inv_of_pos (exp_pos _), kinkProfile]
    ring
  rw [hlim] at h'
  exact h'

end PhysicsMath.ClassicalFieldTheory.Solitons
