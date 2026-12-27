module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import PhysicsMath.SpaceTime.Minkowski.Lorentz

/-!
# Boosts along the first axis

The hyperbolic rotations of the `(x⁰, x¹)` plane, parametrized by the rapidity `φ` or by the
dimensionless velocity `β = tanh φ`. Pure mathematics; nothing is assumed about nature.

## Conventions
`boost φ` gives the coordinates in a frame that moves with velocity `β = tanh φ` in the positive
direction of the first axis: `x'⁰ = cosh φ x⁰ - sinh φ x¹`, `x'¹ = cosh φ x¹ - sinh φ x⁰`.

## Main definitions
- `boost`: the boost with rapidity `φ`
- `lorentzFactor`: `γ = 1/√(1 - β²)`
- `boostVelocity`: the boost with velocity `β`, meaningful for `|β| < 1`

## Main results
- `boost_mul`: rapidities add
- `boostVelocity_apply`: `x'⁰ = γ(x⁰ - β x¹)`, `x'¹ = γ(x¹ - β x⁰)`
- `boostVelocity_mul`: the composition of two boosts along the same axis

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §4
-/

@[expose] public section

namespace PhysicsMath.SpaceTime.Minkowski

open Real

/-- The boost with rapidity `φ` along the first axis, as a linear map. -/
noncomputable def boostMap (φ : ℝ) : FourVector →ₗ[ℝ] FourVector where
  toFun x := ![cosh φ * x 0 - sinh φ * x 1, cosh φ * x 1 - sinh φ * x 0, x 2, x 3]
  map_add' x y := by
    funext μ
    fin_cases μ <;> simp <;> ring
  map_smul' r x := by
    funext μ
    fin_cases μ <;> simp <;> ring

/-- A boost preserves the Minkowski inner product. -/
theorem minkowski_boostMap (φ : ℝ) (u v : FourVector) :
    minkowski (boostMap φ u) (boostMap φ v) = minkowski u v := by
  simp only [boostMap, LinearMap.coe_mk, AddHom.coe_mk, minkowski_apply, Matrix.cons_val]
  linear_combination (u 0 * v 0 - u 1 * v 1) * cosh_sq_sub_sinh_sq φ

/-- The boost with rapidity `φ` along the first axis, as a Lorentz transformation. -/
noncomputable def boost (φ : ℝ) : lorentzGroup :=
  lorentzGroup.ofLinearMap (boostMap φ) (minkowski_boostMap φ)

/-- The components of a boosted four-vector, in terms of the rapidity. -/
theorem boost_apply (φ : ℝ) (x : FourVector) :
    (boost φ).1 x
      = ![cosh φ * x 0 - sinh φ * x 1, cosh φ * x 1 - sinh φ * x 0, x 2, x 3] :=
  rfl

/-- The boost with zero rapidity is the identity. -/
@[simp]
theorem boost_zero : boost 0 = 1 := by
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  funext μ
  rw [boost_apply]
  fin_cases μ <;> simp

/-- Composing two boosts along the same axis adds their rapidities. -/
theorem boost_mul (φ ψ : ℝ) : boost φ * boost ψ = boost (φ + ψ) := by
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  change (boost φ).1 ((boost ψ).1 x) = (boost (φ + ψ)).1 x
  funext μ
  simp only [boost_apply, cosh_add, sinh_add]
  fin_cases μ <;> simp <;> ring

/-- The Lorentz factor `γ = 1/√(1 - β²)` for the velocity `β` in units of the speed of light. -/
noncomputable def lorentzFactor (β : ℝ) : ℝ := 1 / √(1 - β ^ 2)

/-- The Lorentz factor is positive for velocities below that of light. -/
theorem lorentzFactor_pos {β : ℝ} (hβ : |β| < 1) : 0 < lorentzFactor β :=
  one_div_pos.2 (sqrt_pos.2 (sub_pos.2 ((sq_lt_one_iff_abs_lt_one β).2 hβ)))

/-- The boost with velocity `β` (in units of the speed of light) along the first axis. It is
meaningful only for `|β| < 1`; the theorems about it assume this. -/
noncomputable def boostVelocity (β : ℝ) : lorentzGroup := boost (artanh β)

/-- **The Lorentz transformation**: `x'⁰ = γ(x⁰ - β x¹)`, `x'¹ = γ(x¹ - β x⁰)`, and the
transverse components are unchanged. -/
theorem boostVelocity_apply {β : ℝ} (hβ : |β| < 1) (x : FourVector) :
    (boostVelocity β).1 x = ![lorentzFactor β * (x 0 - β * x 1),
      lorentzFactor β * (x 1 - β * x 0), x 2, x 3] := by
  have h : β ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.1 hβ
  rw [boostVelocity, boost_apply, cosh_artanh h, sinh_artanh h, lorentzFactor]
  funext μ
  fin_cases μ <;> simp <;> ring

/-- The rapidity of the composed velocity is the sum of the rapidities. -/
theorem artanh_add_artanh {β₁ β₂ : ℝ} (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) :
    artanh β₁ + artanh β₂ = artanh ((β₁ + β₂) / (1 + β₁ * β₂)) := by
  have tanh_sum : tanh (artanh β₁ + artanh β₂) = (β₁ + β₂) / (1 + β₁ * β₂) := by
    have e₁ := tanh_artanh (abs_lt.1 h₁)
    have e₂ := tanh_artanh (abs_lt.1 h₂)
    rw [tanh_eq_sinh_div_cosh, div_eq_iff (cosh_pos _).ne'] at e₁ e₂
    have hden : 0 < 1 + β₁ * β₂ := by
      have h : |β₁ * β₂| < 1 := by
        rw [abs_mul]
        nlinarith [abs_nonneg β₁, abs_nonneg β₂]
      linarith [(abs_lt.1 h).1]
    rw [tanh_eq_sinh_div_cosh, div_eq_div_iff (cosh_pos _).ne' hden.ne', sinh_add, cosh_add,
      e₁, e₂]
    ring
  rw [← tanh_sum, artanh_tanh]

/-- The composition of two boosts along the same axis is the boost with the velocity
`(β₁ + β₂)/(1 + β₁β₂)`. -/
theorem boostVelocity_mul {β₁ β₂ : ℝ} (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) :
    boostVelocity β₁ * boostVelocity β₂ = boostVelocity ((β₁ + β₂) / (1 + β₁ * β₂)) := by
  simp only [boostVelocity, boost_mul, artanh_add_artanh h₁ h₂]

end PhysicsMath.SpaceTime.Minkowski
