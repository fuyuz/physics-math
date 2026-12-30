module

public import PhysicsMath.Mathematics.YukawaFourier

/-!
# The Ornstein–Zernike relation and the decay of correlations near a critical point

In a homogeneous fluid of density `ρ` with total correlation function `h`, the structure factor is
`S(k) = 1 + ρ ĥ(k)`. The direct correlation function `c` is defined by the Ornstein–Zernike
relation `h = c + ρ c * h`, in Fourier space `ĉ = ĥ/(1 + ρ ĥ)`; then `(1 - ρ ĉ) S = 1`. This is
exact, and it is only a definition of `c`.

Ornstein and Zernike's **approximation** is that `ĉ`, unlike `ĥ`, stays smooth at a critical point:
`1 - ρ ĉ(k) = A (k² + ξ⁻²)`. Then `S(k)` is the Fourier transform of `e^{-r/ξ}/(4π A r)`, and the
correlation length `ξ` diverges with the compressibility `S(0) = ξ²/A`.

## Physical assumptions
- The homogeneous fluid with a transform `ĥ(k)` of the total correlation function is an input;
  the thermodynamic limit of the correlation functions of the finite system is not taken.
- The quadratic form of `1 - ρ ĉ` is an approximation.

## Main results
- `ornstein_zernike`: `(1 - ρ ĉ) S = 1`
- `structureFactor_yukawa`: `S(k)` is the transform of the Yukawa function
- `structureFactor_zero`: `S(0) = ξ²/A`

## References
- J. K. Percus, G. J. Yevick, *Analysis of Classical Statistical Mechanics by Means of Collective
  Coordinates*, Phys. Rev. **110**, 1 (1958)
-/

@[expose] public section

open MeasureTheory Real Complex PhysicsMath.Mathematics

namespace PhysicsMath.StatisticalMechanics.Fluids

/-- The transform `ĉ = ĥ/(1 + ρ ĥ)` of the **direct correlation function**, in terms of the
density `ρ` and the transform `ĥ` of the total correlation function at one wave vector. -/
noncomputable def directCorrelationTransform (ρ h : ℝ) : ℝ := h / (1 + ρ * h)

/-- **The Ornstein–Zernike relation** `ĥ = ĉ + ρ ĉ ĥ`. -/
theorem ornstein_zernike_relation {ρ h : ℝ} (hS : 1 + ρ * h ≠ 0) :
    h = directCorrelationTransform ρ h + ρ * directCorrelationTransform ρ h * h := by
  unfold directCorrelationTransform
  have h1 : 1 + h * ρ ≠ 0 := by rwa [mul_comm]
  rw [mul_comm ρ h, mul_assoc, div_mul_eq_mul_div, mul_div_assoc', ← add_div, eq_div_iff h1]
  ring

/-- **The Ornstein–Zernike relation** for the structure factor `S = 1 + ρ ĥ`:
`(1 - ρ ĉ) S = 1`. -/
theorem ornstein_zernike {ρ h : ℝ} (hS : 1 + ρ * h ≠ 0) :
    (1 - ρ * directCorrelationTransform ρ h) * (1 + ρ * h) = 1 := by
  unfold directCorrelationTransform
  field_simp
  ring

variable {ρ A ξ : ℝ} {h : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- If `1 - ρ ĉ(k) = A (k² + ξ⁻²)`, then `S(k) = A⁻¹/(k² + ξ⁻²)`. -/
theorem structureFactor_of_quadratic {k : EuclideanSpace ℝ (Fin 3)} (hS : 1 + ρ * h k ≠ 0)
    (hc : 1 - ρ * directCorrelationTransform ρ (h k) = A * (‖k‖ ^ 2 + ξ⁻¹ ^ 2)) :
    1 + ρ * h k = A⁻¹ / (‖k‖ ^ 2 + ξ⁻¹ ^ 2) := by
  have h1 := ornstein_zernike hS
  rw [hc] at h1
  rw [div_eq_mul_inv, ← mul_inv]
  exact eq_inv_of_mul_eq_one_right h1

/-- **The Ornstein–Zernike form of the correlations**: if `1 - ρ ĉ(k) = A (k² + ξ⁻²)`, then the
structure factor is the Fourier transform of `e^{-r/ξ}/(4π A r)`. -/
theorem structureFactor_yukawa (hξ : 0 < ξ) {k : EuclideanSpace ℝ (Fin 3)}
    (hS : 1 + ρ * h k ≠ 0)
    (hc : 1 - ρ * directCorrelationTransform ρ (h k) = A * (‖k‖ ^ 2 + ξ⁻¹ ^ 2)) :
    ((1 + ρ * h k : ℝ) : ℂ)
      = ∫ x : EuclideanSpace ℝ (Fin 3), cexp (-(I * (inner ℝ k x : ℝ)))
          * (Real.exp (-(‖x‖ / ξ)) / (4 * π * A * ‖x‖) : ℝ) := by
  have he : ∀ x : EuclideanSpace ℝ (Fin 3),
      cexp (-(I * (inner ℝ k x : ℝ))) * (Real.exp (-(‖x‖ / ξ)) / (4 * π * A * ‖x‖) : ℝ)
        = ((4 * π * A)⁻¹ : ℝ) * (cexp (-(I * (inner ℝ k x : ℝ)))
          * (Real.exp (-(ξ⁻¹ * ‖x‖)) / ‖x‖ : ℝ)) := fun x => by
    have h1 : Real.exp (-(‖x‖ / ξ)) / (4 * π * A * ‖x‖)
        = (4 * π * A)⁻¹ * (Real.exp (-(ξ⁻¹ * ‖x‖)) / ‖x‖) := by
      rw [inv_mul_eq_div ξ, div_mul_eq_div_div_swap, div_eq_inv_mul _ (4 * π * A)]
    rw [h1]
    push_cast
    ring
  simp only [he]
  rw [integral_const_mul, integral_cexp_inner_mul_exp_neg_div_norm (inv_pos.2 hξ),
    ← Complex.ofReal_mul, structureFactor_of_quadratic hS hc]
  congr 1
  have := pi_ne_zero
  rw [mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  field_simp

/-- At vanishing wave vector `S(0) = ξ²/A`: the compressibility diverges with the correlation
length. -/
theorem structureFactor_zero (hS : 1 + ρ * h 0 ≠ 0)
    (hc : 1 - ρ * directCorrelationTransform ρ (h 0)
      = A * (‖(0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2 + ξ⁻¹ ^ 2)) :
    1 + ρ * h 0 = ξ ^ 2 / A := by
  rw [structureFactor_of_quadratic hS hc, norm_zero, zero_pow two_ne_zero, zero_add, inv_pow,
    div_inv_eq_mul, inv_mul_eq_div]

end PhysicsMath.StatisticalMechanics.Fluids
