module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.CondensedMatter.Micromagnetism.Basic

/-!
# Ferromagnetic resonance: the formula of Kittel

A uniformly magnetized ellipsoid with the demagnetizing factors `N_x, N_y, N_z` along its axes, in
a field `B e_z`, has the effective field `B e_z - M (N_x m_x, N_y m_y, N_z m_z)` (units with
`μ₀ = 1`). Without damping, small deviations from `m = e_z` oscillate with

  `ω² = γ² (B + (N_x - N_z) M) (B + (N_y - N_z) M)`,

if both factors in the parentheses are positive.

## Physical assumptions
The equation of Landau, Lifshitz and Gilbert (`Basic.lean`) and the demagnetizing field of a
uniformly magnetized ellipsoid are inputs that describe the model. The demagnetizing field is not
derived from Maxwell's equations here, and no relation between `N_x, N_y, N_z` is used.

Not covered: damping (the width of the line), non-uniform modes (see `SpinWaves.lean`) and the
driving field.

## Main definitions
- `ellipsoidField B M N m`, `kittelVelocity`

## Main results
- `hasDerivAt_ellipsoid_velocity`: the linearization of the equation of motion at `e_z`
- `kittel_second_deriv`: every solution of the linearized equation obeys `δ'' = -ω² δ`
- `kittel_precession`: there is such a precession

## References
- C. Kittel, *On the Theory of Ferromagnetic Resonance Absorption*, Phys. Rev. **73**, 155 (1948)
-/

@[expose] public section

open Real Matrix

namespace PhysicsMath.CondensedMatter.Micromagnetism

/-- The field `B e_z - M (N_x m_x, N_y m_y, N_z m_z)` in a uniformly magnetized ellipsoid. -/
def ellipsoidField (B M : ℝ) (N m : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-(M * N 0 * m 0), -(M * N 1 * m 1), B - M * N 2 * m 2]

/-- The right-hand side of the equation of motion linearized about `e_z`, with
`Ω_x = B + (N_x - N_z) M` and `Ω_y = B + (N_y - N_z) M`. -/
def kittelVelocity (γ Ωx Ωy : ℝ) (δ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-(γ * Ωy * δ 1), γ * Ωx * δ 0, 0]

/-- **The linearization**: along `e_z + ε δ` the undamped velocity `-γ m × B(m)` grows from zero
at the rate `kittelVelocity`, which does not depend on the component of `δ` along `e_z`. -/
theorem hasDerivAt_ellipsoid_velocity (γ B M : ℝ) (N δ : Fin 3 → ℝ) :
    HasDerivAt (fun ε : ℝ => -γ • ((![0, 0, 1] + ε • δ) ⨯₃
        ellipsoidField B M N (![0, 0, 1] + ε • δ)))
      (kittelVelocity γ (B + (N 0 - N 2) * M) (B + (N 1 - N 2) * M) δ) 0 := by
  have hf : (fun ε : ℝ => -γ • ((![0, 0, 1] + ε • δ) ⨯₃
        ellipsoidField B M N (![0, 0, 1] + ε • δ)))
      = fun ε => ε • kittelVelocity γ (B + (N 0 - N 2) * M) (B + (N 1 - N 2) * M) δ
        + ε ^ 2 • ![-γ * (M * (N 1 - N 2) * δ 1 * δ 2), γ * (M * (N 0 - N 2) * δ 0 * δ 2),
          -γ * (M * (N 0 - N 1) * δ 0 * δ 1)] := by
    funext ε i
    fin_cases i <;>
      simp only [ellipsoidField, kittelVelocity, cross_apply, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul, Fin.reduceFinMk, cons_val] <;>
      ring
  rw [hf]
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const
      (kittelVelocity γ (B + (N 0 - N 2) * M) (B + (N 1 - N 2) * M) δ)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).smul_const (![-γ * (M * (N 1 - N 2) * δ 1 * δ 2),
      γ * (M * (N 0 - N 2) * δ 0 * δ 2), -γ * (M * (N 0 - N 1) * δ 0 * δ 1)]))
  refine h.congr_deriv ?_
  simp

/-- **Kittel's frequency**: every solution of the linearized equation obeys `δ_x'' = -ω² δ_x` and
`δ_y'' = -ω² δ_y` with `ω² = γ² Ω_x Ω_y`; for `Ω_x Ω_y > 0` and `γ ≠ 0` this is a harmonic
oscillation. -/
theorem kittel_second_deriv {γ Ωx Ωy : ℝ} {δ : ℝ → Fin 3 → ℝ}
    (h : ∀ t, HasDerivAt δ (kittelVelocity γ Ωx Ωy (δ t)) t) (t : ℝ) :
    deriv (deriv fun t => δ t 0) t = -(γ ^ 2 * Ωx * Ωy) * δ t 0 ∧
      deriv (deriv fun t => δ t 1) t = -(γ ^ 2 * Ωx * Ωy) * δ t 1 := by
  have h0 : ∀ t, HasDerivAt (fun t => δ t 0) (-(γ * Ωy * δ t 1)) t := fun t =>
    hasDerivAt_pi.1 (h t) 0
  have h1 : ∀ t, HasDerivAt (fun t => δ t 1) (γ * Ωx * δ t 0) t := fun t =>
    hasDerivAt_pi.1 (h t) 1
  have d0 : (deriv fun t => δ t 0) = fun t => -(γ * Ωy * δ t 1) := funext fun t => (h0 t).deriv
  have d1 : (deriv fun t => δ t 1) = fun t => γ * Ωx * δ t 0 := funext fun t => (h1 t).deriv
  refine ⟨?_, ?_⟩
  · have h2 : HasDerivAt (fun t => -(γ * Ωy * δ t 1)) (-(γ * Ωy * (γ * Ωx * δ t 0))) t :=
      ((h1 t).const_mul (γ * Ωy)).neg
    rw [d0, h2.deriv]
    ring
  · rw [d1, ((h0 t).const_mul (γ * Ωx)).deriv]
    ring

/-- For `Ω_x, Ω_y > 0` the **precession** `(cos ωt, √(Ω_x/Ω_y) sin ωt, 0)` with
`ω = γ √(Ω_x Ω_y)` solves the linearized equation. -/
theorem kittel_precession {γ Ωx Ωy : ℝ} (hx : 0 < Ωx) (hy : 0 < Ωy) (t : ℝ) :
    let ω := γ * √(Ωx * Ωy)
    HasDerivAt (fun t => ![cos (ω * t), √(Ωx / Ωy) * sin (ω * t), 0])
      (kittelVelocity γ Ωx Ωy ![cos (ω * t), √(Ωx / Ωy) * sin (ω * t), 0]) t := by
  intro ω
  have h1 : √(Ωx * Ωy) * √(Ωx / Ωy) = Ωx := by
    rw [← sqrt_mul (by positivity), show Ωx * Ωy * (Ωx / Ωy) = Ωx ^ 2 by field_simp,
      sqrt_sq hx.le]
  have h2 : Ωy * √(Ωx / Ωy) = √(Ωx * Ωy) := by
    conv_lhs => lhs; rw [← sqrt_sq hy.le]
    rw [← sqrt_mul (by positivity)]
    congr 1
    field_simp
  have hω : HasDerivAt (fun t => ω * t) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i <;> simp only [kittelVelocity, Fin.reduceFinMk, cons_val]
  · refine hω.cos.congr_deriv ?_
    simp only [ω]
    linear_combination (γ * sin (γ * √(Ωx * Ωy) * t)) * h2
  · refine (hω.sin.const_mul _).congr_deriv ?_
    simp only [ω]
    linear_combination (γ * cos (γ * √(Ωx * Ωy) * t)) * h1
  · exact hasDerivAt_const t 0

end PhysicsMath.CondensedMatter.Micromagnetism
