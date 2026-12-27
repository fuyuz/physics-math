module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.FluidDynamics.Ideal.Kelvin

/-!
# Example: rigid rotation

An ideal fluid of constant density that rotates like a rigid body with the angular velocity `ω`
about the `x₃` axis, without a body force. The pressure `ρ₀ ω² (x₁² + x₂²) / 2` supplies the
centripetal force. This shows that the postulate of an ideal fluid is consistent with a moving
fluid.

The flow is not irrotational (for `ω ≠ 0`), and `½ |v|² + p / ρ₀` is constant along the circular
streamlines but not in all of space: irrotationality cannot be dropped from
`SolvesEuler.bernoulli_eq_of_irrotational`.

## Physical assumptions
- `IsIdealStress` (`Postulates.lean`), with the equations of continuity and motion.

## Main results
- `solvesContinuity`, `solvesMomentum`: the flow solves the equations of an ideal fluid
- `not_bernoulli_eq`: Bernoulli's function differs between streamlines
- `isMaterialLoop`: a circle about the axis moves with the fluid

## Not covered
- A container, without which the pressure grows without bound.

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §10
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics

namespace PhysicsMath.FluidDynamics.Ideal.RigidRotation

variable (ρ₀ ω : ℝ)

/-- The velocity `ω e₃ × x`. -/
def velocity : VectorField := fun x => ![-(ω * x 2), ω * x 1, 0]

/-- The pressure `ρ₀ ω² (x₁² + x₂²) / 2`. -/
noncomputable def pressure : ScalarField := fun x => ρ₀ * ω ^ 2 * (x 1 ^ 2 + x 2 ^ 2) / 2

/-- The stress of the ideal fluid with this pressure. -/
noncomputable def stress : TensorField := fun x =>
  -(pressure ρ₀ ω x) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

theorem isIdealStress : IsIdealStress (pressure ρ₀ ω) (stress ρ₀ ω) := fun _ => rfl

theorem contDiff_velocity : ContDiff ℝ 1 (velocity ω) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact (contDiff_const.mul (contDiff_pi.1 contDiff_id (2 : Fin 4))).neg
  · exact contDiff_const.mul (contDiff_pi.1 contDiff_id (1 : Fin 4))
  · exact contDiff_const

theorem contDiff_pressure : ContDiff ℝ 1 (pressure ρ₀ ω) :=
  (contDiff_const.mul (((contDiff_pi.1 contDiff_id (1 : Fin 4)).pow 2).add
    ((contDiff_pi.1 contDiff_id (2 : Fin 4)).pow 2))).div_const _

theorem partialDeriv_velocity (κ : Fin 4) (x : Event) :
    (fun i => partialDeriv κ (fun y => velocity ω y i) x)
      = ![-(ω * (Pi.single κ 1 : Event) 2), ω * (Pi.single κ 1 : Event) 1, 0] := by
  funext i
  fin_cases i
  · have h := ((hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 4) x).const_mul ω).fun_neg
    simp [velocity, partialDeriv, h.fderiv]
  · have h := (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) x).const_mul ω
    simp [velocity, partialDeriv, h.fderiv]
  · simp [velocity]

theorem partialDeriv_pressure (κ : Fin 4) (x : Event) :
    partialDeriv κ (pressure ρ₀ ω) x
      = ρ₀ * ω ^ 2 * (x 1 * (Pi.single κ 1 : Event) 1 + x 2 * (Pi.single κ 1 : Event) 2) := by
  have h := (((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) x).pow 2).add
    ((hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 4) x).pow 2)).const_mul (ρ₀ * ω ^ 2 / 2)
  have hp : pressure ρ₀ ω
      = fun y : Event => ρ₀ * ω ^ 2 / 2 * (y 1 ^ 2 + y 2 ^ 2) := by
    funext y
    simp only [pressure]
    ring
  rw [hp]
  unfold partialDeriv
  erw [h.fderiv]
  simp
  ring

theorem solvesContinuity : SolvesContinuity (fun _ => ρ₀) (velocity ω) := by
  refine ⟨contDiff_const, contDiff_velocity ω, fun x => ?_⟩
  have hd : ∀ i, DifferentiableAt ℝ (fun y => velocity ω y i) x := fun i =>
    (contDiff_pi.1 (contDiff_velocity ω) i).differentiable one_ne_zero x
  have h := fun i : Fin 3 => congrFun (partialDeriv_velocity ω i.succ x) i
  simp only [partialDeriv_const, divergence, zero_add, partialDeriv_const_mul ρ₀ (hd _), h]
  simp [Fin.sum_univ_three]

/-- The rigid rotation solves Euler's equation. -/
theorem solvesEuler :
    SolvesEuler (fun _ => ρ₀) (velocity ω) (pressure ρ₀ ω) (potentialForce 0) := by
  refine ⟨contDiff_velocity ω, contDiff_pressure ρ₀ ω, fun x i => ?_⟩
  have h := fun κ => congrFun (partialDeriv_velocity ω κ x) i
  have h0 : partialDeriv i.succ (0 : ScalarField) x = 0 := partialDeriv_const _ _ _
  simp only [materialDeriv, h, partialDeriv_pressure, potentialForce, h0]
  fin_cases i <;> simp [Fin.sum_univ_three, velocity] <;> ring

/-- The rigid rotation solves the equation of motion of an ideal fluid. -/
theorem solvesMomentum :
    SolvesMomentum (fun _ => ρ₀) (velocity ω) (stress ρ₀ ω) (potentialForce 0) :=
  (isIdealStress ρ₀ ω).solvesMomentum_iff.2 (solvesEuler ρ₀ ω)

/-- Bernoulli's function of this steady flow is not the same everywhere. -/
theorem not_bernoulli_eq (hρ : ρ₀ ≠ 0) (hω : ω ≠ 0) :
    bernoulli (velocity ω) (fun y => pressure ρ₀ ω y / ρ₀) 0 (event 0 ![1, 0, 0])
      ≠ bernoulli (velocity ω) (fun y => pressure ρ₀ ω y / ρ₀) 0 (event 0 0) := by
  have h1 : event 0 ![1, 0, 0] 1 = 1 := rfl
  have h2 : event 0 ![1, 0, 0] 2 = 0 := rfl
  have h3 : event 0 0 1 = 0 := rfl
  have h4 : event 0 0 2 = 0 := rfl
  have h5 : bernoulli (velocity ω) (fun y => pressure ρ₀ ω y / ρ₀) 0 (event 0 ![1, 0, 0])
      = ω ^ 2 := by
    simp [bernoulli, velocity, pressure, Fin.sum_univ_three, h1, h2]
    field_simp
    ring
  have h6 : bernoulli (velocity ω) (fun y => pressure ρ₀ ω y / ρ₀) 0 (event 0 0) = 0 := by
    simp [bernoulli, velocity, pressure, Fin.sum_univ_three, h3, h4]
  rw [h5, h6]
  exact pow_ne_zero 2 hω

/-- The circle of radius `r` about the axis, at the height `z`, moving with the angular velocity
`ω`. -/
noncomputable def circle (r z t s : ℝ) : Fin 3 → ℝ :=
  ![r * Real.cos (s + ω * t), r * Real.sin (s + ω * t), z]

/-- A circle about the axis moves with the fluid: Kelvin's theorem applies to some curves. -/
theorem isMaterialLoop (r z : ℝ) :
    IsMaterialLoop (velocity ω) (circle ω r z) (2 * Real.pi) := by
  have ha : ContDiff ℝ 2 fun q : ℝ × ℝ => q.2 + ω * q.1 :=
    contDiff_snd.add (contDiff_const.mul contDiff_fst)
  refine ⟨?_, fun t s => ?_, fun t s => ?_⟩
  · refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact contDiff_const.mul ha.cos
    · exact contDiff_const.mul ha.sin
    · exact contDiff_const
  · have h : s + 2 * Real.pi + ω * t = s + ω * t + 2 * Real.pi := by ring
    simp only [circle, h, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · have hl : HasDerivAt (fun τ => s + ω * τ) ω t := by
      simpa using ((hasDerivAt_id t).const_mul ω).const_add s
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · refine (hl.cos.const_mul r).congr_deriv ?_
      change _ = -(ω * (r * Real.sin (s + ω * t)))
      ring
    · refine (hl.sin.const_mul r).congr_deriv ?_
      change _ = ω * (r * Real.cos (s + ω * t))
      ring
    · exact hasDerivAt_const _ _

end PhysicsMath.FluidDynamics.Ideal.RigidRotation
