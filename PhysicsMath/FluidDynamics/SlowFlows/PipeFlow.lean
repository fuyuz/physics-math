module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.FluidDynamics.Viscous.Examples.ShearFlow
public import PhysicsMath.Mathematics.DiscIntegrals

/-!
# The flow through a round tube (Hagen and Poiseuille)

A pressure gradient `-G` along the direction `x₁` drives the flow
`v₁ = (G/4μ) (R² - x₂² - x₃²)` through a tube of radius `R`. It solves the equations of Navier and
Stokes exactly, is at rest on the wall, and the volume per time through the cross section is
`πGR⁴/8μ`: it grows with the fourth power of the radius.

The flow between two plates is in `FluidDynamics/Viscous/Examples/ShearFlow.lean`.

## Physical assumptions
- The stress of a Newtonian fluid (`newtonianStress`), a constant density, no body force.
- The wall only enters through the condition that the fluid is at rest there; the formulas solve
  the equations in all of space.

## Main definitions
- `velocity`, `flux`

## Main results
- `solvesContinuity`, `solvesNavierStokes`
- `velocity_wall`: no slip
- `flux_eq`: the law of Hagen and Poiseuille

## Not covered
The entrance of the tube, turbulence, and the stability of the flow.

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §17
-/

@[expose] public section

open MeasureTheory Set Metric Real PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
  PhysicsMath.FluidDynamics.Viscous

namespace PhysicsMath.FluidDynamics.SlowFlows.PipeFlow

/-- The velocity `v₁ = (G/4μ) (R² - x₂² - x₃²)` of the flow through a round tube of radius `R`,
driven by the pressure gradient `-G`. -/
noncomputable def velocity (μ G R : ℝ) : VectorField :=
  fun x => ![G / (4 * μ) * (R ^ 2 - x 2 ^ 2 - x 3 ^ 2), 0, 0]

variable {μ G R : ℝ}

theorem contDiff_velocity (μ G R : ℝ) : ContDiff ℝ 2 (velocity μ G R) := by
  have h : ∀ κ : Fin 4, ContDiff ℝ 2 fun x : Event => x κ := contDiff_pi.1 contDiff_id
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact contDiff_const.mul ((contDiff_const.sub ((h 2).pow 2)).sub ((h 3).pow 2))
  · exact contDiff_const
  · exact contDiff_const

private theorem partialDeriv_velocity_zero (κ : Fin 4) :
    partialDeriv κ (fun y => velocity μ G R y 0)
      = fun x => G / (4 * μ) * (-(2 * x 2) * (Pi.single κ 1 : Event) 2
        - 2 * x 3 * (Pi.single κ 1 : Event) 3) := by
  funext x
  have h := (((hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 4) x).pow 2).const_sub (R ^ 2)).fun_sub
    ((hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) x).pow 2) |>.const_mul (G / (4 * μ))
  have e : (fun y => velocity μ G R y 0)
      = fun y : Event => G / (4 * μ) * (R ^ 2 - y 2 ^ 2 - y 3 ^ 2) := rfl
  rw [e, partialDeriv, h.fderiv]
  simp only [_root_.smul_apply, _root_.sub_apply, _root_.neg_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

private theorem partialDeriv_velocity_of_ne {i : Fin 3} (hi : i ≠ 0) (κ : Fin 4) :
    partialDeriv κ (fun y => velocity μ G R y i) = fun _ => 0 := by
  have e : (fun y => velocity μ G R y i) = fun _ => (0 : ℝ) := by
    funext y
    fin_cases i
    · exact absurd rfl hi
    · simp [velocity]
    · simp [velocity]
  funext x
  rw [e, partialDeriv_const]

theorem spatialDiv_velocity (x : Event) : spatialDiv (velocity μ G R) x = 0 := by
  have e : (0 : Fin 3).succ = 1 := rfl
  simp [spatialDiv, Fin.sum_univ_three, e, partialDeriv_velocity_zero,
    partialDeriv_velocity_of_ne]

/-- The flow through the tube conserves mass at a constant density. -/
theorem solvesContinuity (ρ₀ μ G R : ℝ) : SolvesContinuity (fun _ => ρ₀) (velocity μ G R) := by
  have hv := (contDiff_velocity μ G R).of_le one_le_two
  refine ⟨contDiff_const, hv, fun x => ?_⟩
  have hd : ∀ i, DifferentiableAt ℝ (fun y => velocity μ G R y i) x := fun i =>
    (contDiff_pi.1 hv i).differentiable one_ne_zero x
  have h := spatialDiv_velocity (μ := μ) (G := G) (R := R) x
  simp only [spatialDiv] at h
  simp only [partialDeriv_const, spatialDiv, zero_add, partialDeriv_const_mul ρ₀ (hd _),
    ← Finset.mul_sum, h, mul_zero]

private theorem laplacian_velocity (x : Event) :
    spatialLaplacian (fun y => velocity μ G R y 0) x = -(G / μ) := by
  have h : ∀ (k : Fin 4) (x : Event),
      partialDeriv k (fun y : Event => G / (4 * μ) * (-(2 * y 2) * (Pi.single k 1 : Event) 2
        - 2 * y 3 * (Pi.single k 1 : Event) 3)) x
      = G / (4 * μ) * (-2 * (Pi.single k 1 : Event) 2 ^ 2 - 2 * (Pi.single k 1 : Event) 3 ^ 2) := by
    intro k x
    have h2 := (((hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 4) x).const_mul 2).fun_neg).mul_const
      ((Pi.single k 1 : Event) 2)
    have h3 := ((hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) x).const_mul 2).mul_const
      ((Pi.single k 1 : Event) 3)
    rw [partialDeriv, ((h2.fun_sub h3).const_mul (G / (4 * μ))).fderiv]
    simp only [_root_.smul_apply, _root_.sub_apply, _root_.neg_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have e1 : (0 : Fin 3).succ = 1 := rfl
  have e2 : (1 : Fin 3).succ = 2 := rfl
  have e3 : (2 : Fin 3).succ = 3 := rfl
  simp only [spatialLaplacian, Fin.sum_univ_three, e1, e2, e3, partialDeriv_velocity_zero, h]
  simp
  ring

/-- **The flow of Hagen and Poiseuille** solves the Navier–Stokes equation with the pressure
`p₀ - G x₁`. -/
theorem solvesNavierStokes (hμ : μ ≠ 0) (lam ρ₀ p₀ G R : ℝ) :
    SolvesNavierStokes lam μ (fun _ => ρ₀) (velocity μ G R) (ShearFlow.pressure p₀ (-G)) 0 := by
  refine ⟨contDiff_velocity μ G R, ShearFlow.contDiff_pressure p₀ (-G), fun x i => ?_⟩
  have hp : ∀ j : Fin 3, partialDeriv j.succ (ShearFlow.pressure p₀ (-G)) x
      = -G * (Pi.single j.succ 1 : Event) 1 := by
    intro j
    have h := ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) x).const_mul (-G)).const_add p₀
    unfold partialDeriv ShearFlow.pressure
    rw [h.fderiv]
    simp
  have hdiv : spatialDiv (velocity μ G R) = fun _ => 0 := funext spatialDiv_velocity
  have h1 : (fun y => velocity μ G R y 1) = fun _ => 0 := rfl
  have h2 : (fun y => velocity μ G R y 2) = fun _ => 0 := rfl
  have v1 : velocity μ G R x 1 = 0 := rfl
  have v2 : velocity μ G R x 2 = 0 := rfl
  have l0 : spatialLaplacian (fun _ : Event => (0 : ℝ)) x = 0 := by
    have h : ∀ κ : Fin 4, partialDeriv κ (fun _ : Event => (0 : ℝ)) = fun _ => 0 := fun κ =>
      funext fun y => partialDeriv_const κ (0 : ℝ) y
    simp only [spatialLaplacian, h, partialDeriv_const, Finset.sum_const_zero]
  have e1 : (0 : Fin 3).succ = 1 := rfl
  have e2 : (1 : Fin 3).succ = 2 := rfl
  have e3 : (2 : Fin 3).succ = 3 := rfl
  rw [hp, hdiv, partialDeriv_const]
  fin_cases i
  · simp only [Fin.zero_eta, materialDeriv, Fin.sum_univ_three, e1, e2, e3,
      partialDeriv_velocity_zero, laplacian_velocity, v1, v2]
    simp
    field_simp
    ring
  · simp [materialDeriv, h1, l0, e2]
  · simp [materialDeriv, h2, l0, e3]

/-- **No slip**: the fluid is at rest on the wall of the tube. -/
theorem velocity_wall (μ G : ℝ) (x : Event) (hx : x 2 ^ 2 + x 3 ^ 2 = R ^ 2) :
    velocity μ G R x = 0 := by
  have h : R ^ 2 - x 2 ^ 2 - x 3 ^ 2 = 0 := by linear_combination -hx
  funext i
  fin_cases i <;> simp [velocity, h]

/-- The volume per time through the cross section `x₂² + x₃² < R²` at the time `t`; the point
`z` of the complex plane stands for `(x₂, x₃)`. -/
noncomputable def flux (μ G R t : ℝ) : ℝ :=
  ∫ z in ball (0 : ℂ) R, velocity μ G R (event t ![0, z.re, z.im]) 0

/-- **The law of Hagen and Poiseuille**: the flux through the tube is `πGR⁴/8μ`. -/
theorem flux_eq (hR : 0 ≤ R) (μ G t : ℝ) : flux μ G R t = π * G * R ^ 4 / (8 * μ) := by
  have e : ∀ z : ℂ, velocity μ G R (event t ![0, z.re, z.im]) 0
      = G / (4 * μ) * (R ^ 2 - ‖z‖ ^ 2) := by
    intro z
    have h2 : event t ![0, z.re, z.im] 2 = z.re := rfl
    have h3 : event t ![0, z.re, z.im] 3 = z.im := rfl
    simp only [velocity, Matrix.cons_val_zero, h2, h3, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hc : Continuous fun z : ℂ => G / (4 * μ) * (R ^ 2 - ‖z‖ ^ 2) := by fun_prop
  have hi : IntegrableOn (fun z : ℂ => G / (4 * μ) * (R ^ 2 - ‖z‖ ^ 2)) (ball 0 R) :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      ball_subset_closedBall
  simp only [flux, e]
  rw [integral_ball_eq_integral_circleMap hc.measurable hi]
  have inner : ∀ r ∈ Ioo (0 : ℝ) R,
      r * ∫ θ in -π..π, G / (4 * μ) * (R ^ 2 - ‖circleMap 0 r θ‖ ^ 2)
        = 2 * π * (G / (4 * μ)) * (R ^ 2 * r - r ^ 3) := by
    intro r _
    simp only [norm_circleMap_zero, sq_abs, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have poly : ∫ r in (0 : ℝ)..R, (R ^ 2 * r - r ^ 3) = R ^ 4 / 4 := by
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, _root_.integral_id,
      _root_.integral_pow]
    · push_cast
      ring
    · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
    · exact (continuous_id.pow 3).intervalIntegrable _ _
  rw [setIntegral_congr_fun measurableSet_Ioo inner, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR, poly]
  ring

end PhysicsMath.FluidDynamics.SlowFlows.PipeFlow
