module

public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.FluidDynamics.ShearFlows.Couette

/-!
# Example: a shear wave that dies out between two plates

`v = (U x₃/h + e^{−νπ²t/h²} sin(πx₃/h)) e₁` at constant pressure solves the equations of the flow
between a plate at rest and a plate that moves with the speed `U`, for all times. So the structures
`IsLayerFlow` and `IsCouetteFlow` are satisfiable by flows that are not steady.

## Physical assumptions
Those of `IsCouetteFlow`.

## Main results
- `isLayerFlow_shearWave`, `isCouetteFlow_shearWave`
-/

@[expose] public section

open MeasureTheory Set Real PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
  PhysicsMath.FluidDynamics.Viscous PhysicsMath.FluidDynamics.Layers

namespace PhysicsMath.FluidDynamics.ShearFlows

/-- The velocity `(U x₃/h + e^{−kt} sin(πx₃/h)) e₁`. -/
noncomputable def shearWave (U h k : ℝ) : VectorField := fun x =>
  ![U / h * x 3 + exp (-k * x 0) * sin (π / h * x 3), 0, 0]

private theorem contDiff_shearWave (U h k : ℝ) : ContDiff ℝ 2 (shearWave U h k) := by
  have h0 : ContDiff ℝ 2 fun x : Event => x 0 := contDiff_pi.1 contDiff_id (0 : Fin 4)
  have h3 : ContDiff ℝ 2 fun x : Event => x 3 := contDiff_pi.1 contDiff_id (3 : Fin 4)
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact (contDiff_const.mul h3).add
      ((contDiff_const.mul h0).exp.mul (contDiff_const.mul h3).sin)
  · exact contDiff_const
  · exact contDiff_const

private theorem partialDeriv_shearWave (U h k : ℝ) (κ : Fin 4) (x : Event) :
    partialDeriv κ (fun y => shearWave U h k y 0) x
      = (U / h + exp (-k * x 0) * cos (π / h * x 3) * (π / h)) * (Pi.single κ 1 : Event) 3
        + -k * exp (-k * x 0) * sin (π / h * x 3) * (Pi.single κ 1 : Event) 0 := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) x
  have h3 := hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) x
  have hf := (h3.const_mul (U / h)).add
    ((h0.const_mul (-k)).exp.mul ((h3.const_mul (π / h)).sin))
  unfold partialDeriv
  change fderiv ℝ ((fun y : Event => U / h * y 3)
    + (fun y : Event => exp (-k * y 0)) * fun y : Event => sin (π / h * y 3)) x _ = _
  rw [hf.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

private theorem laplacian_shearWave (U h k : ℝ) (x : Event) :
    spatialLaplacian (fun y => shearWave U h k y 0) x
      = -(π / h) ^ 2 * (exp (-k * x 0) * sin (π / h * x 3)) := by
  have e0 : (0 : Fin 3).succ = 1 := rfl
  have e1 : (1 : Fin 3).succ = 2 := rfl
  have e2 : (2 : Fin 3).succ = 3 := rfl
  have zero : ∀ κ : Fin 4, κ ≠ 3 → κ ≠ 0 →
      partialDeriv κ (fun y => shearWave U h k y 0) = fun _ => 0 := by
    intro κ h3 h0
    funext y
    rw [partialDeriv_shearWave, Pi.single_eq_of_ne h3.symm, Pi.single_eq_of_ne h0.symm,
      mul_zero, mul_zero, add_zero]
  have d3 : partialDeriv 3 (fun y => shearWave U h k y 0)
      = fun y => U / h + exp (-k * y 0) * cos (π / h * y 3) * (π / h) := by
    funext y
    rw [partialDeriv_shearWave, Pi.single_eq_same, Pi.single_eq_of_ne (by decide), mul_one,
      mul_zero, add_zero]
  have d33 : partialDeriv 3 (fun y : Event =>
        U / h + exp (-k * y 0) * cos (π / h * y 3) * (π / h)) x
      = -(π / h) ^ 2 * (exp (-k * x 0) * sin (π / h * x 3)) := by
    have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) x
    have h3 := hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) x
    have hf := (((h0.const_mul (-k)).exp.mul ((h3.const_mul (π / h)).cos)).mul_const
      (π / h)).const_add (U / h)
    unfold partialDeriv
    change fderiv ℝ (fun y : Event => U / h
      + ((fun y : Event => exp (-k * y 0)) * fun y : Event => cos (π / h * y 3)) y * (π / h))
      x _ = _
    rw [hf.fderiv]
    have s0 : (Pi.single 3 1 : Event) 0 = 0 := Pi.single_eq_of_ne (by decide) _
    have s3 : (Pi.single 3 1 : Event) 3 = 1 := Pi.single_eq_same _ _
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      s0, s3]
    ring
  rw [spatialLaplacian, Fin.sum_univ_three, e0, e1, e2,
    zero 1 (by decide) (by decide), zero 2 (by decide) (by decide), d3,
    partialDeriv_const, partialDeriv_const, d33, zero_add, zero_add]

variable {lam mu ρ₀ h L₁ L₂ U : ℝ}

/-- The shear wave with `k = νπ²/h²` is a flow in the layer for all times, at constant
pressure and without a body force. -/
theorem isLayerFlow_shearWave (hρ : 0 < ρ₀) (hmu : 0 < mu) (hh : 0 < h) (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) :
    IsLayerFlow lam mu ρ₀ h L₁ L₂ univ (shearWave U h (mu / ρ₀ * (π / h) ^ 2))
      (fun _ => 0) 0 := by
  set k := mu / ρ₀ * (π / h) ^ 2 with hk
  have hv := contDiff_shearWave U h k
  have e0 : (0 : Fin 3).succ = 1 := rfl
  have e1 : (1 : Fin 3).succ = 2 := rfl
  have e2 : (2 : Fin 3).succ = 3 := rfl
  have h1 : (fun y => shearWave U h k y 1) = fun _ => 0 := rfl
  have h2 : (fun y => shearWave U h k y 2) = fun _ => 0 := rfl
  have hdiv : spatialDiv (shearWave U h k) = fun _ => 0 := by
    funext x
    rw [spatialDiv, Fin.sum_univ_three, e0, e1, e2, h1, h2, partialDeriv_shearWave,
      partialDeriv_const, partialDeriv_const, Pi.single_eq_of_ne (by decide),
      Pi.single_eq_of_ne (by decide), mul_zero, mul_zero, add_zero, add_zero, add_zero]
  have periodic : IsCellPeriodic L₁ L₂ (shearWave U h k) := fun x => by
    simp [shearWave]
  refine ⟨hρ, hmu, hh, hL₁, hL₂, hv, contDiff_const, periodic, fun _ => ⟨rfl, rfl⟩,
    fun x _ _ i => ?_, fun x _ _ => congrFun hdiv x⟩
  rw [tensorDivergence_newtonianStress hv contDiff_const, hdiv]
  simp only [partialDeriv_const, Pi.zero_apply, neg_zero, zero_add, mul_zero, add_zero]
  have z : ∀ κ : Fin 4, partialDeriv κ (fun _ : Event => (0 : ℝ)) = fun _ => 0 := fun κ =>
    funext fun y => partialDeriv_const κ (0 : ℝ) y
  fin_cases i
  · have v1 : shearWave U h k x 1 = 0 := rfl
    have v2 : shearWave U h k x 2 = 0 := rfl
    simp only [Fin.zero_eta, materialDeriv, Fin.sum_univ_three, e0, e1, e2,
      partialDeriv_shearWave, laplacian_shearWave, v1, v2]
    have s10 : (Pi.single 1 1 : Event) 0 = 0 := Pi.single_eq_of_ne (by decide) _
    have s13 : (Pi.single 1 1 : Event) 3 = 0 := Pi.single_eq_of_ne (by decide) _
    have s00 : (Pi.single 0 1 : Event) 0 = 1 := Pi.single_eq_same _ _
    have s03 : (Pi.single 0 1 : Event) 3 = 0 := Pi.single_eq_of_ne (by decide) _
    rw [s10, s13, s00, s03, hk]
    field_simp
    ring
  · simp [materialDeriv, h1, z, spatialLaplacian]
  · simp [materialDeriv, h2, z, spatialLaplacian]

/-- The shear wave is a flow between a plate at rest and a plate that moves with the speed `U`. -/
theorem isCouetteFlow_shearWave (hρ : 0 < ρ₀) (hmu : 0 < mu) (hh : 0 < h) (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) (hU : 0 < U) :
    IsCouetteFlow lam mu ρ₀ h L₁ L₂ U univ (shearWave U h (mu / ρ₀ * (π / h) ^ 2))
      (fun _ => 0) := by
  refine ⟨isLayerFlow_shearWave hρ hmu hh hL₁ hL₂, hU, fun x _ hx => ?_, fun x _ hx => ?_⟩
  · funext i
    fin_cases i <;> simp [shearWave, hx]
  · funext i
    have e : π / h * h = π := div_mul_cancel₀ _ hh.ne'
    have e' : U / h * h = U := div_mul_cancel₀ _ hh.ne'
    fin_cases i <;> simp [shearWave, hx, e, e']

end PhysicsMath.FluidDynamics.ShearFlows
