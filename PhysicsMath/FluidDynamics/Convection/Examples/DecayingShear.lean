module

public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.FluidDynamics.Convection.Boussinesq
public import PhysicsMath.FluidDynamics.Layers.Flow

/-!
# Example: decaying horizontal shear in a heated layer

`u = e^{−π²Pr t} sin(πx₃) e₁` between rigid walls and `u = e^{−π²Pr t} cos(πx₃) e₁` between free
walls, with `θ = 0` and constant pressure, solve the equations of Boussinesq for every Rayleigh
number and all times. So the structure `IsBoussinesqFlow` is satisfiable by flows that move and are
not steady.

## Physical assumptions
Those of `IsBoussinesqFlow`.

## Main results
- `isBoussinesqFlow_rigidShear`, `isBoussinesqFlow_freeShear`
-/

@[expose] public section

open Set Real PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
  PhysicsMath.FluidDynamics.Layers

namespace PhysicsMath.FluidDynamics.Convection

/-- The velocity `e^{−π²Pr t} sin(πx₃ + a) e₁`. -/
noncomputable def layerShear (Pr a : ℝ) : VectorField := fun x =>
  ![exp (-(π ^ 2 * Pr) * x 0) * sin (π * x 3 + a), 0, 0]

private theorem contDiff_layerShear (Pr a : ℝ) : ContDiff ℝ 2 (layerShear Pr a) := by
  have h0 : ContDiff ℝ 2 fun x : Event => x 0 := contDiff_pi.1 contDiff_id (0 : Fin 4)
  have h3 : ContDiff ℝ 2 fun x : Event => x 3 := contDiff_pi.1 contDiff_id (3 : Fin 4)
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact (contDiff_const.mul h0).exp.mul ((contDiff_const.mul h3).add contDiff_const).sin
  · exact contDiff_const
  · exact contDiff_const

private theorem partialDeriv_layerShear (Pr a : ℝ) (κ : Fin 4) (x : Event) :
    partialDeriv κ (fun y => layerShear Pr a y 0) x
      = π * (exp (-(π ^ 2 * Pr) * x 0) * cos (π * x 3 + a)) * (Pi.single κ 1 : Event) 3
        + -(π ^ 2 * Pr) * (exp (-(π ^ 2 * Pr) * x 0) * sin (π * x 3 + a))
          * (Pi.single κ 1 : Event) 0 := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) x
  have h3 := hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) x
  have hf := (h0.const_mul (-(π ^ 2 * Pr))).exp.mul (((h3.const_mul π).add_const a).sin)
  unfold partialDeriv
  change fderiv ℝ ((fun y : Event => exp (-(π ^ 2 * Pr) * y 0))
    * fun y : Event => sin (π * y 3 + a)) x _ = _
  rw [hf.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

private theorem laplacian_layerShear (Pr a : ℝ) (x : Event) :
    spatialLaplacian (fun y => layerShear Pr a y 0) x
      = -π ^ 2 * (exp (-(π ^ 2 * Pr) * x 0) * sin (π * x 3 + a)) := by
  have e0 : (0 : Fin 3).succ = 1 := rfl
  have e1 : (1 : Fin 3).succ = 2 := rfl
  have e2 : (2 : Fin 3).succ = 3 := rfl
  have zero : ∀ κ : Fin 4, κ ≠ 3 → κ ≠ 0 →
      partialDeriv κ (fun y => layerShear Pr a y 0) = fun _ => 0 := by
    intro κ h3 h0
    funext y
    rw [partialDeriv_layerShear, Pi.single_eq_of_ne h3.symm, Pi.single_eq_of_ne h0.symm,
      mul_zero, mul_zero, add_zero]
  have d3 : partialDeriv 3 (fun y => layerShear Pr a y 0)
      = fun y => π * (exp (-(π ^ 2 * Pr) * y 0) * cos (π * y 3 + a)) := by
    funext y
    rw [partialDeriv_layerShear, Pi.single_eq_same, Pi.single_eq_of_ne (by decide), mul_one,
      mul_zero, add_zero]
  have d33 : partialDeriv 3 (fun y : Event =>
        π * (exp (-(π ^ 2 * Pr) * y 0) * cos (π * y 3 + a))) x
      = -π ^ 2 * (exp (-(π ^ 2 * Pr) * x 0) * sin (π * x 3 + a)) := by
    have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) x
    have h3 := hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) x
    have hf := ((h0.const_mul (-(π ^ 2 * Pr))).exp.mul
      (((h3.const_mul π).add_const a).cos)).const_mul π
    unfold partialDeriv
    change fderiv ℝ (fun y : Event => π
      * ((fun y : Event => exp (-(π ^ 2 * Pr) * y 0))
        * fun y : Event => cos (π * y 3 + a)) y) x _ = _
    rw [hf.fderiv]
    have s0 : (Pi.single 3 1 : Event) 0 = 0 := Pi.single_eq_of_ne (by decide) _
    have s3 : (Pi.single 3 1 : Event) 3 = 1 := Pi.single_eq_same _ _
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      s0, s3]
    ring
  rw [spatialLaplacian, Fin.sum_univ_three, e0, e1, e2,
    zero 1 (by decide) (by decide), zero 2 (by decide) (by decide), d3,
    partialDeriv_const, partialDeriv_const, d33, zero_add, zero_add]

/-- The shear is a solution if the walls do no work on it, `sin a cos a = 0`. -/
private theorem isBoussinesqFlow_layerShear {Pr Ra L₁ L₂ a : ℝ} (hPr : 0 < Pr) (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) (ha : sin a * cos a = 0) :
    IsBoussinesqFlow Pr Ra L₁ L₂ univ (layerShear Pr a) (fun _ => 0) (fun _ => 0) := by
  have hv := contDiff_layerShear Pr a
  have e0 : (0 : Fin 3).succ = 1 := rfl
  have e1 : (1 : Fin 3).succ = 2 := rfl
  have e2 : (2 : Fin 3).succ = 3 := rfl
  have h1 : (fun y => layerShear Pr a y 1) = fun _ => 0 := rfl
  have h2 : (fun y => layerShear Pr a y 2) = fun _ => 0 := rfl
  have z : ∀ κ : Fin 4, partialDeriv κ (fun _ : Event => (0 : ℝ)) = fun _ => 0 := fun κ =>
    funext fun y => partialDeriv_const κ (0 : ℝ) y
  have v1 : ∀ x, layerShear Pr a x 1 = 0 := fun _ => rfl
  have v2 : ∀ x, layerShear Pr a x 2 = 0 := fun _ => rfl
  have s10 : (Pi.single 1 1 : Event) 0 = 0 := Pi.single_eq_of_ne (by decide) _
  have s13 : (Pi.single 1 1 : Event) 3 = 0 := Pi.single_eq_of_ne (by decide) _
  refine
    { prandtl_pos := hPr
      period_one_pos := hL₁
      period_two_pos := hL₂
      contDiff_velocity := hv
      contDiff_temperature := contDiff_const
      contDiff_pressure := contDiff_const
      periodic_velocity := fun x => by simp [layerShear]
      periodic_temperature := fun _ => ⟨rfl, rfl⟩
      periodic_pressure := fun _ => ⟨rfl, rfl⟩
      momentum := fun x _ _ i => ?_
      heat := fun x _ _ => ?_
      incompressible := fun x _ _ => ?_
      walls := fun x _ hx => ?_ }
  · fin_cases i
    · have s00 : (Pi.single 0 1 : Event) 0 = 1 := Pi.single_eq_same _ _
      have s03 : (Pi.single 0 1 : Event) 3 = 0 := Pi.single_eq_of_ne (by decide) _
      simp only [Fin.zero_eta, materialDeriv, Fin.sum_univ_three, e0, e1, e2,
        partialDeriv_layerShear, laplacian_layerShear, v1, v2, z, Matrix.cons_val_zero,
        s10, s13, s00, s03]
      have := hPr.ne'
      field_simp
      ring
    · simp [materialDeriv, h1, z, spatialLaplacian]
    · simp [materialDeriv, h2, z, spatialLaplacian]
  · simp [materialDeriv, z, v2, spatialLaplacian]
  · rw [spatialDiv, Fin.sum_univ_three, e0, e1, e2, h1, h2, partialDeriv_layerShear,
      partialDeriv_const, partialDeriv_const, s13, s10, mul_zero, mul_zero, add_zero, add_zero,
      add_zero]
  · have s33 : (Pi.single 3 1 : Event) 3 = 1 := Pi.single_eq_same _ _
    have s30 : (Pi.single 3 1 : Event) 0 = 0 := Pi.single_eq_of_ne (by decide) _
    have wall : sin (π * x 3 + a) * cos (π * x 3 + a) = 0 := by
      rcases hx with hx | hx
      · rw [hx, mul_zero, zero_add, ha]
      · rw [hx, mul_one, add_comm, sin_add_pi, cos_add_pi, neg_mul_neg, ha]
    have v0 : layerShear Pr a x 0 = exp (-(π ^ 2 * Pr) * x 0) * sin (π * x 3 + a) := rfl
    refine ⟨v2 x, rfl, ?_⟩
    rw [h1, partialDeriv_const, v1, mul_zero, add_zero, partialDeriv_layerShear, s33, s30, v0]
    linear_combination (π * exp (-(π ^ 2 * Pr) * x 0) ^ 2) * wall

/-- A decaying shear between rigid walls solves the equations of Boussinesq for all times. -/
theorem isBoussinesqFlow_rigidShear {Pr Ra L₁ L₂ : ℝ} (hPr : 0 < Pr) (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) :
    IsBoussinesqFlow Pr Ra L₁ L₂ univ (layerShear Pr 0) (fun _ => 0) (fun _ => 0)
      ∧ NoSlip univ (layerShear Pr 0) 0 0 ∧ NoSlip univ (layerShear Pr 0) 1 0 := by
  refine ⟨isBoussinesqFlow_layerShear hPr hL₁ hL₂ (by rw [sin_zero, zero_mul]),
    fun x _ hx => ?_, fun x _ hx => ?_⟩ <;> funext i <;> fin_cases i <;> simp [layerShear, hx]

/-- A decaying shear between free walls solves the equations of Boussinesq for all times. -/
theorem isBoussinesqFlow_freeShear {Pr Ra L₁ L₂ : ℝ} (hPr : 0 < Pr) (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) :
    IsBoussinesqFlow Pr Ra L₁ L₂ univ (layerShear Pr (π / 2)) (fun _ => 0) (fun _ => 0)
      ∧ IsStressFree univ (layerShear Pr (π / 2)) 0
      ∧ IsStressFree univ (layerShear Pr (π / 2)) 1 := by
  have h1 : (fun y => layerShear Pr (π / 2) y 1) = fun _ => 0 := rfl
  have wall : ∀ x : Event, cos (π * x 3 + π / 2) = 0 →
      partialDeriv 3 (fun y => layerShear Pr (π / 2) y 0) x = 0
        ∧ partialDeriv 3 (fun y => layerShear Pr (π / 2) y 1) x = 0 := by
    intro x hx
    have s30 : (Pi.single 3 1 : Event) 0 = 0 := Pi.single_eq_of_ne (by decide) _
    refine ⟨?_, by rw [h1, partialDeriv_const]⟩
    rw [partialDeriv_layerShear, hx, s30]
    ring
  refine ⟨isBoussinesqFlow_layerShear hPr hL₁ hL₂ (by rw [cos_pi_div_two, mul_zero]),
    fun x _ hx => wall x ?_, fun x _ hx => wall x ?_⟩
  · rw [hx, mul_zero, zero_add, cos_pi_div_two]
  · rw [hx, mul_one, add_comm, cos_add_pi, cos_pi_div_two, neg_zero]

end PhysicsMath.FluidDynamics.Convection
