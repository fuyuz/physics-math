module

public import PhysicsMath.FluidDynamics.Convection.Boussinesq
public import PhysicsMath.Mathematics.DiagonalScaling
public import PhysicsMath.Mathematics.ProductRule

/-!
# Where the Rayleigh and Prandtl numbers come from

A layer of thickness `h` between walls at the temperatures `T₀ + ΔT` (below) and `T₀` (above),
in the approximation of Boussinesq with gravity `g`, thermal expansion `α`, kinematic viscosity
`ν`, heat diffusivity `κ` and reference density `ρ₀`:
`∂ₜv + v·∇v = −∇P/ρ₀ + g α (T − T₀) e₃ + ν Δv`, `∂ₜT + v·∇T = κ ΔT`, `div v = 0`.

In units of `h`, `h²/κ` and `ΔT` every solution becomes a solution of `IsBoussinesqFlow` with
`Ra = g α ΔT h³/(ν κ)` and `Pr = ν/κ`. So everything proved for these equations holds for the
dimensional ones. `StatisticalMechanics/SelfOrganization/Patterns/Convection.lean` takes the
linearization of these equations in two dimensions as its input.

## Physical assumptions
The equations of Boussinesq above and the boundary conditions `v₃ = 0`, `v₁∂₃v₁ + v₂∂₃v₂ = 0`
(rigid or free walls), with the given temperatures.

## Main definitions
- `IsDimensionalBoussinesq`

## Main results
- `IsDimensionalBoussinesq.isBoussinesqFlow`
-/

@[expose] public section

open Set PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics

namespace PhysicsMath.FluidDynamics.Convection

/-- A flow of Boussinesq in physical units in the layer `0 ≤ x₃ ≤ h`, periodic in the horizontal
directions, at the times of the set `S`. `P` is the pressure without the hydrostatic pressure of
the reference density. -/
structure IsDimensionalBoussinesq (g α ν κ ρ₀ T₀ ΔT h L₁ L₂ : ℝ) (S : Set ℝ) (v : VectorField)
    (T P : ScalarField) : Prop where
  viscosity_pos : 0 < ν
  diffusivity_pos : 0 < κ
  density_pos : 0 < ρ₀
  height_pos : 0 < h
  temperature_difference_ne_zero : ΔT ≠ 0
  period_one_pos : 0 < L₁
  period_two_pos : 0 < L₂
  contDiff_velocity : ContDiff ℝ 2 v
  contDiff_temperature : ContDiff ℝ 2 T
  contDiff_pressure : ContDiff ℝ 1 P
  periodic_velocity : IsCellPeriodic L₁ L₂ v
  periodic_temperature : IsCellPeriodic L₁ L₂ T
  periodic_pressure : IsCellPeriodic L₁ L₂ P
  /-- The equation of motion with the buoyancy `g α (T − T₀)`. -/
  momentum : ∀ x : Event, x 0 ∈ S → x 3 ∈ Icc (0 : ℝ) h → ∀ i,
    materialDeriv v (fun y => v y i) x
      = -partialDeriv i.succ P x / ρ₀ + (![0, 0, g * α * (T x - T₀)] : Fin 3 → ℝ) i
        + ν * spatialLaplacian (fun y => v y i) x
  /-- Heat is transported and conducted. -/
  heat : ∀ x : Event, x 0 ∈ S → x 3 ∈ Icc (0 : ℝ) h →
    materialDeriv v T x = κ * spatialLaplacian T x
  /-- The fluid is incompressible. -/
  incompressible : ∀ x : Event, x 0 ∈ S → x 3 ∈ Icc (0 : ℝ) h → spatialDiv v x = 0
  /-- The lower wall is warmer by `ΔT`. -/
  lower_temperature : ∀ x : Event, x 0 ∈ S → x 3 = 0 → T x = T₀ + ΔT
  upper_temperature : ∀ x : Event, x 0 ∈ S → x 3 = h → T x = T₀
  /-- The fluid does not cross the walls and they do no work on it. -/
  walls : ∀ x : Event, x 0 ∈ S → x 3 = 0 ∨ x 3 = h → v x 2 = 0
    ∧ v x 0 * partialDeriv 3 (fun y => v y 0) x + v x 1 * partialDeriv 3 (fun y => v y 1) x = 0

/-! ### The fields in units of the layer -/

/-- The units of time and of the three lengths: `h²/κ` and `h`. -/
private noncomputable def layerUnits (κ h : ℝ) : Fin 4 → ℝ := ![h ^ 2 / κ, h, h, h]

private theorem layerUnits_zero (κ h : ℝ) : layerUnits κ h 0 = h ^ 2 / κ := rfl

private theorem layerUnits_succ (κ h : ℝ) (i : Fin 3) : layerUnits κ h i.succ = h := by
  fin_cases i <;> rfl

private theorem contDiff_coord_three : ContDiff ℝ 2 fun y : Event => y 3 :=
  contDiff_pi.1 contDiff_id 3

private theorem partialDeriv_coord_three (i : Fin 4) (x : Event) :
    partialDeriv i (fun y : Event => y 3) x = if i = 3 then 1 else 0 := by
  rw [partialDeriv_coord, Pi.single_apply]
  exact if_congr eq_comm rfl rfl

/-- The derivatives of the excess of the temperature over the profile of pure conduction. -/
private theorem partialDeriv_excess {T : ScalarField} (hT : Differentiable ℝ T) (a : Fin 4 → ℝ)
    (T₀ ΔT : ℝ) (i : Fin 4) (x : Event) :
    partialDeriv i (fun y => (T (scaleCoordinates a y) - T₀) / ΔT - (1 - y 3)) x
      = a i / ΔT * partialDeriv i T (scaleCoordinates a x) + if i = 3 then 1 else 0 := by
  have d1 : DifferentiableAt ℝ (fun y => T (scaleCoordinates a y)) x :=
    (hT _).comp x (scaleCoordinates a).differentiableAt
  have dx : DifferentiableAt ℝ (fun y : Event => y 3) x :=
    contDiff_coord_three.differentiable two_ne_zero x
  have d2 : DifferentiableAt ℝ (fun y => T (scaleCoordinates a y) - T₀) x := d1.sub_const _
  have d3 : DifferentiableAt ℝ (fun y => (T (scaleCoordinates a y) - T₀) / ΔT) x := by
    simpa only [div_eq_mul_inv] using d2.mul_const ΔT⁻¹
  have d4 : DifferentiableAt ℝ (fun y : Event => 1 - y 3) x := dx.const_sub _
  rw [partialDeriv_sub d3 d4, partialDeriv_div_const d2,
    partialDeriv_sub d1 (differentiableAt_const _),
    partialDeriv_sub (differentiableAt_const _) dx, partialDeriv_const, partialDeriv_const,
    partialDeriv_comp_scaleCoordinates a i (hT _), partialDeriv_coord_three, smul_eq_mul]
  ring

private theorem spatialLaplacian_excess {T : ScalarField} (hT : ContDiff ℝ 2 T) (κ h T₀ ΔT : ℝ)
    (x : Event) :
    spatialLaplacian
        (fun y => (T (scaleCoordinates (layerUnits κ h) y) - T₀) / ΔT - (1 - y 3)) x
      = h * h / ΔT * spatialLaplacian T (scaleCoordinates (layerUnits κ h) x) := by
  simp only [spatialLaplacian, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : partialDeriv i.succ
        (fun y => (T (scaleCoordinates (layerUnits κ h) y) - T₀) / ΔT - (1 - y 3))
      = fun y => h / ΔT * partialDeriv i.succ T (scaleCoordinates (layerUnits κ h) y)
        + if i.succ = 3 then (1 : ℝ) else 0 := funext fun y => by
    rw [partialDeriv_excess (hT.differentiable two_ne_zero), layerUnits_succ]
  have dT := (contDiff_partialDeriv (i := i.succ) (n := 1) hT).differentiable one_ne_zero
  have dTa : DifferentiableAt ℝ
      (fun y => partialDeriv i.succ T (scaleCoordinates (layerUnits κ h) y)) x :=
    (dT _).comp x (scaleCoordinates (layerUnits κ h)).differentiableAt
  rw [e, partialDeriv_add (dTa.const_mul _) (differentiableAt_const _), partialDeriv_const,
    add_zero, partialDeriv_const_mul_comp_scaleCoordinates dT, layerUnits_succ]
  ring

/-- The gradient of the pressure after the hydrostatic part of the conduction profile has been
taken out. -/
private theorem partialDeriv_reducedPressure {P : ScalarField} (hP : Differentiable ℝ P)
    (a : Fin 4 → ℝ) (c Ra : ℝ) (i : Fin 4) (x : Event) :
    partialDeriv i (fun y => c * P (scaleCoordinates a y) - Ra * (y 3 - y 3 ^ 2 / 2)) x
      = c * a i * partialDeriv i P (scaleCoordinates a x)
        - Ra * (1 - x 3) * (if i = 3 then 1 else 0) := by
  have dx : DifferentiableAt ℝ (fun y : Event => y 3) x :=
    contDiff_coord_three.differentiable two_ne_zero x
  have dPa : DifferentiableAt ℝ (fun y => P (scaleCoordinates a y)) x :=
    (hP _).comp x (scaleCoordinates a).differentiableAt
  have dsq : DifferentiableAt ℝ (fun y : Event => y 3 * y 3) x := dx.mul dx
  have d2 : DifferentiableAt ℝ (fun y : Event => y 3 * y 3 / 2) x := by
    simpa only [div_eq_mul_inv] using dsq.mul_const (2 : ℝ)⁻¹
  have quad : partialDeriv i (fun y : Event => y 3 - y 3 ^ 2 / 2) x
      = (1 - x 3) * (if i = 3 then 1 else 0) := by
    simp only [pow_two]
    rw [partialDeriv_sub dx d2, partialDeriv_div_const dsq, partialDeriv_mul dx dx,
      partialDeriv_coord_three]
    ring
  have dq : DifferentiableAt ℝ (fun y : Event => y 3 - y 3 ^ 2 / 2) x := by
    simp only [pow_two]
    exact dx.sub d2
  rw [partialDeriv_sub (dPa.const_mul _) (dq.const_mul _),
    partialDeriv_const_mul_comp_scaleCoordinates hP, partialDeriv_const_mul _ dq, quad]
  ring

namespace IsDimensionalBoussinesq

variable {g α ν κ ρ₀ T₀ ΔT h L₁ L₂ : ℝ} {S : Set ℝ} {v : VectorField} {T P : ScalarField}

private theorem momentum_scaled
    (H : IsDimensionalBoussinesq g α ν κ ρ₀ T₀ ΔT h L₁ L₂ S v T P) (x : Event)
    (ht : scaleCoordinates (layerUnits κ h) x 0 ∈ S)
    (hz : scaleCoordinates (layerUnits κ h) x 3 ∈ Icc (0 : ℝ) h) (i : Fin 3) :
    materialDeriv (fun y j => h / κ * v (scaleCoordinates (layerUnits κ h) y) j)
          (fun y => h / κ * v (scaleCoordinates (layerUnits κ h) y) i) x / (ν / κ)
      = -partialDeriv i.succ (fun y =>
            h ^ 2 / (ρ₀ * κ * ν) * P (scaleCoordinates (layerUnits κ h) y)
              - g * α * ΔT * h ^ 3 / (ν * κ) * (y 3 - y 3 ^ 2 / 2)) x
        + (![0, 0, g * α * ΔT * h ^ 3 / (ν * κ)
            * ((T (scaleCoordinates (layerUnits κ h) x) - T₀) / ΔT - (1 - x 3))] : Fin 3 → ℝ) i
        + spatialLaplacian (fun y => h / κ * v (scaleCoordinates (layerUnits κ h) y) i) x := by
  have hν := H.viscosity_pos.ne'
  have hκ := H.diffusivity_pos.ne'
  have hρ := H.density_pos.ne'
  have hΔ := H.temperature_difference_ne_zero
  set A := scaleCoordinates (layerUnits κ h) with hA
  set Ra := g * α * ΔT * h ^ 3 / (ν * κ) with hRa
  set θ := (T (A x) - T₀) / ΔT - (1 - x 3) with hθ
  have hvj : ∀ j, ContDiff ℝ 2 fun y => v y j := contDiff_pi.1 H.contDiff_velocity
  have dv := fun j => (hvj j).differentiable two_ne_zero
  have eq := H.momentum (A x) ht hz i
  rw [materialDeriv] at eq
  have buoy : (![0, 0, Ra * θ] : Fin 3 → ℝ) i = Ra * θ * (if i.succ = 3 then 1 else 0) := by
    fin_cases i <;> simp [Fin.ext_iff]
  have grav : (![0, 0, g * α * (T (A x) - T₀)] : Fin 3 → ℝ) i
      = g * α * (T (A x) - T₀) * (if i.succ = 3 then 1 else 0) := by
    fin_cases i <;> simp [Fin.ext_iff]
  rw [grav] at eq
  have dt : partialDeriv 0 (fun y => h / κ * v (A y) i) x
      = h / κ * (h ^ 2 / κ) * partialDeriv 0 (fun y => v y i) (A x) := by
    rw [hA, partialDeriv_const_mul_comp_scaleCoordinates (dv i), layerUnits_zero]
  have adv : (∑ j : Fin 3, h / κ * v (A x) j * partialDeriv j.succ
        (fun y => h / κ * v (A y) i) x)
      = h / κ * (h / κ) * h
        * ∑ j : Fin 3, v (A x) j * partialDeriv j.succ (fun y => v y i) (A x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA, partialDeriv_const_mul_comp_scaleCoordinates (dv i), layerUnits_succ]
    ring
  have key : partialDeriv 0 (fun y => v y i) (A x)
      = -(∑ j : Fin 3, v (A x) j * partialDeriv j.succ (fun y => v y i) (A x))
        - partialDeriv i.succ P (A x) / ρ₀
        + g * α * (T (A x) - T₀) * (if i.succ = 3 then 1 else 0)
        + ν * spatialLaplacian (fun y => v y i) (A x) := by linear_combination eq
  have eθ : T (A x) - T₀ = ΔT * (θ + (1 - x 3)) := by
    rw [hθ]
    field_simp
    ring
  rw [materialDeriv, dt, adv, buoy, hA,
    spatialLaplacian_const_mul_comp_scaleCoordinates (hvj i) (layerUnits_succ κ h),
    partialDeriv_reducedPressure (H.contDiff_pressure.differentiable one_ne_zero),
    layerUnits_succ, ← hA, key, eθ, hRa]
  field_simp
  ring

private theorem heat_scaled
    (H : IsDimensionalBoussinesq g α ν κ ρ₀ T₀ ΔT h L₁ L₂ S v T P) (x : Event)
    (ht : scaleCoordinates (layerUnits κ h) x 0 ∈ S)
    (hz : scaleCoordinates (layerUnits κ h) x 3 ∈ Icc (0 : ℝ) h) :
    materialDeriv (fun y j => h / κ * v (scaleCoordinates (layerUnits κ h) y) j)
        (fun y => (T (scaleCoordinates (layerUnits κ h) y) - T₀) / ΔT - (1 - y 3)) x
      = h / κ * v (scaleCoordinates (layerUnits κ h) x) 2
        + spatialLaplacian
          (fun y => (T (scaleCoordinates (layerUnits κ h) y) - T₀) / ΔT - (1 - y 3)) x := by
  have hκ := H.diffusivity_pos.ne'
  have hΔ := H.temperature_difference_ne_zero
  have hT := H.contDiff_temperature
  set A := scaleCoordinates (layerUnits κ h) with hA
  have eq := H.heat (A x) ht hz
  rw [materialDeriv] at eq
  have dθ : ∀ i : Fin 4, partialDeriv i (fun y => (T (A y) - T₀) / ΔT - (1 - y 3)) x
      = layerUnits κ h i / ΔT * partialDeriv i T (A x) + if i = 3 then 1 else 0 :=
    fun i => partialDeriv_excess (hT.differentiable two_ne_zero) _ _ _ i x
  have adv : (∑ j : Fin 3, h / κ * v (A x) j
        * partialDeriv j.succ (fun y => (T (A y) - T₀) / ΔT - (1 - y 3)) x)
      = h / κ * h / ΔT * (∑ j : Fin 3, v (A x) j * partialDeriv j.succ T (A x))
        + h / κ * v (A x) 2 := by
    have e3 : ∀ j : Fin 3, (if j.succ = 3 then (1 : ℝ) else 0) = if j = 2 then 1 else 0 :=
      fun j => by fin_cases j <;> simp [Fin.ext_iff]
    have e : ∀ j : Fin 3, h / κ * v (A x) j
          * partialDeriv j.succ (fun y => (T (A y) - T₀) / ΔT - (1 - y 3)) x
        = h / κ * h / ΔT * (v (A x) j * partialDeriv j.succ T (A x))
          + if j = 2 then h / κ * v (A x) j else 0 := fun j => by
      rw [dθ, layerUnits_succ, e3]
      split_ifs <;> ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have key : partialDeriv 0 T (A x)
      = κ * spatialLaplacian T (A x)
        - ∑ j : Fin 3, v (A x) j * partialDeriv j.succ T (A x) := by linear_combination eq
  have n0 : (0 : Fin 4) ≠ 3 := by decide
  have lap : spatialLaplacian (fun y => (T (A y) - T₀) / ΔT - (1 - y 3)) x
      = h * h / ΔT * spatialLaplacian T (A x) := spatialLaplacian_excess hT κ h T₀ ΔT x
  rw [materialDeriv, dθ, layerUnits_zero, ite_eq_right n0, adv, lap, key]
  field_simp
  ring

private theorem incompressible_scaled
    (H : IsDimensionalBoussinesq g α ν κ ρ₀ T₀ ΔT h L₁ L₂ S v T P) (x : Event)
    (ht : scaleCoordinates (layerUnits κ h) x 0 ∈ S)
    (hz : scaleCoordinates (layerUnits κ h) x 3 ∈ Icc (0 : ℝ) h) :
    spatialDiv (fun y j => h / κ * v (scaleCoordinates (layerUnits κ h) y) j) x = 0 := by
  rw [spatialDiv_const_mul_comp_scaleCoordinates
      (H.contDiff_velocity.differentiable two_ne_zero) (layerUnits_succ κ h),
    H.incompressible _ ht hz, mul_zero]

private theorem walls_scaled
    (H : IsDimensionalBoussinesq g α ν κ ρ₀ T₀ ΔT h L₁ L₂ S v T P) (x : Event)
    (ht : scaleCoordinates (layerUnits κ h) x 0 ∈ S) (hz : x 3 = 0 ∨ x 3 = 1) :
    h / κ * v (scaleCoordinates (layerUnits κ h) x) 2 = 0
      ∧ (T (scaleCoordinates (layerUnits κ h) x) - T₀) / ΔT - (1 - x 3) = 0
      ∧ h / κ * v (scaleCoordinates (layerUnits κ h) x) 0
            * partialDeriv 3 (fun y => h / κ * v (scaleCoordinates (layerUnits κ h) y) 0) x
          + h / κ * v (scaleCoordinates (layerUnits κ h) x) 1
            * partialDeriv 3 (fun y => h / κ * v (scaleCoordinates (layerUnits κ h) y) 1) x
          = 0 := by
  have hΔ := H.temperature_difference_ne_zero
  have dv := fun j => (contDiff_pi.1 H.contDiff_velocity j).differentiable two_ne_zero
  set A := scaleCoordinates (layerUnits κ h) with hA
  have A3 : A x 3 = h * x 3 := by
    rw [hA, scaleCoordinates_apply, show (3 : Fin 4) = (2 : Fin 3).succ from rfl, layerUnits_succ]
  have wall : A x 3 = 0 ∨ A x 3 = h := by
    rcases hz with hz | hz
    · exact Or.inl (by rw [A3, hz, mul_zero])
    · exact Or.inr (by rw [A3, hz, mul_one])
  have w := H.walls (A x) ht wall
  refine ⟨by rw [w.1, mul_zero], ?_, ?_⟩
  · rcases hz with hz | hz
    · have l := H.lower_temperature (A x) ht (by rw [A3, hz, mul_zero])
      rw [l, hz, add_sub_cancel_left, div_self hΔ, sub_zero, sub_self]
    · have u := H.upper_temperature (A x) ht (by rw [A3, hz, mul_one])
      rw [u, hz, sub_self, zero_div, sub_self, sub_zero]
  · have a3 : layerUnits κ h 3 = h := layerUnits_succ κ h 2
    rw [hA, partialDeriv_const_mul_comp_scaleCoordinates (dv 0),
      partialDeriv_const_mul_comp_scaleCoordinates (dv 1), a3, ← hA]
    linear_combination (h / κ * (h / κ * h)) * w.2

/-- A function with the periods of the cell has the periods `L₁/h`, `L₂/h` in units of `h`. -/
private theorem periodic_scaled {F : Type*} {f : Event → F} (hf : IsCellPeriodic L₁ L₂ f)
    (hh : h ≠ 0) (κ : ℝ) :
    IsCellPeriodic (L₁ / h) (L₂ / h) fun x => f (scaleCoordinates (layerUnits κ h) x) := by
  have shift : ∀ (i : Fin 3) (L : ℝ) (x : Event),
      scaleCoordinates (layerUnits κ h) (x + Pi.single i.succ (L / h))
        = scaleCoordinates (layerUnits κ h) x + Pi.single i.succ L := fun i L x => by
    rw [scaleCoordinates_add_single, layerUnits_succ, mul_div_cancel₀ _ hh]
  intro x
  have h1 := shift 0 L₁ x
  have h2 := shift 1 L₂ x
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h1 h2
  refine ⟨?_, ?_⟩ <;> beta_reduce
  · rw [h1]
    exact (hf _).1
  · rw [h2]
    exact (hf _).2

/-- **The equations in units of the layer**: with lengths in units of `h`, times in units of
`h²/κ` and temperatures in units of `ΔT`, a dimensional flow is a flow of Boussinesq with
`Pr = ν/κ` and `Ra = g α ΔT h³/(ν κ)`. -/
theorem isBoussinesqFlow (H : IsDimensionalBoussinesq g α ν κ ρ₀ T₀ ΔT h L₁ L₂ S v T P) :
    IsBoussinesqFlow (ν / κ) (g * α * ΔT * h ^ 3 / (ν * κ)) (L₁ / h) (L₂ / h)
      {s | h ^ 2 / κ * s ∈ S}
      (fun x i => h / κ * v (scaleCoordinates ![h ^ 2 / κ, h, h, h] x) i)
      (fun x => (T (scaleCoordinates ![h ^ 2 / κ, h, h, h] x) - T₀) / ΔT - (1 - x 3))
      (fun x => h ^ 2 / (ρ₀ * κ * ν) * P (scaleCoordinates ![h ^ 2 / κ, h, h, h] x)
        - g * α * ΔT * h ^ 3 / (ν * κ) * (x 3 - x 3 ^ 2 / 2)) := by
  have hν := H.viscosity_pos
  have hκ := H.diffusivity_pos
  have hh := H.height_pos
  have cx3 : ContDiff ℝ 2 fun y : Event => y 3 := contDiff_coord_three
  have cA : ContDiff ℝ 2 (scaleCoordinates (layerUnits κ h)) := ContinuousLinearMap.contDiff _
  have hvj : ∀ j, ContDiff ℝ 2 fun y => v y j := contDiff_pi.1 H.contDiff_velocity
  have mem : ∀ x : Event, x 3 ∈ Icc (0 : ℝ) 1
      → scaleCoordinates (layerUnits κ h) x 3 ∈ Icc (0 : ℝ) h := fun x hx => by
    have A3 : scaleCoordinates (layerUnits κ h) x 3 = h * x 3 := by
      rw [scaleCoordinates_apply, show (3 : Fin 4) = (2 : Fin 3).succ from rfl, layerUnits_succ]
    rw [A3]
    exact ⟨mul_nonneg hh.le hx.1, mul_le_of_le_one_right hh.le hx.2⟩
  have time : ∀ x : Event, x 0 ∈ {s | h ^ 2 / κ * s ∈ S}
      → scaleCoordinates (layerUnits κ h) x 0 ∈ S := fun x hx => by
    rw [scaleCoordinates_apply, layerUnits_zero]
    exact hx
  have pv := periodic_scaled H.periodic_velocity hh.ne' κ
  have pT := periodic_scaled H.periodic_temperature hh.ne' κ
  have pP := periodic_scaled H.periodic_pressure hh.ne' κ
  have x3per : ∀ (x : Event) (L : ℝ) (i : Fin 4), i ≠ 3 → (x + Pi.single i L : Event) 3 = x 3 :=
    fun x L i hi => by rw [Pi.add_apply, Pi.single_eq_of_ne hi.symm, add_zero]
  have n1 : (1 : Fin 4) ≠ 3 := by decide
  have n2 : (2 : Fin 4) ≠ 3 := by decide
  refine
    { prandtl_pos := div_pos hν hκ
      period_one_pos := div_pos H.period_one_pos hh
      period_two_pos := div_pos H.period_two_pos hh
      contDiff_velocity := contDiff_pi.2 fun i => contDiff_const.mul ((hvj i).comp cA)
      contDiff_temperature :=
        (((H.contDiff_temperature.comp cA).sub contDiff_const).div_const _).sub
          (contDiff_const.sub cx3)
      contDiff_pressure := (contDiff_const.mul (H.contDiff_pressure.comp (cA.of_le one_le_two))).sub
        (contDiff_const.mul
          ((cx3.of_le one_le_two).sub (((cx3.of_le one_le_two).pow 2).div_const _)))
      periodic_velocity := fun x => ⟨?_, ?_⟩
      periodic_temperature := fun x => ⟨?_, ?_⟩
      periodic_pressure := fun x => ⟨?_, ?_⟩
      momentum := fun x ht hz i => H.momentum_scaled x (time x ht) (mem x hz) i
      heat := fun x ht hz => H.heat_scaled x (time x ht) (mem x hz)
      incompressible := fun x ht hz => H.incompressible_scaled x (time x ht) (mem x hz)
      walls := fun x ht hz => H.walls_scaled x (time x ht) hz }
  · funext i
    exact congrArg (h / κ * · i) (pv x).1
  · funext i
    exact congrArg (h / κ * · i) (pv x).2
  · beta_reduce
    rw [x3per _ _ _ n1]
    exact congrArg (fun t => (t - T₀) / ΔT - (1 - x 3)) (pT x).1
  · beta_reduce
    rw [x3per _ _ _ n2]
    exact congrArg (fun t => (t - T₀) / ΔT - (1 - x 3)) (pT x).2
  · beta_reduce
    rw [x3per _ _ _ n1]
    exact congrArg (h ^ 2 / (ρ₀ * κ * ν) * ·
      - g * α * ΔT * h ^ 3 / (ν * κ) * (x 3 - x 3 ^ 2 / 2)) (pP x).1
  · beta_reduce
    rw [x3per _ _ _ n2]
    exact congrArg (h ^ 2 / (ρ₀ * κ * ν) * ·
      - g * α * ΔT * h ^ 3 / (ν * κ) * (x 3 - x 3 ^ 2 / 2)) (pP x).2

end IsDimensionalBoussinesq

end PhysicsMath.FluidDynamics.Convection
