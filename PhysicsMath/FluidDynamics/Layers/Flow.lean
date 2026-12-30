module

public import PhysicsMath.FluidDynamics.Viscous.NavierStokes
public import PhysicsMath.Mathematics.LayerGradient

/-!
# Viscous flow in a layer between two walls

An incompressible viscous fluid of constant density fills the layer `0 ≤ x₃ ≤ h`. All fields are
periodic in `x₁` and `x₂` with the periods `L₁`, `L₂`; integrals are taken over the cell
`[0, L₁] × [0, L₂] × [0, h]`.

The fields are functions on all of spacetime that are smooth there, and satisfy the equations **in
the layer and at the times of the set `S` only**. A function that is smooth up to the walls has a
smooth extension, so nothing is lost.

**No existence of solutions is claimed.** For the Navier–Stokes equations in three dimensions it is
not known in general that smooth solutions exist for all times; every theorem speaks about a
solution that is given.

## Physical assumptions
- Cauchy's equation of motion with the stress of a Newtonian fluid (`newtonianStress`, which
  satisfies `IsNewtonianStress`), a constant density `ρ₀ > 0` and a shear viscosity `mu > 0`.
- `div v = 0`.
- The boundary conditions are inputs that describe the system: `NoSlip` says that the fluid moves
  with the wall. A body force is an input too; a uniform one describes a mean pressure gradient.

## Main definitions
- `IsLayerFlow lam mu ρ₀ h L₁ L₂ S v p b`
- `NoSlip S v z U`

## Main results
- `IsLayerFlow.navierStokes`: `∂ₜvᵢ + vⱼ ∂ⱼvᵢ = −∂ᵢp/ρ₀ + ν Δvᵢ + bᵢ`, `ν = mu/ρ₀`
- `IsLayerFlow.energy_balance`: for walls that the fluid does not cross,
  `d/dt ½ρ₀∫|v|² = mu [∫∫ v · ∂₃v]₀ʰ − mu ∫|∇v|² + ρ₀ ∫ b · v`

## Not covered
- Curved walls, walls that move in the direction of their normal, and unbounded layers.

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §15, §17
-/

@[expose] public section

open MeasureTheory Set PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
  PhysicsMath.FluidDynamics.Viscous
open scoped ContDiff

namespace PhysicsMath.FluidDynamics.Layers

/-- An incompressible viscous flow of constant density `ρ₀` in the layer `0 ≤ x₃ ≤ h`, periodic in
the two horizontal directions, at the times of the set `S`. -/
structure IsLayerFlow (lam mu ρ₀ h L₁ L₂ : ℝ) (S : Set ℝ) (v : VectorField) (p : ScalarField)
    (b : VectorField) : Prop where
  density_pos : 0 < ρ₀
  viscosity_pos : 0 < mu
  height_pos : 0 < h
  period_one_pos : 0 < L₁
  period_two_pos : 0 < L₂
  contDiff_velocity : ContDiff ℝ 2 v
  contDiff_pressure : ContDiff ℝ 1 p
  periodic_velocity : IsCellPeriodic L₁ L₂ v
  periodic_pressure : IsCellPeriodic L₁ L₂ p
  /-- Cauchy's equation of motion with the stress of a Newtonian fluid, in the layer. -/
  momentum : ∀ x : Event, x 0 ∈ S → x 3 ∈ Icc 0 h → ∀ i,
    ρ₀ * materialDeriv v (fun y => v y i) x
      = tensorDivergence (newtonianStress lam mu p v) x i + ρ₀ * b x i
  /-- The fluid is incompressible. -/
  incompressible : ∀ x : Event, x 0 ∈ S → x 3 ∈ Icc 0 h → spatialDiv v x = 0

/-- **No slip** at the wall `x₃ = z` that moves with the velocity `U`: the fluid has the velocity
of the wall. -/
def NoSlip (S : Set ℝ) (v : VectorField) (z : ℝ) (U : Fin 3 → ℝ) : Prop :=
  ∀ x : Event, x 0 ∈ S → x 3 = z → v x = U

theorem NoSlip.layerPoint {S : Set ℝ} {v : VectorField} {z t : ℝ} {U : Fin 3 → ℝ}
    (hv : NoSlip S v z U) (ht : t ∈ S) (x y : ℝ) : v (layerPoint t x y z) = U :=
  hv _ ht rfl

namespace IsLayerFlow

variable {lam mu ρ₀ h L₁ L₂ : ℝ} {S T : Set ℝ} {v b : VectorField} {p : ScalarField}

theorem mono (H : IsLayerFlow lam mu ρ₀ h L₁ L₂ S v p b) (hTS : T ⊆ S) :
    IsLayerFlow lam mu ρ₀ h L₁ L₂ T v p b :=
  { H with
    momentum := fun x hx => H.momentum x (hTS hx)
    incompressible := fun x hx => H.incompressible x (hTS hx) }

theorem div_eq_zero (H : IsLayerFlow lam mu ρ₀ h L₁ L₂ S v p b) {t : ℝ} (ht : t ∈ S) (x y : ℝ) :
    ∀ z ∈ Icc 0 h, spatialDiv v (layerPoint t x y z) = 0 := fun _ hz =>
  H.incompressible _ ht hz

/-- The **Navier–Stokes equation** of the flow in the layer:
`∂ₜvᵢ + vⱼ ∂ⱼvᵢ = −∂ᵢp/ρ₀ + ν Δvᵢ + bᵢ` with `ν = mu/ρ₀`. -/
theorem navierStokes (H : IsLayerFlow lam mu ρ₀ h L₁ L₂ S v p b) {t : ℝ} (ht : t ∈ S)
    (x y : ℝ) {z : ℝ} (hz : z ∈ Icc 0 h) (i : Fin 3) :
    materialDeriv v (fun w => v w i) (layerPoint t x y z)
      = -partialDeriv i.succ p (layerPoint t x y z) / ρ₀
        + mu / ρ₀ * spatialLaplacian (fun w => v w i) (layerPoint t x y z)
        + b (layerPoint t x y z) i := by
  have hρ := H.density_pos.ne'
  have hdiv : partialDeriv i.succ (spatialDiv v) (layerPoint t x y z) = 0 :=
    partialDeriv_eq_zero_of_layer H.height_pos
      ((contDiff_spatialDiv (m := 1) H.contDiff_velocity).differentiable one_ne_zero)
      (H.div_eq_zero ht) i x y hz
  have hm := H.momentum (layerPoint t x y z) ht hz i
  rw [tensorDivergence_newtonianStress H.contDiff_velocity H.contDiff_pressure, hdiv, mul_zero,
    add_zero] at hm
  field_simp
  linear_combination hm

/-- **Balance of the kinetic energy** of a flow that does not cross the walls: the work of the
viscous forces at the walls and of the body force, minus the dissipation `mu ∫|∇v|²`. -/
theorem energy_balance (H : IsLayerFlow lam mu ρ₀ h L₁ L₂ S v p b) (hb : Continuous b) {t : ℝ}
    (ht : t ∈ S) (h0 : ∀ x y, v (layerPoint t x y 0) 2 = 0)
    (h1 : ∀ x y, v (layerPoint t x y h) 2 = 0) :
    HasDerivAt (fun s => ρ₀ / 2 * layerIntegral L₁ L₂ h (fun x => ∑ i : Fin 3, v x i ^ 2) s)
      (mu * (planeIntegral L₁ L₂
            (fun x => ∑ i : Fin 3, v x i * partialDeriv 3 (fun y => v y i) x) t h
          - planeIntegral L₁ L₂
            (fun x => ∑ i : Fin 3, v x i * partialDeriv 3 (fun y => v y i) x) t 0)
        - mu * layerIntegral L₁ L₂ h (gradSq v) t
        + ρ₀ * layerIntegral L₁ L₂ h (fun x => ∑ i : Fin 3, b x i * v x i) t) t := by
  have hρ := H.density_pos.ne'
  have key := hasDerivAt_layerIntegral_energy (a := ρ₀⁻¹) (ν := mu / ρ₀) (f := b) H.height_pos.le
    H.contDiff_velocity H.contDiff_pressure hb H.periodic_velocity H.periodic_pressure
    (H.div_eq_zero ht) h0 h1 fun x y z hz i => by
      have h := H.navierStokes ht x y hz i
      rw [materialDeriv] at h
      linear_combination h
  have e : (fun s => ρ₀ / 2 * layerIntegral L₁ L₂ h (fun x => ∑ i : Fin 3, v x i ^ 2) s)
      = fun s => ρ₀ * (1 / 2 * layerIntegral L₁ L₂ h (fun x => ∑ i : Fin 3, v x i ^ 2) s) := by
    funext s
    ring
  rw [e]
  refine (key.const_mul ρ₀).congr_deriv ?_
  field_simp

end IsLayerFlow

end PhysicsMath.FluidDynamics.Layers
