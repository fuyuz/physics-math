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
  have hv := H.contDiff_velocity
  have hv1 : ContDiff ℝ 1 v := hv.of_le one_le_two
  have hvj : ∀ j, ContDiff ℝ 1 fun y => v y j := contDiff_pi.1 hv1
  have hvc : ∀ j, Continuous fun y => v y j := fun j => (hvj j).continuous
  have hd : ∀ (κ : Fin 4) (j : Fin 3), Continuous (partialDeriv κ fun y => v y j) :=
    fun _ j => continuous_partialDeriv (hvj j)
  -- the four terms of `∫ v · ∂ₜv`
  set A : ScalarField := fun x => ∑ i : Fin 3, v x i
    * ∑ j : Fin 3, v x j * partialDeriv j.succ (fun y => v y i) x with hA
  set B : ScalarField := fun x => ∑ i : Fin 3, v x i * partialDeriv i.succ p x with hB
  set C : ScalarField := fun x => ∑ i : Fin 3, v x i * spatialLaplacian (fun y => v y i) x
    with hC
  set D : ScalarField := fun x => ∑ i : Fin 3, b x i * v x i with hD
  have cA : Continuous A := continuous_finsetSum _ fun i _ => (hvc i).mul
    (continuous_finsetSum _ fun j _ => (hvc j).mul (hd _ _))
  have cB : Continuous B := continuous_finsetSum _ fun i _ =>
    (hvc i).mul (continuous_partialDeriv H.contDiff_pressure)
  have cC : Continuous C := continuous_finsetSum _ fun i _ => (hvc i).mul
    (continuous_finsetSum _ fun j _ => continuous_partialDeriv
      (contDiff_partialDeriv (n := 1) (contDiff_pi.1 hv i)))
  have cD : Continuous D := continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp hb).mul (hvc i)
  have key : layerIntegral L₁ L₂ h (fun x => ∑ i : Fin 3, v x i * partialDeriv 0 (fun y => v y i) x)
      t = layerIntegral L₁ L₂ h (fun x => -A x + -(ρ₀⁻¹) * B x + mu / ρ₀ * C x + D x) t := by
    refine layerIntegral_congr H.height_pos.le fun x y z hz => ?_
    have hns : ∀ i : Fin 3, partialDeriv 0 (fun w => v w i) (layerPoint t x y z)
        = -(∑ j : Fin 3, v (layerPoint t x y z) j
            * partialDeriv j.succ (fun w => v w i) (layerPoint t x y z))
          + -(ρ₀⁻¹) * partialDeriv i.succ p (layerPoint t x y z)
          + mu / ρ₀ * spatialLaplacian (fun w => v w i) (layerPoint t x y z)
          + b (layerPoint t x y z) i := fun i => by
      have h := H.navierStokes ht x y hz i
      rw [materialDeriv] at h
      linear_combination h
    simp only [hA, hB, hC, hD, hns, Fin.sum_univ_three]
    ring
  have c1 : Continuous fun x => -A x := cA.neg
  have c2 : Continuous fun x => -(ρ₀⁻¹) * B x := continuous_const.mul cB
  have c3 : Continuous fun x => mu / ρ₀ * C x := continuous_const.mul cC
  have c12 : Continuous fun x => -A x + -(ρ₀⁻¹) * B x := c1.add c2
  have c123 : Continuous fun x => -A x + -(ρ₀⁻¹) * B x + mu / ρ₀ * C x := c12.add c3
  rw [layerIntegral_add c123 cD, layerIntegral_add c12 c3, layerIntegral_add c1 c2,
    layerIntegral_neg, layerIntegral_const_mul, layerIntegral_const_mul] at key
  have hdiv := H.div_eq_zero ht
  have eA : layerIntegral L₁ L₂ h A t = 0 := layerIntegral_inner_convective H.height_pos.le hv
    H.periodic_velocity hdiv h0 h1
  have eB : layerIntegral L₁ L₂ h B t = 0 := layerIntegral_inner_gradient H.height_pos.le
    H.contDiff_pressure hv1 H.periodic_pressure H.periodic_velocity hdiv h0 h1
  have eC := layerIntegral_inner_laplacian (h := h) hv H.periodic_velocity t
  rw [← hC] at eC
  rw [eA, eB, eC, neg_zero, mul_zero, add_zero, zero_add] at key
  -- the derivative of the energy
  have hsq : ∀ s, layerIntegral L₁ L₂ h (fun x => ∑ i : Fin 3, v x i ^ 2) s
      = ∑ i : Fin 3, layerIntegral L₁ L₂ h (fun x => v x i ^ 2) s := fun s =>
    layerIntegral_sum _ fun i _ => (hvc i).pow 2
  have hder := (HasDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    hasDerivAt_layerIntegral_sq (L₁ := L₁) (L₂ := L₂) (h := h) (hvj i) t).const_mul (ρ₀ / 2)
  simp only [← hsq] at hder
  refine hder.congr_deriv ?_
  have cT : ∀ i : Fin 3, Continuous fun x => v x i * partialDeriv 0 (fun y => v y i) x :=
    fun i => (hvc i).mul (hd _ _)
  rw [← Finset.mul_sum, ← layerIntegral_sum _ fun i _ => cT i, key]
  have hρ := H.density_pos.ne'
  field_simp

end IsLayerFlow

end PhysicsMath.FluidDynamics.Layers
