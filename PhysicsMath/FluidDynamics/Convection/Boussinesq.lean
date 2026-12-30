module

public import PhysicsMath.ContinuumMechanics.Foundations.Basic
public import PhysicsMath.Mathematics.LayerGradient

/-!
# A layer of fluid heated from below: the equations of Boussinesq

The layer is `0 < x₃ < 1`; units are its thickness, the time of heat diffusion and the temperature
difference of the walls. The temperature is `T = 1 − x₃ + θ`, so `θ` is the deviation from heat
conduction at rest. With the Prandtl number `Pr` and the Rayleigh number `Ra`,
`(∂ₜu + u·∇u)/Pr = −∇p + Ra θ e₃ + Δu`, `∂ₜθ + u·∇θ = u₃ + Δθ`, `div u = 0`.

All fields are periodic in `x₁`, `x₂` with the periods `L₁`, `L₂`. They are functions on all of
spacetime that are smooth there, and satisfy the equations **in the layer and at the times of the
set `S` only**; a function that is smooth up to the walls has a smooth extension, so nothing is
lost. **No existence of solutions is claimed**: in three dimensions it is not known that smooth
solutions exist for all times.

The linear equations of Boussinesq of a rotating stratified fluid are `IsLinearBoussinesq`
(`Rotating/InertiaGravityWaves.lean`).

## Physical assumptions
These equations are the description of the system used here; they contain the approximation of
**Boussinesq** (the density is constant except in the buoyancy force; viscosity, heat conductivity
and expansion coefficient are constant; dissipative heating is neglected). `Scaling.lean` derives
the units. The boundary conditions are inputs: at both walls `u₃ = 0`, `θ = 0` and
`u₁ ∂₃u₁ + u₂ ∂₃u₂ = 0`, which holds at rigid walls (`u = 0`) and at free ones
(`∂₃u₁ = ∂₃u₂ = 0`).

## Main definitions
- `IsBoussinesqFlow Pr Ra L₁ L₂ S u θ p`, `IsStressFree`
- `convectionEnergy`: `½ (∫|u|²/Pr + Ra ∫θ²)`
- `nusselt`: the heat flux in units of that of conduction

## Main results
- `IsBoussinesqFlow.hasDerivAt_velocity_sq`: `d/dt ½∫|u|²/Pr = Ra ∫u₃θ − ∫|∇u|²`
- `IsBoussinesqFlow.hasDerivAt_temperature_sq`: `d/dt ½∫θ² = ∫u₃θ − ∫|∇θ|²`

## References
- Lord Rayleigh, *On convection currents in a horizontal layer of fluid, when the higher
  temperature is on the under side*, Philos. Mag. **32**, 529 (1916)
-/

@[expose] public section

open MeasureTheory Set PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics

namespace PhysicsMath.FluidDynamics.Convection

/-- A flow of Boussinesq in the layer `0 ≤ x₃ ≤ 1`, periodic in the horizontal directions, at the
times of the set `S`, with walls that the fluid does not cross, that are held at fixed
temperatures and do no work. -/
structure IsBoussinesqFlow (Pr Ra L₁ L₂ : ℝ) (S : Set ℝ) (u : VectorField) (θ p : ScalarField) :
    Prop where
  prandtl_pos : 0 < Pr
  period_one_pos : 0 < L₁
  period_two_pos : 0 < L₂
  contDiff_velocity : ContDiff ℝ 2 u
  contDiff_temperature : ContDiff ℝ 2 θ
  contDiff_pressure : ContDiff ℝ 1 p
  periodic_velocity : IsCellPeriodic L₁ L₂ u
  periodic_temperature : IsCellPeriodic L₁ L₂ θ
  periodic_pressure : IsCellPeriodic L₁ L₂ p
  /-- The equation of motion with the buoyancy `Ra θ`. -/
  momentum : ∀ x : Event, x 0 ∈ S → x 3 ∈ Icc (0 : ℝ) 1 → ∀ i,
    materialDeriv u (fun y => u y i) x / Pr
      = -partialDeriv i.succ p x + (![0, 0, Ra * θ x] : Fin 3 → ℝ) i
        + spatialLaplacian (fun y => u y i) x
  /-- Heat: conduction and transport of the profile of conduction. -/
  heat : ∀ x : Event, x 0 ∈ S → x 3 ∈ Icc (0 : ℝ) 1 →
    materialDeriv u θ x = u x 2 + spatialLaplacian θ x
  /-- The fluid is incompressible. -/
  incompressible : ∀ x : Event, x 0 ∈ S → x 3 ∈ Icc (0 : ℝ) 1 → spatialDiv u x = 0
  /-- The fluid does not cross the walls, their temperatures are fixed and they do no work. -/
  walls : ∀ x : Event, x 0 ∈ S → x 3 = 0 ∨ x 3 = 1 → u x 2 = 0 ∧ θ x = 0
    ∧ u x 0 * partialDeriv 3 (fun y => u y 0) x + u x 1 * partialDeriv 3 (fun y => u y 1) x = 0

/-- A wall at the height `z` without tangential stress: `∂₃u₁ = ∂₃u₂ = 0`. Rigid walls are
`NoSlip S u z 0` in `Layers/Flow.lean`. -/
def IsStressFree (S : Set ℝ) (u : VectorField) (z : ℝ) : Prop :=
  ∀ x : Event, x 0 ∈ S → x 3 = z →
    partialDeriv 3 (fun y => u y 0) x = 0 ∧ partialDeriv 3 (fun y => u y 1) x = 0

/-- The energy `½ (∫|u|²/Pr + Ra ∫θ²)`. -/
noncomputable def convectionEnergy (Pr Ra L₁ L₂ : ℝ) (u : VectorField) (θ : ScalarField)
    (t : ℝ) : ℝ :=
  1 / 2 * (layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) t / Pr
    + Ra * layerIntegral L₁ L₂ 1 (fun x => θ x ^ 2) t)

/-- The **Nusselt number** at the time `t`: one plus the mean of `u₃θ` over the cell, the heat flux
through the layer in units of that of conduction. -/
noncomputable def nusselt (L₁ L₂ : ℝ) (u : VectorField) (θ : ScalarField) (t : ℝ) : ℝ :=
  1 + layerIntegral L₁ L₂ 1 (fun x => u x 2 * θ x) t / (L₁ * L₂)

namespace IsBoussinesqFlow

variable {Pr Ra L₁ L₂ t : ℝ} {S T : Set ℝ} {u : VectorField} {θ p : ScalarField}

theorem mono (H : IsBoussinesqFlow Pr Ra L₁ L₂ S u θ p) (hTS : T ⊆ S) :
    IsBoussinesqFlow Pr Ra L₁ L₂ T u θ p :=
  { H with
    momentum := fun x hx => H.momentum x (hTS hx)
    heat := fun x hx => H.heat x (hTS hx)
    incompressible := fun x hx => H.incompressible x (hTS hx)
    walls := fun x hx => H.walls x (hTS hx) }

theorem div_eq_zero (H : IsBoussinesqFlow Pr Ra L₁ L₂ S u θ p) (ht : t ∈ S) (x y : ℝ) :
    ∀ z ∈ Icc (0 : ℝ) 1, spatialDiv u (layerPoint t x y z) = 0 := fun _ hz =>
  H.incompressible _ ht hz

theorem normal_lower (H : IsBoussinesqFlow Pr Ra L₁ L₂ S u θ p) (ht : t ∈ S) (x y : ℝ) :
    u (layerPoint t x y 0) 2 = 0 :=
  (H.walls _ ht (Or.inl rfl)).1

theorem normal_upper (H : IsBoussinesqFlow Pr Ra L₁ L₂ S u θ p) (ht : t ∈ S) (x y : ℝ) :
    u (layerPoint t x y 1) 2 = 0 :=
  (H.walls _ ht (Or.inr rfl)).1

theorem temperature_lower (H : IsBoussinesqFlow Pr Ra L₁ L₂ S u θ p) (ht : t ∈ S) (x y : ℝ) :
    θ (layerPoint t x y 0) = 0 :=
  (H.walls _ ht (Or.inl rfl)).2.1

theorem temperature_upper (H : IsBoussinesqFlow Pr Ra L₁ L₂ S u θ p) (ht : t ∈ S) (x y : ℝ) :
    θ (layerPoint t x y 1) = 0 :=
  (H.walls _ ht (Or.inr rfl)).2.1

private theorem continuous_component (H : IsBoussinesqFlow Pr Ra L₁ L₂ S u θ p) (i : Fin 3) :
    Continuous fun x => u x i :=
  (contDiff_pi.1 H.contDiff_velocity i).continuous

private theorem continuous_deriv_component (H : IsBoussinesqFlow Pr Ra L₁ L₂ S u θ p)
    (κ : Fin 4) (i : Fin 3) : Continuous (partialDeriv κ fun y => u y i) :=
  continuous_partialDeriv (contDiff_pi.1 (H.contDiff_velocity.of_le one_le_two) i)

/-- **The balance of the kinetic energy**: `d/dt ½∫|u|²/Pr = Ra ∫u₃θ − ∫|∇u|²`. -/
theorem hasDerivAt_velocity_sq (H : IsBoussinesqFlow Pr Ra L₁ L₂ S u θ p) (ht : t ∈ S) :
    HasDerivAt (fun s => 1 / 2 * layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) s / Pr)
      (Ra * layerIntegral L₁ L₂ 1 (fun x => u x 2 * θ x) t
        - layerIntegral L₁ L₂ 1 (gradSq u) t) t := by
  have hPr := H.prandtl_pos.ne'
  set f : Event → Fin 3 → ℝ := fun q => Pr • ![0, 0, Ra * θ q] with hf
  have cθ := H.contDiff_temperature.continuous
  have cf : Continuous f := by
    refine (continuous_pi fun i => ?_).const_smul Pr
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const.mul cθ
  have key := hasDerivAt_layerIntegral_energy (L₁ := L₁) (L₂ := L₂) (a := Pr) (ν := Pr) (f := f)
    (h := 1) zero_le_one H.contDiff_velocity H.contDiff_pressure cf H.periodic_velocity
    H.periodic_pressure (H.div_eq_zero ht) (H.normal_lower ht) (H.normal_upper ht)
    fun x y z hz i => by
      have h := H.momentum (layerPoint t x y z) ht hz i
      rw [materialDeriv, div_eq_iff hPr] at h
      simp only [hf, Pi.smul_apply, smul_eq_mul]
      linear_combination h
  have wall : ∀ z, z = 0 ∨ z = 1 → planeIntegral L₁ L₂
      (fun x => ∑ i : Fin 3, u x i * partialDeriv 3 (fun y => u y i) x) t z = 0 := by
    intro z hz
    rw [planeIntegral_congr (g := fun _ => 0) fun x y => ?_, planeIntegral_const, mul_zero]
    have w := H.walls (layerPoint t x y z) ht hz
    rw [Fin.sum_univ_three, w.1, w.2.2, zero_mul, add_zero]
  have work : (fun x => ∑ i : Fin 3, f x i * u x i) = fun x => Pr * Ra * (u x 2 * θ x) := by
    funext x
    simp only [hf, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
    ring
  rw [wall 1 (Or.inr rfl), wall 0 (Or.inl rfl), work, layerIntegral_const_mul] at key
  have e : (fun s => 1 / 2 * layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) s / Pr)
      = fun s => 1 / 2 * layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) s * Pr⁻¹ := by
    funext s
    rw [div_eq_mul_inv]
  rw [e]
  refine (key.mul_const Pr⁻¹).congr_deriv ?_
  field_simp
  ring

/-- **The balance of the temperature**: `d/dt ½∫θ² = ∫u₃θ − ∫|∇θ|²`. -/
theorem hasDerivAt_temperature_sq (H : IsBoussinesqFlow Pr Ra L₁ L₂ S u θ p) (ht : t ∈ S) :
    HasDerivAt (fun s => 1 / 2 * layerIntegral L₁ L₂ 1 (fun x => θ x ^ 2) s)
      (layerIntegral L₁ L₂ 1 (fun x => u x 2 * θ x) t
        - layerIntegral L₁ L₂ 1 (fun x => ∑ j : Fin 3, partialDeriv j.succ θ x ^ 2) t) t := by
  have hv1 : ContDiff ℝ 1 u := H.contDiff_velocity.of_le one_le_two
  have hθ := H.contDiff_temperature
  have hθ1 : ContDiff ℝ 1 θ := hθ.of_le one_le_two
  have hvc := H.continuous_component
  have hdθ : ∀ κ : Fin 4, Continuous (partialDeriv κ θ) := fun _ => continuous_partialDeriv hθ1
  set A : ScalarField := fun x => ∑ j : Fin 3, u x j * partialDeriv j.succ (fun y => θ y ^ 2) x
    with hA
  set C : ScalarField := fun x => θ x * spatialLaplacian θ x with hC
  set D : ScalarField := fun x => u x 2 * θ x with hD
  have hθ2 : ContDiff ℝ 1 fun y => θ y ^ 2 := hθ1.pow 2
  have cA : Continuous A := continuous_finsetSum _ fun j _ =>
    (hvc j).mul (continuous_partialDeriv hθ2)
  have cC : Continuous C := hθ.continuous.mul (continuous_finsetSum _ fun j _ =>
    continuous_partialDeriv (contDiff_partialDeriv (n := 1) hθ))
  have cD : Continuous D := (hvc 2).mul hθ.continuous
  have sq : ∀ (κ : Fin 4) (x : Event), partialDeriv κ (fun y => θ y ^ 2) x
      = 2 * θ x * partialDeriv κ θ x := by
    intro κ x
    have h3 := ((hθ1.differentiable one_ne_zero x).hasFDerivAt.pow 2).fderiv
    unfold partialDeriv
    rw [h3]
    simp only [Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat, _root_.smul_apply,
      smul_eq_mul]
  have key : layerIntegral L₁ L₂ 1 (fun x => θ x * partialDeriv 0 θ x) t
      = layerIntegral L₁ L₂ 1 (fun x => -(1 / 2) * A x + C x + D x) t := by
    refine layerIntegral_congr zero_le_one fun x y z hz => ?_
    set q := layerPoint t x y z with hq
    have h := H.heat q ht hz
    rw [materialDeriv] at h
    simp only [hA, hC, hD, sq, Fin.sum_univ_three] at h ⊢
    linear_combination θ q * h
  have c1 : Continuous fun x => -(1 / 2) * A x := continuous_const.mul cA
  have c12 := c1.fun_add cC
  rw [layerIntegral_add c12 cD, layerIntegral_add c1 cC, layerIntegral_const_mul] at key
  have eA : layerIntegral L₁ L₂ 1 A t = 0 := by
    have h := layerIntegral_transport (L₁ := L₁) (L₂ := L₂) (t := t) zero_le_one hθ2 hv1
      (H.periodic_temperature.comp fun a => a ^ 2) H.periodic_velocity (H.div_eq_zero ht)
    have wall : ∀ z, z = 0 ∨ z = 1 → planeIntegral L₁ L₂ (fun x => θ x ^ 2 * u x 2) t z = 0 := by
      intro z hz
      rw [planeIntegral_congr (g := fun _ => 0) fun x y => ?_, planeIntegral_const, mul_zero]
      rw [(H.walls (layerPoint t x y z) ht hz).2.1]
      ring
    rw [wall 1 (Or.inr rfl), wall 0 (Or.inl rfl), sub_zero] at h
    exact h
  have eC : layerIntegral L₁ L₂ 1 C t
      = -layerIntegral L₁ L₂ 1 (fun x => ∑ j : Fin 3, partialDeriv j.succ θ x ^ 2) t := by
    have h := layerIntegral_mul_laplacian (h := 1) hθ1 hθ H.periodic_temperature
      H.periodic_temperature t
    have wall : ∀ z, z = 0 ∨ z = 1 → planeIntegral L₁ L₂
        (fun x => θ x * partialDeriv 3 θ x) t z = 0 := by
      intro z hz
      rw [planeIntegral_congr (g := fun _ => 0) fun x y => ?_, planeIntegral_const, mul_zero]
      rw [(H.walls (layerPoint t x y z) ht hz).2.1, zero_mul]
    rw [wall 1 (Or.inr rfl), wall 0 (Or.inl rfl), sub_zero, zero_sub] at h
    simp only [← pow_two] at h
    exact h
  rw [eA, eC, mul_zero, zero_add] at key
  refine ((hasDerivAt_layerIntegral_sq (L₁ := L₁) (L₂ := L₂) (h := 1) hθ1 t).const_mul
    (1 / 2 : ℝ)).congr_deriv ?_
  rw [key]
  ring

end IsBoussinesqFlow

end PhysicsMath.FluidDynamics.Convection
