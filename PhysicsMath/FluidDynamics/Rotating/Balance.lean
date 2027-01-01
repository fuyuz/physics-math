module

public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.MeanValue
public import PhysicsMath.FluidDynamics.Ideal.Euler
public import PhysicsMath.FluidDynamics.Rotating.Basic

/-!
# Balance of rotation, pressure and buoyancy

A slow flow of a rotating fluid, with a negligible acceleration relative to the rotating frame,
satisfies `2Ω e₃ × u = −∇φ + b e₃`, where `φ = p/ρ₀` and `b` is the buoyancy. The horizontal part
is the **geostrophic balance**, the vertical part the hydrostatic balance. Taking derivatives gives
the **thermal wind** relation and, without buoyancy, the theorem of **Taylor and Proudman**: the
flow does not change along the axis of rotation.

The nonlinear equations of Boussinesq without rotation, for a layer heated from below, are in
`Convection/Boussinesq.lean`; the time-dependent linear equations with rotation are
`IsLinearBoussinesq` (`InertiaGravityWaves.lean`).

## Physical assumptions
`SolvesEuler` (`Ideal/Euler.lean`) in the rotating frame (see `FrameEuler.lean`) with constant
density and vanishing acceleration `Du/Dt = 0`; this smallness of the acceleration is an input that
describes the flow. The buoyancy `b e₃` is the approximation of **Boussinesq**.

## Main definitions
- `IsRotationBalance Ω u φ b S`: the balance at the events of `S`

## Main results
- `isRotationBalance_of_solvesEuler`
- `IsRotationBalance.velocity_eq`: `u₁ = −∂₂φ/f`, `u₂ = ∂₁φ/f`; the flow follows the isobars
  (`dotProduct_pressureGradient`) with the high pressure on its right for `f > 0`
  (`cross_pressureGradient`), and has no horizontal divergence (`horizontal_div_eq_zero`)
- `IsRotationBalance.thermal_wind`: `f ∂₃u₁ = −∂₂b`, `f ∂₃u₂ = ∂₁b`
- `IsRotationBalance.taylorProudman`: `∂₃u = 0`; `column`: a flow that does not cross one
  horizontal plane has no vertical velocity at all
- `isRotationBalance_streamVelocity`: every flow with a stream function that does not depend on
  the height is such a flow

## Not covered
How the balance is reached and how well it holds (the expansion in a small number of Rossby).

## References
- J. Proudman, *On the motion of solids in a liquid possessing vorticity*, Proc. R. Soc. Lond. A
  **92**, 408 (1916)
- G. I. Taylor, *Experiments on the motion of solid bodies in rotating fluids*, Proc. R. Soc.
  Lond. A **104**, 213 (1923)
-/

@[expose] public section

open Set Filter Function PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
  PhysicsMath.FluidDynamics.Ideal
open scoped Topology

namespace PhysicsMath.FluidDynamics.Rotating

/-- **Balance** `2Ω e₃ × u = −∇φ + b e₃` of a fluid in the rotating frame, at the events of `S`.
`φ` is the pressure divided by the density, `b` the buoyancy. -/
structure IsRotationBalance (Ω : ℝ) (u : VectorField) (φ b : ScalarField) (S : Set Event) :
    Prop where
  contDiff_velocity : ContDiff ℝ 1 u
  contDiff_pressure : ContDiff ℝ 2 φ
  /-- Coriolis force, pressure and buoyancy cancel. -/
  eq : ∀ x ∈ S, ∀ i, coriolis Ω u x i = -partialDeriv i.succ φ x + ![0, 0, b x] i

/-- A solution of Euler's equations in the rotating frame whose acceleration vanishes is in
balance. -/
theorem isRotationBalance_of_solvesEuler {ρ₀ Ω : ℝ} (hρ : ρ₀ ≠ 0) {u : VectorField}
    {p b : ScalarField} (hp : ContDiff ℝ 2 p)
    (h : SolvesEuler (fun _ => ρ₀) u p (fun x => ![0, 0, b x] - coriolis Ω u x))
    (hacc : ∀ x i, materialDeriv u (fun y => u y i) x = 0) :
    IsRotationBalance Ω u (fun x => p x / ρ₀) b univ := by
  refine ⟨h.contDiff_velocity, hp.div_const ρ₀, fun x _ i => ?_⟩
  have e := h.eq x i
  rw [hacc, mul_zero, Pi.sub_apply] at e
  rw [partialDeriv_div_const (hp.differentiable two_ne_zero x)]
  field_simp
  linear_combination e

namespace IsRotationBalance

variable {Ω : ℝ} {u : VectorField} {φ b : ScalarField} {S : Set Event} {x : Event}

theorem horizontal_one (H : IsRotationBalance Ω u φ b S) (hx : x ∈ S) :
    2 * Ω * u x 1 = partialDeriv 1 φ x := by
  have h := H.eq x hx 0
  simp only [coriolis, Matrix.cons_val_zero, Fin.succ_zero_eq_one, add_zero] at h
  linear_combination -h

theorem horizontal_two (H : IsRotationBalance Ω u φ b S) (hx : x ∈ S) :
    2 * Ω * u x 0 = -partialDeriv 2 φ x := by
  have h := H.eq x hx 1
  simp only [coriolis, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.succ_one_eq_two,
    add_zero] at h
  exact h

/-- The hydrostatic balance `∂₃φ = b`. -/
theorem vertical (H : IsRotationBalance Ω u φ b S) (hx : x ∈ S) : partialDeriv 3 φ x = b x := by
  have h := H.eq x hx 2
  have e : (2 : Fin 3).succ = 3 := rfl
  simp only [coriolis, Matrix.cons_val, e] at h
  linear_combination h

/-- **Geostrophic balance**: `u₁ = −∂₂φ/f` and `u₂ = ∂₁φ/f` with `f = 2Ω ≠ 0`. -/
theorem velocity_eq (H : IsRotationBalance Ω u φ b S) (hΩ : Ω ≠ 0) (hx : x ∈ S) :
    u x 0 = -partialDeriv 2 φ x / (2 * Ω) ∧ u x 1 = partialDeriv 1 φ x / (2 * Ω) := by
  constructor
  · rw [← H.horizontal_two hx]
    field_simp
  · rw [← H.horizontal_one hx]
    field_simp

/-- The geostrophic flow follows the isobars. -/
theorem dotProduct_pressureGradient (H : IsRotationBalance Ω u φ b S) (hx : x ∈ S) :
    u x 0 * partialDeriv 1 φ x + u x 1 * partialDeriv 2 φ x = 0 := by
  have h2 : partialDeriv 2 φ x = -(2 * Ω * u x 0) := by rw [H.horizontal_two hx, neg_neg]
  rw [← H.horizontal_one hx, h2]
  ring

/-- The pressure grows to the right of the flow for `f > 0`: the derivative of `φ` in the
direction `(u₂, −u₁)` is `f |u_h|²`. -/
theorem cross_pressureGradient (H : IsRotationBalance Ω u φ b S) (hx : x ∈ S) :
    u x 1 * partialDeriv 1 φ x - u x 0 * partialDeriv 2 φ x
      = 2 * Ω * (u x 0 ^ 2 + u x 1 ^ 2) := by
  have h2 : partialDeriv 2 φ x = -(2 * Ω * u x 0) := by rw [H.horizontal_two hx, neg_neg]
  rw [← H.horizontal_one hx, h2]
  ring

private theorem partialDeriv_eq_of_eqOn {f g : ScalarField} (hS : IsOpen S) (h : EqOn f g S)
    (hx : x ∈ S) (κ : Fin 4) : partialDeriv κ f x = partialDeriv κ g x := by
  simp only [partialDeriv, (h.eventuallyEq_of_mem (hS.mem_nhds hx)).fderiv_eq]

private theorem const_mul_partialDeriv_velocity (H : IsRotationBalance Ω u φ b S)
    (hS : IsOpen S) (hx : x ∈ S) (κ : Fin 4) :
    2 * Ω * partialDeriv κ (fun y => u y 1) x = partialDeriv κ (partialDeriv 1 φ) x
      ∧ 2 * Ω * partialDeriv κ (fun y => u y 0) x = -partialDeriv κ (partialDeriv 2 φ) x := by
  have d : ∀ i, DifferentiableAt ℝ (fun y => u y i) x := fun i =>
    (contDiff_pi.1 H.contDiff_velocity i).differentiable one_ne_zero x
  constructor
  · rw [← partialDeriv_const_mul _ (d 1)]
    exact partialDeriv_eq_of_eqOn hS (fun y hy => H.horizontal_one hy) hx κ
  · rw [← partialDeriv_const_mul _ (d 0), ← partialDeriv_neg]
    exact partialDeriv_eq_of_eqOn hS (fun y hy => H.horizontal_two hy) hx κ

/-- The geostrophic flow has no horizontal divergence. -/
theorem horizontal_div_eq_zero (H : IsRotationBalance Ω u φ b S) (hΩ : Ω ≠ 0) (hS : IsOpen S)
    (hx : x ∈ S) :
    partialDeriv 1 (fun y => u y 0) x + partialDeriv 2 (fun y => u y 1) x = 0 := by
  have h1 := (H.const_mul_partialDeriv_velocity hS hx 1).2
  have h2 := (H.const_mul_partialDeriv_velocity hS hx 2).1
  rw [partialDeriv_comm H.contDiff_pressure 1 2] at h1
  have h : 2 * Ω * (partialDeriv 1 (fun y => u y 0) x + partialDeriv 2 (fun y => u y 1) x)
      = 0 := by
    linear_combination h1 + h2
  exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero two_ne_zero hΩ)

/-- **Thermal wind**: `f ∂₃u₁ = −∂₂b` and `f ∂₃u₂ = ∂₁b`. A buoyancy (or temperature) that falls
towards `+x₂`, the pole, gives a wind towards `+x₁`, the east, that grows with the height. -/
theorem thermal_wind (H : IsRotationBalance Ω u φ b S) (hS : IsOpen S) (hx : x ∈ S) :
    2 * Ω * partialDeriv 3 (fun y => u y 0) x = -partialDeriv 2 b x
      ∧ 2 * Ω * partialDeriv 3 (fun y => u y 1) x = partialDeriv 1 b x := by
  have hb : ∀ κ : Fin 4, partialDeriv κ (partialDeriv 3 φ) x = partialDeriv κ b x :=
    fun κ => partialDeriv_eq_of_eqOn hS (fun y hy => H.vertical hy) hx κ
  constructor
  · rw [(H.const_mul_partialDeriv_velocity hS hx 3).2,
      partialDeriv_comm H.contDiff_pressure 3 2, hb]
  · rw [(H.const_mul_partialDeriv_velocity hS hx 3).1,
      partialDeriv_comm H.contDiff_pressure 3 1, hb]

/-- **The theorem of Taylor and Proudman**: without buoyancy, a balanced flow without divergence
does not change along the axis of rotation. -/
theorem taylorProudman (H : IsRotationBalance Ω u φ 0 S) (hΩ : Ω ≠ 0) (hS : IsOpen S)
    (hdiv : ∀ y ∈ S, spatialDiv u y = 0) (hx : x ∈ S) (i : Fin 3) :
    partialDeriv 3 (fun y => u y i) x = 0 := by
  have hf : 2 * Ω ≠ 0 := mul_ne_zero two_ne_zero hΩ
  have hz : ∀ κ : Fin 4, partialDeriv κ (0 : ScalarField) x = 0 := fun κ =>
    partialDeriv_const κ 0 x
  have h := H.thermal_wind hS hx
  rw [hz, hz, neg_zero] at h
  have h0 : partialDeriv 3 (fun y => u y 0) x = 0 := (mul_eq_zero.1 h.1).resolve_left hf
  have h1 : partialDeriv 3 (fun y => u y 1) x = 0 := (mul_eq_zero.1 h.2).resolve_left hf
  have h2 : partialDeriv 3 (fun y => u y 2) x = 0 := by
    have e := hdiv x hx
    simp only [spatialDiv, Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at e
    have e3 : (2 : Fin 3).succ = 3 := rfl
    rw [e3, H.horizontal_div_eq_zero hΩ hS hx, zero_add] at e
    exact e
  fin_cases i
  exacts [h0, h1, h2]

/-- **Columns**: in a layer `a < x₃ < b` (and on its two faces), the velocity of a balanced flow
without buoyancy and divergence is the same at all heights. -/
theorem velocity_update {a c : ℝ} (hac : a < c)
    (H : IsRotationBalance Ω u φ 0 {y | y 3 ∈ Ioo a c}) (hΩ : Ω ≠ 0)
    (hdiv : ∀ y : Event, y 3 ∈ Ioo a c → spatialDiv u y = 0) (hx : x 3 ∈ Icc a c) {z : ℝ}
    (hz : z ∈ Icc a c) : u (update x 3 z) = u x := by
  have hS : IsOpen {y : Event | y 3 ∈ Ioo a c} := isOpen_Ioo.preimage (continuous_apply 3)
  funext i
  have hu : ContDiff ℝ 1 fun y => u y i := contDiff_pi.1 H.contDiff_velocity i
  set g : ℝ → ℝ := fun s => u (update x 3 s) i with hg
  have hd : ∀ s ∈ Ioo a c, HasDerivAt g 0 s := by
    intro s hs
    have hmem : update x 3 s ∈ {y : Event | y 3 ∈ Ioo a c} := by simpa using hs
    have h0 := H.taylorProudman hΩ hS hdiv hmem i
    have h := (hu.differentiable one_ne_zero (update x 3 s)).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_update x 3 s)
    exact h.congr_deriv h0
  have cg : Continuous g := hu.continuous.comp (continuous_const.update 3 continuous_id)
  obtain ⟨d, hd'⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt) (fun s hs => (hd s hs).deriv)
  have hcl : EqOn g (fun _ => d) (Icc a c) := by
    rw [← closure_Ioo hac.ne]
    exact EqOn.closure hd' cg continuous_const
  have h := (hcl hz).trans (hcl hx).symm
  simpa only [hg, update_eq_self] using h

/-- A balanced flow without buoyancy and divergence in a layer that does not cross one horizontal
plane, such as a flat bottom `x₃ = z₀`, has no vertical velocity anywhere in the layer. -/
theorem column {a c z₀ : ℝ} (hac : a < c)
    (H : IsRotationBalance Ω u φ 0 {y | y 3 ∈ Ioo a c}) (hΩ : Ω ≠ 0)
    (hdiv : ∀ y : Event, y 3 ∈ Ioo a c → spatialDiv u y = 0) (hz₀ : z₀ ∈ Icc a c)
    (hwall : ∀ y : Event, y 3 = z₀ → u y 2 = 0) (hx : x 3 ∈ Icc a c) : u x 2 = 0 := by
  rw [← H.velocity_update hac hΩ hdiv hx hz₀]
  exact hwall _ (update_self ..)

end IsRotationBalance

/-- **The converse of Taylor and Proudman**: a horizontal flow with a stream function `ψ` that
does not depend on the height is balanced, with the pressure `f ψ`. -/
theorem isRotationBalance_streamVelocity (Ω : ℝ) {ψ : ScalarField} (hψ : ContDiff ℝ 2 ψ)
    (h3 : ∀ x, partialDeriv 3 ψ x = 0) :
    IsRotationBalance Ω (streamVelocity ψ) (fun x => 2 * Ω * ψ x) 0 univ := by
  refine ⟨contDiff_streamVelocity (n := 1) hψ, contDiff_const.mul hψ, fun x _ i => ?_⟩
  rw [partialDeriv_const_mul _ (hψ.differentiable two_ne_zero x)]
  have e : (2 : Fin 3).succ = 3 := rfl
  fin_cases i <;> simp [coriolis, streamVelocity, e, h3]

end PhysicsMath.FluidDynamics.Rotating
