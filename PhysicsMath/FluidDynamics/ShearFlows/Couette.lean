module

public import PhysicsMath.FluidDynamics.Layers.Flow
public import PhysicsMath.FluidDynamics.Viscous.Energy
public import PhysicsMath.Mathematics.LayerColumns

/-!
# Flow between two plates that move relative to each other

The lower plate `x₃ = 0` is at rest and the upper plate `x₃ = h` moves with the velocity
`U e₁`, `U > 0`; there is no body force, and the pressure is periodic. The setting, the smoothness
of the fields and what is assumed about existence are those of `Layers/Flow.lean`.

## Physical assumptions
Those of `IsLayerFlow`. The velocities of the plates and no slip are inputs.

## Main definitions
- `IsCouetteFlow`
- `dissipationRate`: the dissipation per mass, the mean over the cell
- `plateForce`: the force in the direction `x₁` that the upper plate exerts on the fluid

## Main results
- `IsCouetteFlow.integral_dissipation`: the dissipation `∫ dissipation lam mu (∇v)` is
  `mu ∫ |∇v|²`
- `IsCouetteFlow.energy_balance`: `d/dt ½ρ₀∫|v|² = U · (force of the plate) − dissipation`
- `IsCouetteFlow.le_integral_gradSq`: `∫ |∇v|² ≥ U² L₁L₂/h`: no flow dissipates less than the
  laminar flow `v = U x₃/h e₁`

## References
- O. Reynolds, *On the dynamical theory of incompressible viscous fluids and the determination of
  the criterion*, Philos. Trans. R. Soc. A **186**, 123 (1895)
-/

@[expose] public section

open MeasureTheory Set PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
  PhysicsMath.FluidDynamics.Viscous PhysicsMath.FluidDynamics.Layers

namespace PhysicsMath.FluidDynamics.ShearFlows

/-- A flow between the plate `x₃ = 0` at rest and the plate `x₃ = h` that moves with the velocity
`U e₁`, at the times of the set `S`. -/
structure IsCouetteFlow (lam mu ρ₀ h L₁ L₂ U : ℝ) (S : Set ℝ) (v : VectorField)
    (p : ScalarField) : Prop extends IsLayerFlow lam mu ρ₀ h L₁ L₂ S v p 0 where
  speed_pos : 0 < U
  /-- No slip at the plate at rest. -/
  lower : NoSlip S v 0 0
  /-- No slip at the moving plate. -/
  upper : NoSlip S v h ![U, 0, 0]

/-- The dissipation per mass: the integral of the dissipation over the cell divided by the mass
`ρ₀ h L₁ L₂` of the fluid in the cell. -/
noncomputable def dissipationRate (lam mu ρ₀ h L₁ L₂ : ℝ) (v : VectorField) (t : ℝ) : ℝ :=
  layerIntegral L₁ L₂ h (fun x => dissipation lam mu (gradient v x)) t / (ρ₀ * h * L₁ * L₂)

/-- The force in the direction `x₁` that the plate above the height `h` exerts on the fluid: the
integral of the stress `σ₁₃` over the cross-section. -/
noncomputable def plateForce (lam mu h L₁ L₂ : ℝ) (p : ScalarField) (v : VectorField) (t : ℝ) :
    ℝ :=
  planeIntegral L₁ L₂ (fun x => newtonianStress lam mu p v x 0 2) t h

namespace IsCouetteFlow

variable {lam mu ρ₀ h L₁ L₂ U : ℝ} {S T : Set ℝ} {v : VectorField} {p : ScalarField}

theorem mono (H : IsCouetteFlow lam mu ρ₀ h L₁ L₂ U S v p) (hTS : T ⊆ S) :
    IsCouetteFlow lam mu ρ₀ h L₁ L₂ U T v p :=
  { H.toIsLayerFlow.mono hTS with
    speed_pos := H.speed_pos
    lower := fun x hx => H.lower x (hTS hx)
    upper := fun x hx => H.upper x (hTS hx) }

theorem normal_lower (H : IsCouetteFlow lam mu ρ₀ h L₁ L₂ U S v p) {t : ℝ} (ht : t ∈ S)
    (x y : ℝ) : v (layerPoint t x y 0) 2 = 0 := by
  rw [H.lower.layerPoint ht]
  rfl

theorem normal_upper (H : IsCouetteFlow lam mu ρ₀ h L₁ L₂ U S v p) {t : ℝ} (ht : t ∈ S)
    (x y : ℝ) : v (layerPoint t x y h) 2 = 0 := by
  rw [H.upper.layerPoint ht]
  rfl

/-- The derivatives of `v₃` along a plate vanish. -/
private theorem partialDeriv_normal (H : IsCouetteFlow lam mu ρ₀ h L₁ L₂ U S v p) {t : ℝ}
    (ht : t ∈ S) {z : ℝ} (hz : z = 0 ∨ z = h) (x y : ℝ) :
    partialDeriv 1 (fun w => v w 2) (layerPoint t x y z) = 0
      ∧ partialDeriv 2 (fun w => v w 2) (layerPoint t x y z) = 0 := by
  have hd : Differentiable ℝ fun w => v w 2 :=
    (contDiff_pi.1 H.contDiff_velocity 2).differentiable two_ne_zero
  have h0 : ∀ x y, v (layerPoint t x y z) 2 = 0 := by
    rcases hz with rfl | rfl
    · exact H.normal_lower ht
    · exact H.normal_upper ht
  constructor
  · have h1 := hasDerivAt_comp_one hd t x y z
    simp only [h0] at h1
    exact h1.unique (hasDerivAt_const x 0)
  · have h1 := hasDerivAt_comp_two hd t x y z
    simp only [h0] at h1
    exact h1.unique (hasDerivAt_const y 0)

/-- **The dissipation** of a flow between the plates is `mu ∫ |∇v|²`. -/
theorem integral_dissipation (H : IsCouetteFlow lam mu ρ₀ h L₁ L₂ U S v p) {t : ℝ} (ht : t ∈ S) :
    layerIntegral L₁ L₂ h (fun x => dissipation lam mu (gradient v x)) t
      = mu * layerIntegral L₁ L₂ h (gradSq v) t := by
  have hv := H.contDiff_velocity
  have hv1 : ContDiff ℝ 1 v := hv.of_le one_le_two
  have hd : ∀ (κ : Fin 4) (j : Fin 3), Continuous (partialDeriv κ fun y => v y j) :=
    fun _ j => continuous_partialDeriv (contDiff_pi.1 hv1 j)
  set X : ScalarField := fun x => ∑ i : Fin 3, ∑ j : Fin 3,
    partialDeriv j.succ (fun y => v y i) x * partialDeriv i.succ (fun y => v y j) x with hX
  have cX : Continuous X := continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => (hd _ _).mul (hd _ _)
  have cg := continuous_gradSq hv1
  have key : layerIntegral L₁ L₂ h (fun x => dissipation lam mu (gradient v x)) t
      = layerIntegral L₁ L₂ h (fun x => mu * gradSq v x + mu * X x) t := by
    refine layerIntegral_congr H.height_pos.le fun x y z hz => ?_
    have h0 := H.div_eq_zero ht x y z hz
    rw [dissipation_eq, trace_gradient, h0]
    simp only [hX, gradSq, gradient, Matrix.of_apply, Fin.sum_univ_three]
    ring
  have c1 : Continuous fun x => mu * gradSq v x := continuous_const.mul cg
  have c2 : Continuous fun x => mu * X x := continuous_const.mul cX
  have wall : ∀ z, z = 0 ∨ z = h → planeIntegral L₁ L₂
      (fun x => ∑ i : Fin 3, v x i * partialDeriv i.succ (fun y => v y 2) x) t z = 0 := by
    intro z hz
    have e0 : (0 : Fin 3).succ = 1 := rfl
    rw [planeIntegral_congr (g := fun _ => 0) fun x y => ?_, planeIntegral_const, mul_zero]
    have h1 := (H.partialDeriv_normal ht hz x y).1
    have hv1' : v (layerPoint t x y z) 1 = 0 ∧ v (layerPoint t x y z) 2 = 0 := by
      rcases hz with rfl | rfl
      · rw [H.lower.layerPoint ht]
        exact ⟨rfl, rfl⟩
      · rw [H.upper.layerPoint ht]
        exact ⟨rfl, rfl⟩
    rw [Fin.sum_univ_three, e0, h1, hv1'.1, hv1'.2]
    ring
  have hX0 : layerIntegral L₁ L₂ h X t = 0 := by
    rw [hX, layerIntegral_cross_gradient H.height_pos hv H.periodic_velocity (H.div_eq_zero ht),
      wall h (Or.inr rfl), wall 0 (Or.inl rfl), sub_self]
  rw [key, layerIntegral_add c1 c2, layerIntegral_const_mul, layerIntegral_const_mul, hX0,
    mul_zero, add_zero]

theorem plateForce_eq (H : IsCouetteFlow lam mu ρ₀ h L₁ L₂ U S v p) {t : ℝ} (ht : t ∈ S) :
    plateForce lam mu h L₁ L₂ p v t
      = mu * planeIntegral L₁ L₂ (partialDeriv 3 fun y => v y 0) t h := by
  unfold plateForce
  rw [← planeIntegral_const_mul]
  refine planeIntegral_congr fun x y => ?_
  have h1 := (H.partialDeriv_normal ht (Or.inr rfl) x y).1
  have e : (2 : Fin 3).succ = 3 := rfl
  have e0 : (0 : Fin 3).succ = 1 := rfl
  rw [congrFun (newtonianStress_apply 0 2) (layerPoint t x y h),
    ite_eq_right (by decide : (0 : Fin 3) ≠ 2), e, e0, h1, zero_add, add_zero]

/-- The energy balance in terms of `|∇v|²` and the derivative at the moving plate. -/
theorem hasDerivAt_energy (H : IsCouetteFlow lam mu ρ₀ h L₁ L₂ U S v p) {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s => ρ₀ / 2 * layerIntegral L₁ L₂ h (fun x => ∑ i : Fin 3, v x i ^ 2) s)
      (mu * U * planeIntegral L₁ L₂ (partialDeriv 3 fun y => v y 0) t h
        - mu * layerIntegral L₁ L₂ h (gradSq v) t) t := by
  have key := H.toIsLayerFlow.energy_balance (b := 0) continuous_zero ht (H.normal_lower ht)
    (H.normal_upper ht)
  have z0 : planeIntegral L₁ L₂
      (fun x => ∑ i : Fin 3, v x i * partialDeriv 3 (fun y => v y i) x) t 0 = 0 := by
    rw [planeIntegral_congr (g := fun _ => 0) fun x y => ?_, planeIntegral_const, mul_zero]
    simp [H.lower.layerPoint ht]
  have zh : planeIntegral L₁ L₂
      (fun x => ∑ i : Fin 3, v x i * partialDeriv 3 (fun y => v y i) x) t h
        = U * planeIntegral L₁ L₂ (partialDeriv 3 fun y => v y 0) t h := by
    rw [← planeIntegral_const_mul]
    refine planeIntegral_congr fun x y => ?_
    rw [Fin.sum_univ_three, H.upper.layerPoint ht]
    simp
  have zb : layerIntegral L₁ L₂ h (fun x => ∑ i : Fin 3, (0 : VectorField) x i * v x i) t = 0 := by
    simp [layerIntegral, planeIntegral]
  rw [z0, zh, zb, sub_zero, mul_zero, add_zero, ← mul_assoc] at key
  exact key

/-- **Balance of energy**: the kinetic energy changes by the power of the moving plate minus the
dissipation. -/
theorem energy_balance (H : IsCouetteFlow lam mu ρ₀ h L₁ L₂ U S v p) {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s => ρ₀ / 2 * layerIntegral L₁ L₂ h (fun x => ∑ i : Fin 3, v x i ^ 2) s)
      (U * plateForce lam mu h L₁ L₂ p v t
        - layerIntegral L₁ L₂ h (fun x => dissipation lam mu (gradient v x)) t) t :=
  (H.hasDerivAt_energy ht).congr_deriv (by
    rw [H.plateForce_eq ht, H.integral_dissipation ht]
    ring)

/-- **The laminar flow dissipates least**: `∫ |∇v|² ≥ U² L₁L₂/h` for every flow between the
plates. -/
theorem le_integral_gradSq (H : IsCouetteFlow lam mu ρ₀ h L₁ L₂ U S v p) {t : ℝ} (ht : t ∈ S) :
    U ^ 2 * L₁ * L₂ / h ≤ layerIntegral L₁ L₂ h (gradSq v) t := by
  have hh := H.height_pos
  have hv1 : ContDiff ℝ 1 v := H.contDiff_velocity.of_le one_le_two
  have hf : ContDiff ℝ 1 fun w => v w 0 := contDiff_pi.1 hv1 0
  have hd : Continuous (partialDeriv 3 fun w => v w 0) := continuous_partialDeriv hf
  have cg := continuous_gradSq hv1
  have le : layerIntegral L₁ L₂ h (fun _ => (U / h) ^ 2) t
      ≤ layerIntegral L₁ L₂ h (fun x => partialDeriv 3 (fun w => v w 0) x ^ 2) t := by
    have c1 : Continuous fun _ : Event => (U / h) ^ 2 := continuous_const
    have c2 : Continuous fun x => partialDeriv 3 (fun w => v w 0) x ^ 2 := hd.pow 2
    unfold layerIntegral
    rw [integral_planeIntegral_eq_column c1, integral_planeIntegral_eq_column c2]
    refine intervalIntegral.integral_mono_on H.period_one_pos.le intervalIntegrable_const
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x y => ∫ z in (0 : ℝ)..h,
          partialDeriv 3 (fun w => v w 0) (layerPoint t x y z) ^ 2) ?_ _ _).intervalIntegrable _ _)
      fun x _ => intervalIntegral.integral_mono_on H.period_two_pos.le intervalIntegrable_const
        ?_ fun y _ => ?_
    · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (q : ℝ × ℝ) z => partialDeriv 3 (fun w => v w 0) (layerPoint t q.1 q.2 z) ^ 2)
        (c2.comp (continuous_layerPoint (by fun_prop) (by fun_prop) (by fun_prop)
          (by fun_prop))) _ _
    · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun y z => partialDeriv 3 (fun w => v w 0) (layerPoint t x y z) ^ 2)
        (c2.comp (continuous_layerPoint (by fun_prop) (by fun_prop) (by fun_prop)
          (by fun_prop))) _ _).intervalIntegrable _ _
    · have hftc : ∫ z in (0 : ℝ)..h, partialDeriv 3 (fun w => v w 0) (layerPoint t x y z) = U := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun z _ => hasDerivAt_comp_three (hf.differentiable one_ne_zero) t x y z)
          ((continuous_column hd t x y).intervalIntegrable _ _)]
        rw [H.upper.layerPoint ht, H.lower.layerPoint ht]
        simp
      have cs := sq_intervalIntegral_le (continuous_column hd t x y) hh.le
      rw [hftc, sub_zero] at cs
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, div_pow, pow_two h,
        ← div_div, mul_div_cancel₀ _ hh.ne', div_le_iff₀ hh, mul_comm _ h]
      exact cs
  have e : layerIntegral L₁ L₂ h (fun _ => (U / h) ^ 2) t = U ^ 2 * L₁ * L₂ / h := by
    simp only [layerIntegral, planeIntegral_const, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
    field_simp
  rw [← e]
  refine le.trans (layerIntegral_mono H.period_one_pos.le H.period_two_pos.le hh.le
    (hd.pow 2) cg fun x y z _ => ?_)
  have e3 : (2 : Fin 3).succ = 3 := rfl
  unfold gradSq
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
    (Finset.mem_univ (0 : Fin 3)))
  exact Finset.single_le_sum (f := fun j : Fin 3 => partialDeriv j.succ (fun w => v w 0)
    (layerPoint t x y z) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ (2 : Fin 3))

end IsCouetteFlow

end PhysicsMath.FluidDynamics.ShearFlows
