module

public import PhysicsMath.FluidDynamics.Convection.Boussinesq
public import PhysicsMath.FluidDynamics.Convection.Inequality
public import PhysicsMath.FluidDynamics.Layers.Flow
public import PhysicsMath.Mathematics.DecayBound

/-!
# Below Rayleigh's threshold every motion dies out

For `0 ≤ Ra < 27π⁴/4`, every solution of the nonlinear equations of Boussinesq — of any size, in
three dimensions, for every Prandtl number — loses its energy
`E = ½ (∫|u|²/Pr + Ra ∫θ²)`: `dE/dt ≤ −(1 − √(Ra/Ra_c)) (∫|∇u|² + Ra ∫|∇θ|²)`.

Hence `E` does not increase and the dissipation is integrable in time. Between rigid walls, and
between free walls if the horizontal momentum vanishes at the start, `E` decays exponentially with
an explicit rate. (The horizontal momentum is conserved between free walls, and a uniform motion
does not decay.)

For free walls, `exists_growing_mode_iff_critical` of
`StatisticalMechanics/SelfOrganization/Patterns/Convection.lean` gives a growing solution of the
linearized equations in two dimensions for every `Ra > 27π⁴/4` at a suitable period: the
thresholds of linear instability and of nonlinear stability agree. For rigid walls the threshold
of linear instability is near `1708` (a numerical value, not covered here), so for them the
statement here is one-sided.

## Physical assumptions
The equations and boundary conditions of `Boussinesq.lean`.

## Main results
- `IsBoussinesqFlow.exists_hasDerivAt_energy_le`
- `IsBoussinesqFlow.energy_le`, `integral_dissipation_le`
- `IsBoussinesqFlow.energy_le_exp_of_rigid`, `energy_le_exp_of_free`

## References
- D. D. Joseph, *On the stability of the Boussinesq equations*, Arch. Ration. Mech. Anal. **20**,
  59 (1965)
- J. Serrin, *On the stability of viscous fluid motions*, Arch. Ration. Mech. Anal. **3**, 1 (1959)
-/

@[expose] public section

open MeasureTheory Set Real intervalIntegral PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open PhysicsMath.FluidDynamics.Layers

namespace PhysicsMath.FluidDynamics.Convection

/-- The dissipation `∫|∇u|² + Ra ∫|∇θ|²`. -/
noncomputable def convectionDissipation (Ra L₁ L₂ : ℝ) (u : VectorField) (θ : ScalarField)
    (t : ℝ) : ℝ :=
  layerIntegral L₁ L₂ 1 (gradSq u) t
    + Ra * layerIntegral L₁ L₂ 1 (fun x => ∑ j : Fin 3, partialDeriv j.succ θ x ^ 2) t

namespace IsBoussinesqFlow

variable {Pr Ra L₁ L₂ T t : ℝ} {S : Set ℝ} {u : VectorField} {θ p : ScalarField}

private theorem ratio_lt_one (hRc : Ra < 27 * π ^ 4 / 4) : √(Ra / (27 * π ^ 4 / 4)) < 1 := by
  have hπ := pi_pos
  rw [sqrt_lt' one_pos, one_pow, div_lt_one (by positivity)]
  exact hRc

private theorem dissipation_nonneg (H : IsBoussinesqFlow Pr Ra L₁ L₂ S u θ p) (hRa : 0 ≤ Ra)
    (t : ℝ) : 0 ≤ convectionDissipation Ra L₁ L₂ u θ t :=
  add_nonneg
    (layerIntegral_nonneg H.period_one_pos.le H.period_two_pos.le zero_le_one (gradSq_nonneg u))
    (mul_nonneg hRa (layerIntegral_nonneg H.period_one_pos.le H.period_two_pos.le zero_le_one
      fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- **The energy inequality**: `dE/dt ≤ −(1 − √(Ra/Ra_c)) (∫|∇u|² + Ra ∫|∇θ|²)` with
`Ra_c = 27π⁴/4`. -/
theorem exists_hasDerivAt_energy_le (H : IsBoussinesqFlow Pr Ra L₁ L₂ S u θ p) (hRa : 0 ≤ Ra)
    (ht : t ∈ S) :
    ∃ E', HasDerivAt (convectionEnergy Pr Ra L₁ L₂ u θ) E' t
      ∧ E' ≤ -(1 - √(Ra / (27 * π ^ 4 / 4))) * convectionDissipation Ra L₁ L₂ u θ t := by
  have hv := (H.hasDerivAt_velocity_sq ht).add ((H.hasDerivAt_temperature_sq ht).const_mul Ra)
  refine ⟨_, hv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_), ?_⟩
  · simp only [convectionEnergy, Pi.add_apply]
    ring
  have hθ := H.contDiff_temperature
  set φ : ScalarField := fun x => √Ra * θ x with hφ
  have dφ : ∀ (κ : Fin 4) (x : Event), partialDeriv κ φ x = √Ra * partialDeriv κ θ x := by
    intro κ x
    unfold partialDeriv
    rw [hφ, fderiv_const_mul (hθ.differentiable two_ne_zero x), _root_.smul_apply, smul_eq_mul]
  have key := two_mul_layerIntegral_le (t := t) H.period_one_pos H.period_two_pos
    H.contDiff_velocity (contDiff_const.mul hθ : ContDiff ℝ 2 φ) H.periodic_velocity
    (H.periodic_temperature.comp fun a => √Ra * a) (H.div_eq_zero ht) (H.normal_lower ht)
    (H.normal_upper ht) (fun x y => by simp [H.temperature_lower ht])
    (fun x y => by simp [H.temperature_upper ht])
  have e1 : (fun x => u x 2 * φ x) = fun x => √Ra * (u x 2 * θ x) := by
    funext x
    rw [hφ]
    ring
  have e2 : (fun x => ∑ j : Fin 3, partialDeriv j.succ φ x ^ 2)
      = fun x => Ra * ∑ j : Fin 3, partialDeriv j.succ θ x ^ 2 := by
    funext x
    simp only [dφ, mul_pow, sq_sqrt hRa, Finset.mul_sum]
  rw [e1, e2, layerIntegral_const_mul, layerIntegral_const_mul] at key
  have hr : √Ra * (√(27 * π ^ 4 / 4))⁻¹ = √(Ra / (27 * π ^ 4 / 4)) := 
    ((sqrt_div hRa _).trans (div_eq_mul_inv _ _)).symm
  have h := mul_le_mul_of_nonneg_left key (sqrt_nonneg Ra)
  rw [← mul_assoc (√Ra) (√(27 * π ^ 4 / 4))⁻¹, hr, mul_left_comm, ← mul_assoc (√Ra) (√Ra),
    mul_self_sqrt hRa] at h
  unfold convectionDissipation
  linear_combination h

/-- Below the threshold the energy does not increase. -/
theorem energy_le (H : IsBoussinesqFlow Pr Ra L₁ L₂ (Icc 0 T) u θ p) (hRa : 0 ≤ Ra)
    (hRc : Ra < 27 * π ^ 4 / 4) (ht : t ∈ Icc 0 T) :
    convectionEnergy Pr Ra L₁ L₂ u θ t ≤ convectionEnergy Pr Ra L₁ L₂ u θ 0 := by
  choose! E' hE using fun s (hs : s ∈ Icc 0 T) => H.exists_hasDerivAt_energy_le hRa hs
  have h := le_mul_exp_neg_of_hasDerivAt (c := 0) (fun s hs => (hE s hs).1)
    (fun s hs => by
      rw [neg_zero, zero_mul]
      refine (hE s hs).2.trans ?_
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [ratio_lt_one hRc])
        (H.dissipation_nonneg hRa s)) ht
  rwa [neg_zero, zero_mul, exp_zero, mul_one] at h

private theorem continuous_dissipation (H : IsBoussinesqFlow Pr Ra L₁ L₂ S u θ p) :
    Continuous (convectionDissipation Ra L₁ L₂ u θ) :=
  (continuous_layerIntegral (continuous_gradSq (H.contDiff_velocity.of_le one_le_two))).add
    (continuous_const.mul (continuous_layerIntegral (continuous_finsetSum _ fun _ _ =>
      (continuous_partialDeriv (H.contDiff_temperature.of_le one_le_two)).pow 2)))

/-- Below the threshold the dissipation is integrable:
`(1 − √(Ra/Ra_c)) ∫₀ᵀ (∫|∇u|² + Ra ∫|∇θ|²) ≤ E(0)`. -/
theorem integral_dissipation_le (H : IsBoussinesqFlow Pr Ra L₁ L₂ (Icc 0 T) u θ p) (hRa : 0 ≤ Ra)
    (hT : 0 ≤ T) :
    (1 - √(Ra / (27 * π ^ 4 / 4))) * (∫ t in (0 : ℝ)..T, convectionDissipation Ra L₁ L₂ u θ t)
      ≤ convectionEnergy Pr Ra L₁ L₂ u θ 0 := by
  set c := 1 - √(Ra / (27 * π ^ 4 / 4)) with hc
  choose! E' hE using fun s (hs : s ∈ Icc 0 T) => H.exists_hasDerivAt_energy_le hRa hs
  have cD := H.continuous_dissipation
  have hF : ∀ s ∈ Icc 0 T, HasDerivAt
      (fun s => convectionEnergy Pr Ra L₁ L₂ u θ s
        + c * ∫ r in (0 : ℝ)..s, convectionDissipation Ra L₁ L₂ u θ r)
      (E' s + c * convectionDissipation Ra L₁ L₂ u θ s) s := fun s hs =>
    (hE s hs).1.add ((cD.integral_hasStrictDerivAt 0 s).hasDerivAt.const_mul c)
  have anti := le_mul_exp_neg_of_hasDerivAt (c := 0) hF (fun s hs => by
    rw [neg_zero, zero_mul]
    have := (hE s hs).2
    rw [← hc] at this
    linear_combination this) (right_mem_Icc.2 hT)
  rw [neg_zero, zero_mul, exp_zero, mul_one, intervalIntegral.integral_same, mul_zero,
    add_zero] at anti
  have E0 : 0 ≤ convectionEnergy Pr Ra L₁ L₂ u θ T := by
    have h1 : 0 ≤ layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) T :=
      layerIntegral_nonneg H.period_one_pos.le H.period_two_pos.le zero_le_one fun _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ layerIntegral L₁ L₂ 1 (fun x => θ x ^ 2) T :=
      layerIntegral_nonneg H.period_one_pos.le H.period_two_pos.le zero_le_one
        fun _ => sq_nonneg _
    exact mul_nonneg (by norm_num)
      (add_nonneg (div_nonneg h1 H.prandtl_pos.le) (mul_nonneg hRa h2))
  linarith

/-- The temperature obeys `π² ∫θ² ≤ ∫|∇θ|²`, and so does each velocity component that vanishes
at both walls. -/
private theorem pi_sq_le (H : IsBoussinesqFlow Pr Ra L₁ L₂ S u θ p) {F : ScalarField}
    (hF : ContDiff ℝ 1 F) (h0 : ∀ x y, F (layerPoint t x y 0) = 0)
    (h1 : ∀ x y, F (layerPoint t x y 1) = 0) :
    π ^ 2 * layerIntegral L₁ L₂ 1 (fun x => F x ^ 2) t
      ≤ layerIntegral L₁ L₂ 1 (fun x => ∑ j : Fin 3, partialDeriv j.succ F x ^ 2) t := by
  have h := wirtinger_layer (h := 1) H.period_one_pos.le H.period_two_pos.le one_pos hF h0 h1
  rw [div_one] at h
  refine h.trans (layerIntegral_mono H.period_one_pos.le H.period_two_pos.le zero_le_one
    ((continuous_partialDeriv hF).pow 2)
    (continuous_finsetSum _ fun _ _ => (continuous_partialDeriv hF).pow 2) fun x y z _ => ?_)
  exact Finset.single_le_sum
    (f := fun j : Fin 3 => partialDeriv j.succ F (layerPoint t x y z) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ 2)

/-- The velocity and its gradient, component by component. -/
private theorem integral_velocity_sq (H : IsBoussinesqFlow Pr Ra L₁ L₂ S u θ p) (t : ℝ) :
    layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) t
        = ∑ i : Fin 3, layerIntegral L₁ L₂ 1 (fun x => u x i ^ 2) t
      ∧ layerIntegral L₁ L₂ 1 (gradSq u) t = ∑ i : Fin 3, layerIntegral L₁ L₂ 1
        (fun x => ∑ j : Fin 3, partialDeriv j.succ (fun y => u y i) x ^ 2) t := by
  have hu := contDiff_pi.1 (H.contDiff_velocity.of_le one_le_two)
  exact ⟨layerIntegral_sum _ fun i _ => (hu i).continuous.pow 2,
    layerIntegral_sum _ fun i _ => continuous_finsetSum _ fun _ _ =>
      (continuous_partialDeriv (hu i)).pow 2⟩

/-- Exponential decay from a Poincaré inequality `m (∫|u|²/Pr + Ra ∫θ²) ≤` dissipation. -/
private theorem energy_le_exp (H : IsBoussinesqFlow Pr Ra L₁ L₂ (Icc 0 T) u θ p) (hRa : 0 ≤ Ra)
    (hRc : Ra < 27 * π ^ 4 / 4) {m : ℝ}
    (poincare : ∀ s ∈ Icc 0 T, m * (2 * convectionEnergy Pr Ra L₁ L₂ u θ s)
      ≤ convectionDissipation Ra L₁ L₂ u θ s) (ht : t ∈ Icc 0 T) :
    convectionEnergy Pr Ra L₁ L₂ u θ t ≤ convectionEnergy Pr Ra L₁ L₂ u θ 0
      * exp (-(2 * (1 - √(Ra / (27 * π ^ 4 / 4))) * m) * t) := by
  choose! E' hE using fun s (hs : s ∈ Icc 0 T) => H.exists_hasDerivAt_energy_le hRa hs
  refine le_mul_exp_neg_of_hasDerivAt (fun s hs => (hE s hs).1) (fun s hs => ?_) ht
  have h := mul_le_mul_of_nonneg_left (poincare s hs)
    (show 0 ≤ 1 - √(Ra / (27 * π ^ 4 / 4)) by linarith [ratio_lt_one hRc])
  linear_combination (hE s hs).2 + h

/-- **Exponential decay between rigid walls** below the threshold, with the rate
`2 (1 − √(Ra/Ra_c)) π² min(Pr, 1)`. -/
theorem energy_le_exp_of_rigid (H : IsBoussinesqFlow Pr Ra L₁ L₂ (Icc 0 T) u θ p)
    (lower : NoSlip (Icc 0 T) u 0 0) (upper : NoSlip (Icc 0 T) u 1 0) (hRa : 0 ≤ Ra)
    (hRc : Ra < 27 * π ^ 4 / 4) (ht : t ∈ Icc 0 T) :
    convectionEnergy Pr Ra L₁ L₂ u θ t ≤ convectionEnergy Pr Ra L₁ L₂ u θ 0
      * exp (-(2 * (1 - √(Ra / (27 * π ^ 4 / 4))) * (π ^ 2 * min Pr 1)) * t) := by
  refine H.energy_le_exp hRa hRc (fun s hs => ?_) ht
  have hPr := H.prandtl_pos
  have hu := contDiff_pi.1 (H.contDiff_velocity.of_le one_le_two)
  have hθ := H.pi_sq_le (t := s) (H.contDiff_temperature.of_le one_le_two)
    (H.temperature_lower hs) (H.temperature_upper hs)
  have hv : π ^ 2 * layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) s
      ≤ layerIntegral L₁ L₂ 1 (gradSq u) s := by
    rw [(H.integral_velocity_sq s).1, (H.integral_velocity_sq s).2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => H.pi_sq_le (hu i) (fun x y => ?_) fun x y => ?_
    · rw [lower.layerPoint hs]
      rfl
    · rw [upper.layerPoint hs]
      rfl
  have U0 : 0 ≤ layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) s :=
    layerIntegral_nonneg H.period_one_pos.le H.period_two_pos.le zero_le_one fun _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  have T0 : 0 ≤ layerIntegral L₁ L₂ 1 (fun x => θ x ^ 2) s :=
    layerIntegral_nonneg H.period_one_pos.le H.period_two_pos.le zero_le_one fun _ => sq_nonneg _
  unfold convectionEnergy convectionDissipation
  set U := layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) s
  set Θ := layerIntegral L₁ L₂ 1 (fun x => θ x ^ 2) s
  have a : min Pr 1 * (U / Pr) ≤ U := by
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (div_nonneg U0 hPr.le)).trans_eq ?_
    exact mul_div_cancel₀ U hPr.ne'
  have b : min Pr 1 * (Ra * Θ) ≤ Ra * Θ :=
    mul_le_of_le_one_left (mul_nonneg hRa T0) (min_le_right _ _)
  have a' := mul_le_mul_of_nonneg_left a (sq_nonneg π)
  have b' := mul_le_mul_of_nonneg_left b (sq_nonneg π)
  have c' := mul_le_mul_of_nonneg_left hθ hRa
  linear_combination a' + b' + hv + c'

/-- Between free walls the horizontal momentum is conserved. -/
theorem hasDerivAt_horizontal_momentum (H : IsBoussinesqFlow Pr Ra L₁ L₂ S u θ p)
    (lower : IsStressFree S u 0) (upper : IsStressFree S u 1) (ht : t ∈ S) {i : Fin 3}
    (hi : i ≠ 2) :
    HasDerivAt (layerIntegral L₁ L₂ 1 fun x => u x i) 0 t := by
  have hui : ContDiff ℝ 2 fun y => u y i := contDiff_pi.1 H.contDiff_velocity i
  have hui1 : ContDiff ℝ 1 fun y => u y i := hui.of_le one_le_two
  have hu1 : ContDiff ℝ 1 u := H.contDiff_velocity.of_le one_le_two
  have pui : IsCellPeriodic L₁ L₂ fun y => u y i := H.periodic_velocity.comp fun w => w i
  refine (hasDerivAt_layerIntegral_time hui1 t).congr_deriv ?_
  set A : ScalarField := fun x => ∑ j : Fin 3, u x j * partialDeriv j.succ (fun y => u y i) x
    with hA
  set B : ScalarField := partialDeriv i.succ p with hB
  set C : ScalarField := spatialLaplacian (fun y => u y i) with hC
  have cA : Continuous A := continuous_finsetSum _ fun j _ =>
    (contDiff_pi.1 hu1 j).continuous.mul (continuous_partialDeriv hui1)
  have cB : Continuous B := continuous_partialDeriv H.contDiff_pressure
  have cC : Continuous C := continuous_finsetSum _ fun _ _ =>
    continuous_partialDeriv (contDiff_partialDeriv (n := 1) hui)
  have key : layerIntegral L₁ L₂ 1 (partialDeriv 0 fun y => u y i) t
      = layerIntegral L₁ L₂ 1 (fun x => -A x + -Pr * B x + Pr * C x) t := by
    refine layerIntegral_congr zero_le_one fun x y z hz => ?_
    have h := H.momentum (layerPoint t x y z) ht hz i
    have b : (![0, 0, Ra * θ (layerPoint t x y z)] : Fin 3 → ℝ) i = 0 := by
      fin_cases i <;> simp at hi ⊢
    rw [materialDeriv, div_eq_iff H.prandtl_pos.ne', b] at h
    simp only [hA, hB, hC]
    linear_combination h
  have c1 : Continuous fun x => -A x := cA.neg
  have c2 : Continuous fun x => -Pr * B x := continuous_const.mul cB
  have c3 : Continuous fun x => Pr * C x := continuous_const.mul cC
  have c12 := c1.fun_add c2
  rw [key, layerIntegral_add c12 c3, layerIntegral_add c1 c2, layerIntegral_neg,
    layerIntegral_const_mul, layerIntegral_const_mul]
  have eA : layerIntegral L₁ L₂ 1 A t = 0 := by
    have h := layerIntegral_transport (t := t) zero_le_one hui1 hu1 pui H.periodic_velocity
      (H.div_eq_zero ht)
    have wall : ∀ z, z = 0 ∨ z = 1 → planeIntegral L₁ L₂ (fun x => u x i * u x 2) t z = 0 := by
      intro z hz
      rw [planeIntegral_congr (g := fun _ => 0) fun x y => ?_, planeIntegral_const, mul_zero]
      rw [(H.walls (layerPoint t x y z) ht hz).1, mul_zero]
    rw [wall 1 (Or.inr rfl), wall 0 (Or.inl rfl), sub_zero] at h
    exact h
  have eB : layerIntegral L₁ L₂ 1 B t = 0 := by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact layerIntegral_partialDeriv_one H.contDiff_pressure H.periodic_pressure t
    · exact layerIntegral_partialDeriv_two H.contDiff_pressure H.periodic_pressure t
  have eC : layerIntegral L₁ L₂ 1 C t = 0 := by
    have h := layerIntegral_mul_laplacian (h := 1) (f := fun _ => (1 : ℝ)) contDiff_const hui
      (fun _ => ⟨rfl, rfl⟩) pui t
    have d1 : ∀ (κ : Fin 4) (x : Event), partialDeriv κ (fun _ => (1 : ℝ)) x = 0 := fun κ x => by
      simp [partialDeriv]
    have wall : ∀ z, z = 0 ∨ z = 1 → planeIntegral L₁ L₂
        (fun x => 1 * partialDeriv 3 (fun y => u y i) x) t z = 0 := by
      intro z hz
      rw [planeIntegral_congr (g := fun _ => 0) fun x y => ?_, planeIntegral_const, mul_zero]
      have w : partialDeriv 3 (fun y => u y i) (layerPoint t x y z) = 0 := by
        have h01 : i = 0 ∨ i = 1 := by omega
        have s : partialDeriv 3 (fun y => u y 0) (layerPoint t x y z) = 0
            ∧ partialDeriv 3 (fun y => u y 1) (layerPoint t x y z) = 0 := by
          rcases hz with rfl | rfl
          exacts [lower _ ht rfl, upper _ ht rfl]
        rcases h01 with rfl | rfl
        exacts [s.1, s.2]
      rw [w, mul_zero]
    rw [wall 1 (Or.inr rfl), wall 0 (Or.inl rfl)] at h
    simp only [d1, zero_mul, Finset.sum_const_zero, one_mul] at h
    rw [h, sub_zero, zero_sub, neg_eq_zero]
    simp [layerIntegral, planeIntegral_const]
  rw [eA, eB, eC]
  ring

/-- Between free walls a horizontal momentum that vanishes at the start stays zero. -/
theorem horizontal_momentum_eq_zero (H : IsBoussinesqFlow Pr Ra L₁ L₂ (Icc 0 T) u θ p)
    (lower : IsStressFree (Icc 0 T) u 0) (upper : IsStressFree (Icc 0 T) u 1) {i : Fin 3}
    (hi : i ≠ 2) (h0 : layerIntegral L₁ L₂ 1 (fun x => u x i) 0 = 0) (ht : t ∈ Icc 0 T) :
    layerIntegral L₁ L₂ 1 (fun x => u x i) t = 0 := by
  have d := fun s (hs : s ∈ Icc 0 T) => H.hasDerivAt_horizontal_momentum lower upper hs hi
  have h := constant_of_has_deriv_right_zero (a := 0) (b := T)
    (f := layerIntegral L₁ L₂ 1 fun x => u x i)
    (fun s hs => (d s hs).continuousAt.continuousWithinAt)
    (fun s hs => (d s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ht
  rw [h, h0]

/-- **Exponential decay between free walls** below the threshold, for motions without horizontal
momentum, with the rate `2 (1 − √(Ra/Ra_c)) min(Pr/C, π²)` where
`C = max 1 (L₁/2π)² (L₂/2π)²`. -/
theorem energy_le_exp_of_free (H : IsBoussinesqFlow Pr Ra L₁ L₂ (Icc 0 T) u θ p)
    (lower : IsStressFree (Icc 0 T) u 0) (upper : IsStressFree (Icc 0 T) u 1)
    (h1 : layerIntegral L₁ L₂ 1 (fun x => u x 0) 0 = 0)
    (h2 : layerIntegral L₁ L₂ 1 (fun x => u x 1) 0 = 0) (hRa : 0 ≤ Ra)
    (hRc : Ra < 27 * π ^ 4 / 4) (ht : t ∈ Icc 0 T) :
    convectionEnergy Pr Ra L₁ L₂ u θ t ≤ convectionEnergy Pr Ra L₁ L₂ u θ 0
      * exp (-(2 * (1 - √(Ra / (27 * π ^ 4 / 4)))
        * min (Pr / max 1 (max ((L₁ / (2 * π)) ^ 2) ((L₂ / (2 * π)) ^ 2))) (π ^ 2)) * t) := by
  refine H.energy_le_exp hRa hRc (fun s hs => ?_) ht
  set C := max 1 (max ((L₁ / (2 * π)) ^ 2) ((L₂ / (2 * π)) ^ 2)) with hC
  set m := min (Pr / C) (π ^ 2) with hm
  have hPr := H.prandtl_pos
  have C1 : 1 ≤ C := le_max_left _ _
  have C0 : 0 < C := one_pos.trans_le C1
  have hu := contDiff_pi.1 (H.contDiff_velocity.of_le one_le_two)
  have U0 : ∀ i : Fin 3, 0 ≤ layerIntegral L₁ L₂ 1 (fun x => u x i ^ 2) s := fun i =>
    layerIntegral_nonneg H.period_one_pos.le H.period_two_pos.le zero_le_one fun _ => sq_nonneg _
  have G0 : ∀ i : Fin 3, 0 ≤ layerIntegral L₁ L₂ 1
      (fun x => ∑ j : Fin 3, partialDeriv j.succ (fun y => u y i) x ^ 2) s := fun i =>
    layerIntegral_nonneg H.period_one_pos.le H.period_two_pos.le zero_le_one fun _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hθ := H.pi_sq_le (t := s) (H.contDiff_temperature.of_le one_le_two)
    (H.temperature_lower hs) (H.temperature_upper hs)
  -- every component of the velocity obeys Poincaré's inequality with the constant `C`
  have comp : ∀ i : Fin 3, layerIntegral L₁ L₂ 1 (fun x => u x i ^ 2) s
      ≤ C * layerIntegral L₁ L₂ 1
        (fun x => ∑ j : Fin 3, partialDeriv j.succ (fun y => u y i) x ^ 2) s := by
    intro i
    by_cases hi : i = 2
    · subst hi
      have h := H.pi_sq_le (t := s) (hu 2) (H.normal_lower hs) (H.normal_upper hs)
      have one : (1 : ℝ) ≤ π ^ 2 := one_le_pow₀ (by linarith [two_le_pi])
      exact ((le_mul_of_one_le_left (U0 2) one).trans h).trans (le_mul_of_one_le_left (G0 2) C1)
    · refine layerIntegral_sq_le_of_mean_zero H.period_one_pos H.period_two_pos (hu i)
        (H.periodic_velocity.comp fun w => w i)
        (H.horizontal_momentum_eq_zero lower upper hi ?_ hs)
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      exacts [h1, h2]
  have hv : m * (layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) s / Pr)
      ≤ layerIntegral L₁ L₂ 1 (gradSq u) s := by
    rw [(H.integral_velocity_sq s).1, (H.integral_velocity_sq s).2, Finset.sum_div,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (div_nonneg (U0 i) hPr.le)).trans ?_
    rw [div_mul_div_comm, mul_comm C Pr, mul_div_mul_left _ _ hPr.ne', div_le_iff₀' C0]
    exact comp i
  have T0 : 0 ≤ layerIntegral L₁ L₂ 1 (fun x => θ x ^ 2) s :=
    layerIntegral_nonneg H.period_one_pos.le H.period_two_pos.le zero_le_one fun _ => sq_nonneg _
  have b : m * (Ra * layerIntegral L₁ L₂ 1 (fun x => θ x ^ 2) s)
      ≤ π ^ 2 * (Ra * layerIntegral L₁ L₂ 1 (fun x => θ x ^ 2) s) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (mul_nonneg hRa T0)
  have c' := mul_le_mul_of_nonneg_left hθ hRa
  unfold convectionEnergy convectionDissipation
  linear_combination hv + b + c'

end IsBoussinesqFlow

end PhysicsMath.FluidDynamics.Convection
