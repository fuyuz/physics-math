module

public import PhysicsMath.FluidDynamics.Convection.Boussinesq
public import PhysicsMath.Mathematics.BoundaryLayers
public import PhysicsMath.Mathematics.LayerColumns

/-!
# The background profile for the heat transport

The temperature is compared with a profile that falls from `1` to `0` in two layers of width `δ` at
the walls and is constant between them. This file holds the two facts that the bound of
`HeatTransport.lean` rests on: the estimate that makes the profile admissible, and the change in
time of the overlap of the temperature with the profile.

## Physical assumptions
The equations and boundary conditions of `Boussinesq.lean`.

## Main definitions
- `backgroundExcess`, `backgroundFunctional`

## Main results
- `IsBoussinesqFlow.layers_flux_le`
- `IsBoussinesqFlow.hasDerivAt_backgroundExcess`

## References
- L. N. Howard, *Heat transport by turbulent convection*, J. Fluid Mech. **17**, 405 (1963)
- C. R. Doering, P. Constantin, *Variational bounds on energy dissipation in incompressible flows.
  III. Convection*, Phys. Rev. E **53**, 5957 (1996)
-/

@[expose] public section

open MeasureTheory Set Real intervalIntegral PhysicsMath.Mathematics
  PhysicsMath.ContinuumMechanics

namespace PhysicsMath.FluidDynamics.Convection

/-- The profile of conduction minus the background profile: `g = z − ramp/(2δ)`. -/
noncomputable def backgroundExcess (δ z : ℝ) : ℝ := z - twoLayerRamp 1 δ z / (2 * δ)

theorem continuous_backgroundExcess (δ : ℝ) : Continuous (backgroundExcess δ) :=
  continuous_id.sub ((continuous_twoLayerRamp 1 δ).div_const _)

theorem sq_backgroundExcess_le {δ z : ℝ} (hδ : 0 < δ) (h2 : 2 * δ ≤ 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    backgroundExcess δ z ^ 2 ≤ 1 := by
  have r0 : 0 ≤ twoLayerRamp 1 δ z :=
    add_nonneg (le_min hz.1 hδ.le) (le_max_right _ _)
  have r1 : twoLayerRamp 1 δ z ≤ 2 * δ := by
    have a : min z δ ≤ δ := min_le_right _ _
    have b : max (z - (1 - δ)) 0 ≤ δ := max_le (by linarith [hz.2]) hδ.le
    unfold twoLayerRamp
    linarith
  have q0 : 0 ≤ twoLayerRamp 1 δ z / (2 * δ) := div_nonneg r0 (by positivity)
  have q1 : twoLayerRamp 1 δ z / (2 * δ) ≤ 1 := (div_le_one (by positivity)).2 r1
  unfold backgroundExcess
  nlinarith [hz.1, hz.2]

/-- Integration by parts against the excess of the background: its values at the two walls drop
out. -/
private theorem integral_backgroundExcess_mul_deriv {F F' : ℝ → ℝ}
    (hF : ∀ z, HasDerivAt F (F' z) z) (cF' : Continuous F') {δ : ℝ} (hδ : 0 < δ)
    (h2 : 2 * δ ≤ 1) :
    ∫ z in (0 : ℝ)..1, backgroundExcess δ z * F' z
      = ((∫ z in (0 : ℝ)..δ, F z) + ∫ z in (1 - δ)..1, F z) / (2 * δ)
        - ∫ z in (0 : ℝ)..1, F z := by
  have cr := continuous_twoLayerRamp 1 δ
  have i1 : IntervalIntegrable (fun z => z * F' z) volume 0 1 :=
    (continuous_id.mul cF').intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun z => (2 * δ)⁻¹ * (twoLayerRamp 1 δ z * F' z)) volume 0 1 :=
    (continuous_const.mul (cr.mul cF')).intervalIntegrable _ _
  have split : (∫ z in (0 : ℝ)..1, backgroundExcess δ z * F' z)
      = (∫ z in (0 : ℝ)..1, z * F' z)
        - (2 * δ)⁻¹ * ∫ z in (0 : ℝ)..1, twoLayerRamp 1 δ z * F' z := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i1 i2]
    refine integral_congr fun z _ => ?_
    rw [backgroundExcess]
    ring
  have ibp : (∫ z in (0 : ℝ)..1, z * F' z) = F 1 - ∫ z in (0 : ℝ)..1, F z := by
    rw [integral_mul_deriv_eq_deriv_mul (u := fun z => z) (u' := fun _ => 1)
      (fun z _ => hasDerivAt_id' z) (fun z _ => hF z) intervalIntegrable_const
      (cF'.intervalIntegrable _ _)]
    simp only [one_mul, zero_mul, sub_zero]
  rw [split, ibp, integral_twoLayerRamp_mul_deriv hF cF' hδ.le h2]
  field_simp
  ring

namespace IsBoussinesqFlow

variable {Pr Ra L₁ L₂ T t : ℝ} {S : Set ℝ} {u : VectorField} {θ p : ScalarField}

/-- The estimate in one of the two layers: `z = a` or `z = b` is a wall, and `c (x₃ − e)` is the
linear function that vanishes on it. -/
private theorem layer_estimate (H : IsBoussinesqFlow Pr Ra L₁ L₂ S u θ p) (ht : t ∈ S)
    {a b c e s : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ 1) (he : a = 0 ∧ e = 0 ∨ b = 1 ∧ e = 1)
    (hs : 0 < s) :
    |∫ z in a..b, planeIntegral L₁ L₂ (fun x => u x 2 * θ x) t z|
      ≤ (b - a) ^ 2 / 4 * (s * (∫ z in a..b,
          planeIntegral L₁ L₂ (fun x => partialDeriv 3 (fun y => u y 2) x ^ 2) t z)
        + s⁻¹ * ∫ z in a..b,
          planeIntegral L₁ L₂ (fun x => (partialDeriv 3 θ x - c) ^ 2) t z) := by
  have hv1 : ContDiff ℝ 1 u := H.contDiff_velocity.of_le one_le_two
  have hu2 : ContDiff ℝ 1 fun y => u y 2 := contDiff_pi.1 hv1 2
  have hθ1 : ContDiff ℝ 1 θ := H.contDiff_temperature.of_le one_le_two
  set ψ : ScalarField := fun x => θ x - c * (x 3 - e) with hψ
  have hψ1 : ContDiff ℝ 1 ψ :=
    hθ1.sub (contDiff_const.mul
      ((contDiff_pi.1 (contDiff_id : ContDiff ℝ 1 fun x : Event => x) 3).sub contDiff_const))
  have dψ : partialDeriv 3 ψ = fun x => partialDeriv 3 θ x - c := by
    funext x
    have h : HasFDerivAt ψ (fderiv ℝ θ x - c • ContinuousLinearMap.proj (R := ℝ) 3) x :=
      (hθ1.differentiable one_ne_zero x).hasFDerivAt.sub
        (((hasFDerivAt_apply (3 : Fin 4) x).sub_const e).const_mul c)
    unfold partialDeriv
    rw [h.fderiv]
    simp
  have face : (∀ x y, u (layerPoint t x y a) 2 = 0 ∧ ψ (layerPoint t x y a) = 0)
      ∨ ∀ x y, u (layerPoint t x y b) 2 = 0 ∧ ψ (layerPoint t x y b) = 0 := by
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine Or.inl fun x y => ⟨H.normal_lower ht x y, ?_⟩
      simp [hψ, H.temperature_lower ht, layerPoint_apply_three]
    · refine Or.inr fun x y => ⟨H.normal_upper ht x y, ?_⟩
      simp [hψ, H.temperature_upper ht, layerPoint_apply_three]
  have h := abs_integral_planeIntegral_mul_le (t := t) H.period_one_pos.le H.period_two_pos.le
    hu2 hψ1 hab face hs
  rw [dψ] at h
  have eq : (∫ z in a..b, planeIntegral L₁ L₂ (fun x => u x 2 * ψ x) t z)
      = ∫ z in a..b, planeIntegral L₁ L₂ (fun x => u x 2 * θ x) t z := by
    refine integral_congr fun z hz => ?_
    rw [uIcc_of_le hab] at hz
    have zero : planeIntegral L₁ L₂ (fun x => u x 2) t z = 0 :=
      planeIntegral_normal_eq_zero hv1 H.periodic_velocity (H.div_eq_zero ht) (H.normal_lower ht)
        ⟨ha.trans hz.1, hz.2.trans hb⟩
    have c1 : Continuous fun x => u x 2 * θ x := hu2.continuous.mul hθ1.continuous
    have c2 : Continuous fun x => -(c * (z - e)) * u x 2 := continuous_const.mul hu2.continuous
    rw [planeIntegral_congr (g := fun x => u x 2 * θ x + -(c * (z - e)) * u x 2) fun x y => by
        simp only [hψ, layerPoint_apply_three]
        ring,
      planeIntegral_add c1 c2, planeIntegral_const_mul, zero, mul_zero, add_zero]
  rwa [eq] at h

/-- The vertical velocity in the two layers next to the plates has at most half of `∫|∇u|²`. -/
private theorem two_mul_layers_le_gradSq (H : IsBoussinesqFlow Pr Ra L₁ L₂ S u θ p) (ht : t ∈ S)
    {δ : ℝ} (h2 : 2 * δ ≤ 1) :
    2 * ((∫ z in (0 : ℝ)..δ,
          planeIntegral L₁ L₂ (fun x => partialDeriv 3 (fun y => u y 2) x ^ 2) t z)
        + ∫ z in (1 - δ)..1,
          planeIntegral L₁ L₂ (fun x => partialDeriv 3 (fun y => u y 2) x ^ 2) t z)
      ≤ layerIntegral L₁ L₂ 1 (gradSq u) t := by
  have hL₁ := H.period_one_pos.le
  have hL₂ := H.period_two_pos.le
  have hv1 : ContDiff ℝ 1 u := H.contDiff_velocity.of_le one_le_two
  have hu2 : ContDiff ℝ 1 fun y => u y 2 := contDiff_pi.1 hv1 2
  set Mz : ℝ → ℝ := planeIntegral L₁ L₂ (fun x => partialDeriv 3 (fun y => u y 2) x ^ 2) t
    with hMz
  have cM : Continuous fun x => partialDeriv 3 (fun y => u y 2) x ^ 2 :=
    (continuous_partialDeriv hu2).pow 2
  have iM : ∀ a b, IntervalIntegrable Mz volume a b :=
    fun a b => intervalIntegrable_planeIntegral cM _ _ _
  have hmid : δ ≤ 1 - δ := by linarith
  have split : ∫ z in (0 : ℝ)..1, Mz z
      = (∫ z in (0 : ℝ)..δ, Mz z) + (∫ z in δ..(1 - δ), Mz z) + ∫ z in (1 - δ)..1, Mz z := by
    rw [integral_add_adjacent_intervals (iM _ _) (iM _ _),
      integral_add_adjacent_intervals (iM _ _) (iM _ _)]
  have h := le_layerIntegral_gradSq (h := 1) (t := t) zero_le_one hL₁ hL₂ H.contDiff_velocity
    H.periodic_velocity (H.div_eq_zero ht)
  have M0 : 0 ≤ ∫ z in δ..(1 - δ), Mz z := integral_nonneg hmid fun z _ =>
    planeIntegral_nonneg hL₁ hL₂ fun _ _ => sq_nonneg _
  have le : 2 * (∫ z in (0 : ℝ)..1, Mz z) ≤ layerIntegral L₁ L₂ 1 (gradSq u) t := by
    refine le_trans ?_ h
    have c2 : Continuous fun x => 2 * partialDeriv 3 (fun y => u y 2) x ^ 2 :=
      continuous_const.mul cM
    have e : 2 * (∫ z in (0 : ℝ)..1, Mz z) = layerIntegral L₁ L₂ 1
        (fun x => 2 * partialDeriv 3 (fun y => u y 2) x ^ 2) t := by
      rw [layerIntegral_const_mul]
      rfl
    rw [e]
    have d : ∀ j, Continuous (partialDeriv 3 fun y => u y j) :=
      fun j => continuous_partialDeriv (contDiff_pi.1 hv1 j)
    refine layerIntegral_mono hL₁ hL₂ zero_le_one c2
      ((c2.add ((d 0).pow 2)).add ((d 1).pow 2)) fun x y z _ => ?_
    nlinarith [sq_nonneg (partialDeriv 3 (fun y => u y 0) (layerPoint t x y z)),
      sq_nonneg (partialDeriv 3 (fun y => u y 1) (layerPoint t x y z))]
  linear_combination le + 2 * M0 - 2 * split

/-- The deviation of the temperature gradient from the background's slope in the two layers, for a
temperature deviation that vanishes on both plates:
`J((∂₃θ − c)²) ≤ ∫|∇θ|² + J(∂₃θ)/δ + (1/(2δ) − 1) L₁L₂` with `c = 1 − 1/(2δ)`. -/
private theorem layers_sq_sub_le (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hθ1 : ContDiff ℝ 1 θ)
    (lower : ∀ x y, θ (layerPoint t x y 0) = 0) (upper : ∀ x y, θ (layerPoint t x y 1) = 0)
    {δ : ℝ} (hδ : 0 < δ) (h2 : 2 * δ ≤ 1) :
    (∫ z in (0 : ℝ)..δ,
          planeIntegral L₁ L₂ (fun x => (partialDeriv 3 θ x - (1 - 1 / (2 * δ))) ^ 2) t z)
        + (∫ z in (1 - δ)..1,
          planeIntegral L₁ L₂ (fun x => (partialDeriv 3 θ x - (1 - 1 / (2 * δ))) ^ 2) t z)
      ≤ layerIntegral L₁ L₂ 1 (fun x => ∑ j : Fin 3, partialDeriv j.succ θ x ^ 2) t
        + ((∫ z in (0 : ℝ)..δ, planeIntegral L₁ L₂ (partialDeriv 3 θ) t z)
          + ∫ z in (1 - δ)..1, planeIntegral L₁ L₂ (partialDeriv 3 θ) t z) / δ
        + (1 / (2 * δ) - 1) * (L₁ * L₂) := by
  have cθ3 : Continuous (partialDeriv 3 θ) := continuous_partialDeriv hθ1
  set c := 1 - 1 / (2 * δ) with hc
  set Dz : ℝ → ℝ := planeIntegral L₁ L₂ (fun x => ∑ j : Fin 3, partialDeriv j.succ θ x ^ 2) t
    with hDz
  set Pz : ℝ → ℝ := planeIntegral L₁ L₂ (partialDeriv 3 θ) t with hPz
  set Nz : ℝ → ℝ → ℝ := fun c => planeIntegral L₁ L₂ (fun x => (partialDeriv 3 θ x - c) ^ 2) t
    with hNz
  have cS : Continuous fun x => ∑ j : Fin 3, partialDeriv j.succ θ x ^ 2 :=
    continuous_finsetSum _ fun _ _ => (continuous_partialDeriv hθ1).pow 2
  have cN : ∀ c : ℝ, Continuous fun x => (partialDeriv 3 θ x - c) ^ 2 :=
    fun c => (cθ3.sub continuous_const).pow 2
  have iD : ∀ a b, IntervalIntegrable Dz volume a b :=
    fun a b => intervalIntegrable_planeIntegral cS _ _ _
  have iP : ∀ a b, IntervalIntegrable Pz volume a b :=
    fun a b => intervalIntegrable_planeIntegral cθ3 _ _ _
  have iN : ∀ c a b, IntervalIntegrable (Nz c) volume a b :=
    fun c a b => intervalIntegrable_planeIntegral (cN c) _ _ _
  -- `(∂₃θ − c)² ≤ |∇θ|² − 2c ∂₃θ + c²` on every plane
  have square : ∀ c z, Nz c z ≤ Dz z - 2 * c * Pz z + c ^ 2 * (L₁ * L₂) := by
    intro c z
    have c1 : Continuous fun x => -(2 * c) * partialDeriv 3 θ x := continuous_const.mul cθ3
    have c2 := cS.fun_add c1
    have e : Dz z - 2 * c * Pz z + c ^ 2 * (L₁ * L₂) = planeIntegral L₁ L₂
        (fun x => (∑ j : Fin 3, partialDeriv j.succ θ x ^ 2) + -(2 * c) * partialDeriv 3 θ x
          + c ^ 2) t z := by
      rw [planeIntegral_add c2 continuous_const, planeIntegral_add cS c1,
        planeIntegral_const_mul, planeIntegral_const, hDz, hPz]
      ring
    rw [e]
    refine planeIntegral_mono hL₁ hL₂ (cN c) (c2.add continuous_const) fun x y => ?_
    rw [Fin.sum_univ_three, show (2 : Fin 3).succ = 3 from rfl]
    nlinarith [sq_nonneg (partialDeriv (0 : Fin 3).succ θ (layerPoint t x y z)),
      sq_nonneg (partialDeriv (1 : Fin 3).succ θ (layerPoint t x y z))]
  have split : ∀ {f : ℝ → ℝ}, (∀ a b, IntervalIntegrable f volume a b) →
      ∫ z in (0 : ℝ)..1, f z
        = (∫ z in (0 : ℝ)..δ, f z) + (∫ z in δ..(1 - δ), f z) + ∫ z in (1 - δ)..1, f z := by
    intro f hf
    rw [integral_add_adjacent_intervals (hf _ _) (hf _ _),
      integral_add_adjacent_intervals (hf _ _) (hf _ _)]
  have bound : ∀ a b c : ℝ, a ≤ b → ∫ z in a..b, Nz c z
      ≤ (∫ z in a..b, Dz z) - 2 * c * (∫ z in a..b, Pz z) + (b - a) * (c ^ 2 * (L₁ * L₂)) := by
    intro a b c hab
    have i1 := (iP a b).const_mul (2 * c)
    have i2 := (iD a b).sub i1
    refine (integral_mono_on hab (iN c a b) (i2.add intervalIntegrable_const)
      fun z _ => square c z).trans_eq ?_
    rw [intervalIntegral.integral_add i2 intervalIntegrable_const,
      intervalIntegral.integral_sub (iD a b) i1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
  have P0 : ∫ z in (0 : ℝ)..1, Pz z = 0 := by
    have h := layerIntegral_partialDeriv_three (L₁ := L₁) (L₂ := L₂) (h := 1) hθ1 t
    have z0 : planeIntegral L₁ L₂ θ t 0 = 0 := by
      rw [planeIntegral_congr (g := fun _ => 0) lower, planeIntegral_const, mul_zero]
    have z1 : planeIntegral L₁ L₂ θ t 1 = 0 := by
      rw [planeIntegral_congr (g := fun _ => 0) upper, planeIntegral_const, mul_zero]
    rw [z0, z1, sub_zero] at h
    exact h
  have h1δ : (1 - δ) ≤ 1 := by linarith
  have hmid : δ ≤ 1 - δ := by linarith
  have low := bound 0 δ c hδ.le
  have up := bound (1 - δ) 1 c h1δ
  have mid := (integral_nonneg hmid fun z _ => planeIntegral_nonneg hL₁ hL₂
    (f := fun x => (partialDeriv 3 θ x - 1) ^ 2) (t := t) (z := z) fun _ _ =>
      sq_nonneg _).trans (bound δ (1 - δ) 1 hmid)
  have eD : layerIntegral L₁ L₂ 1 (fun x => ∑ j : Fin 3, partialDeriv j.succ θ x ^ 2) t
      = ∫ z in (0 : ℝ)..1, Dz z := rfl
  rw [eD, split iD]
  rw [split iP] at P0
  set Nl := ∫ z in (0 : ℝ)..δ, Nz c z
  set Nu := ∫ z in (1 - δ)..1, Nz c z
  set Pl := ∫ z in (0 : ℝ)..δ, Pz z
  set Pm := ∫ z in δ..(1 - δ), Pz z
  set Pu := ∫ z in (1 - δ)..1, Pz z
  set Dl := ∫ z in (0 : ℝ)..δ, Dz z
  set Dm := ∫ z in δ..(1 - δ), Dz z
  set Du := ∫ z in (1 - δ)..1, Dz z
  have e : -(2 * c * Pl) + δ * (c ^ 2 * (L₁ * L₂)) - 2 * c * Pu + δ * (c ^ 2 * (L₁ * L₂))
        - 2 * Pm + (1 - δ - δ) * (L₁ * L₂)
      = (Pl + Pu) / δ + (1 / (2 * δ) - 1) * (L₁ * L₂) := by
    have hPm : Pm = -(Pl + Pu) := by linear_combination P0
    rw [hPm, hc]
    field_simp
    ring
  rw [sub_zero] at low
  rw [sub_sub_cancel] at up
  rw [one_pow, one_mul, mul_one] at mid
  linear_combination low + up + mid + e

/-- The estimate that makes the background admissible:
`J(u₃θ)/δ ≤ ∫|∇θ|² + J(∂₃θ)/δ + (1/(2δ) − 1) L₁L₂ + ∫|∇u|²/(3 Ra)`, where `J` is the integral
over the two layers. -/
theorem layers_flux_le (H : IsBoussinesqFlow Pr Ra L₁ L₂ S u θ p) (ht : t ∈ S) {δ : ℝ}
    (hδ : 0 < δ) (h2 : 2 * δ ≤ 1) (hsq : δ ^ 2 * (3 * Ra) = 32) :
    ((∫ z in (0 : ℝ)..δ, planeIntegral L₁ L₂ (fun x => u x 2 * θ x) t z)
        + ∫ z in (1 - δ)..1, planeIntegral L₁ L₂ (fun x => u x 2 * θ x) t z) / δ
      ≤ layerIntegral L₁ L₂ 1 (fun x => ∑ j : Fin 3, partialDeriv j.succ θ x ^ 2) t
        + ((∫ z in (0 : ℝ)..δ, planeIntegral L₁ L₂ (partialDeriv 3 θ) t z)
          + ∫ z in (1 - δ)..1, planeIntegral L₁ L₂ (partialDeriv 3 θ) t z) / δ
        + (1 / (2 * δ) - 1) * (L₁ * L₂)
        + layerIntegral L₁ L₂ 1 (gradSq u) t / (3 * Ra) := by
  have hRa : 0 < Ra := by
    have := pos_of_mul_pos_right (hsq ▸ (by norm_num : (0 : ℝ) < 32)) (sq_nonneg δ)
    linarith
  have hv1 : ContDiff ℝ 1 u := H.contDiff_velocity.of_le one_le_two
  have hu2 : ContDiff ℝ 1 fun y => u y 2 := contDiff_pi.1 hv1 2
  have hθ1 : ContDiff ℝ 1 θ := H.contDiff_temperature.of_le one_le_two
  set c := 1 - 1 / (2 * δ) with hc
  set Mz : ℝ → ℝ := planeIntegral L₁ L₂ (fun x => partialDeriv 3 (fun y => u y 2) x ^ 2) t
    with hMz
  set Nz : ℝ → ℝ := planeIntegral L₁ L₂ (fun x => (partialDeriv 3 θ x - c) ^ 2) t with hNz
  have h1δ : (1 - δ) ≤ 1 := by linarith
  have half := H.two_mul_layers_le_gradSq ht h2
  have N := layers_sq_sub_le H.period_one_pos.le H.period_two_pos.le hθ1
    (H.temperature_lower ht) (H.temperature_upper ht) hδ h2
  have hs : 0 < δ / 4 := by positivity
  have el := H.layer_estimate ht (a := 0) (b := δ) (c := c) (e := 0) hδ.le le_rfl (by linarith)
    (Or.inl ⟨rfl, rfl⟩) hs
  have eu := H.layer_estimate ht (a := 1 - δ) (b := 1) (c := c) (e := 1) h1δ (by linarith) le_rfl
    (Or.inr ⟨rfl, rfl⟩) hs
  rw [sub_zero] at el
  rw [sub_sub_cancel] at eu
  have J := add_le_add ((le_abs_self _).trans el) ((le_abs_self _).trans eu)
  set J1 := (∫ z in (0 : ℝ)..δ, planeIntegral L₁ L₂ (fun x => u x 2 * θ x) t z)
    + ∫ z in (1 - δ)..1, planeIntegral L₁ L₂ (fun x => u x 2 * θ x) t z
  set G := layerIntegral L₁ L₂ 1 (gradSq u) t
  set Ml := ∫ z in (0 : ℝ)..δ, Mz z
  set Mu := ∫ z in (1 - δ)..1, Mz z
  set Nl := ∫ z in (0 : ℝ)..δ, Nz z
  set Nu := ∫ z in (1 - δ)..1, Nz z
  have J' : J1 ≤ δ ^ 2 / 4 * (δ / 4 * (Ml + Mu) + (δ / 4)⁻¹ * (Nl + Nu)) := by
    refine J.trans_eq ?_
    ring
  have key : J1 / δ ≤ δ ^ 2 / 16 * (Ml + Mu) + (Nl + Nu) := by
    rw [div_le_iff₀ hδ]
    refine J'.trans_eq ?_
    field_simp
    ring
  have coeff : δ ^ 2 / 16 * (Ml + Mu) ≤ G / (3 * Ra) := by
    rw [le_div_iff₀ (by positivity)]
    have e : δ ^ 2 / 16 * (Ml + Mu) * (3 * Ra) = 2 * (Ml + Mu) := by
      linear_combination ((Ml + Mu) / 16) * hsq
    rw [e]
    exact half
  linear_combination key + coeff + N

/-- The functional that is bounded: `∫(θ²/2 − 2 g θ) + ∫|u|²/(6 Pr Ra)`. -/
noncomputable def backgroundFunctional (Pr Ra L₁ L₂ δ : ℝ) (u : VectorField)
    (θ : ScalarField) (t : ℝ) : ℝ :=
  1 / 2 * layerIntegral L₁ L₂ 1 (fun x => θ x ^ 2) t
    - 2 * (∫ z in (0 : ℝ)..1, backgroundExcess δ z * planeIntegral L₁ L₂ θ t z)
    + 1 / 2 * layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) t / Pr / (3 * Ra)

/-- The equation of heat averaged over a plane: `∫∫ ∂ₜθ = ∂₃ (∫∫ ∂₃θ − ∫∫ θu₃)`. -/
private theorem planeIntegral_heat (H : IsBoussinesqFlow Pr Ra L₁ L₂ S u θ p) (ht : t ∈ S)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    planeIntegral L₁ L₂ (partialDeriv 0 θ) t z
      = planeIntegral L₁ L₂ (partialDeriv 3 (partialDeriv 3 θ)) t z
        - planeIntegral L₁ L₂ (partialDeriv 3 fun y => θ y * u y 2) t z := by
  have hv1 : ContDiff ℝ 1 u := H.contDiff_velocity.of_le one_le_two
  have hu : ∀ j, ContDiff ℝ 1 fun y => u y j := contDiff_pi.1 hv1
  have hθ := H.contDiff_temperature
  have hθ1 : ContDiff ℝ 1 θ := hθ.of_le one_le_two
  have hflux : ∀ j : Fin 3, ContDiff ℝ 1 fun y => θ y * u y j := fun j => hθ1.mul (hu j)
  have pflux : ∀ j : Fin 3, IsCellPeriodic L₁ L₂ fun y => θ y * u y j := fun j =>
    H.periodic_temperature.mul (H.periodic_velocity.comp fun w => w j)
  have hd : ∀ κ : Fin 4, ContDiff ℝ 1 (partialDeriv κ θ) := fun _ =>
    contDiff_partialDeriv (n := 1) hθ
  have pd : ∀ κ : Fin 4, IsCellPeriodic L₁ L₂ (partialDeriv κ θ) := fun κ =>
    H.periodic_temperature.partialDeriv κ
  have c1 : Continuous fun x => u x 2 := (hu 2).continuous
  have c2 : ∀ j : Fin 3, Continuous (partialDeriv j.succ (partialDeriv j.succ θ)) :=
    fun j => continuous_partialDeriv (hd j.succ)
  have c3 : ∀ j : Fin 3, Continuous (partialDeriv j.succ fun y => θ y * u y j) :=
    fun j => continuous_partialDeriv (hflux j)
  have cL : Continuous fun x => ∑ j : Fin 3, partialDeriv j.succ (partialDeriv j.succ θ) x :=
    continuous_finsetSum _ fun j _ => c2 j
  have cT : Continuous fun x => ∑ j : Fin 3, partialDeriv j.succ (fun y => θ y * u y j) x :=
    continuous_finsetSum _ fun j _ => c3 j
  have c4 := c1.fun_add cL
  have c5 : Continuous fun x => -∑ j : Fin 3, partialDeriv j.succ (fun y => θ y * u y j) x :=
    cT.neg
  have eq : planeIntegral L₁ L₂ (partialDeriv 0 θ) t z = planeIntegral L₁ L₂
      (fun x => u x 2 + (∑ j : Fin 3, partialDeriv j.succ (partialDeriv j.succ θ) x)
        + -∑ j : Fin 3, partialDeriv j.succ (fun y => θ y * u y j) x) t z := by
    refine planeIntegral_congr fun x y => ?_
    set q := layerPoint t x y z with hq
    have h := H.heat q ht hz
    have div := H.incompressible q ht hz
    rw [materialDeriv] at h
    have prod : ∀ j : Fin 3, partialDeriv j.succ (fun y => θ y * u y j) q
        = θ q * partialDeriv j.succ (fun y => u y j) q
          + u q j * partialDeriv j.succ θ q := fun j => by
      unfold partialDeriv
      rw [fderiv_fun_mul (hθ1.differentiable one_ne_zero q)
        ((hu j).differentiable one_ne_zero q)]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rw [spatialDiv] at div
    rw [spatialLaplacian] at h
    simp only [prod, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [div, mul_zero, zero_add]
    linear_combination h
  have zero : planeIntegral L₁ L₂ (fun x => u x 2) t z = 0 :=
    planeIntegral_normal_eq_zero hv1 H.periodic_velocity (H.div_eq_zero ht)
      (H.normal_lower ht) hz
  rw [eq, planeIntegral_add c4 c5, planeIntegral_add c1 cL, zero, zero_add,
    planeIntegral_sum _ fun j _ => c2 j]
  have neg : planeIntegral L₁ L₂
        (fun x => -∑ j : Fin 3, partialDeriv j.succ (fun y => θ y * u y j) x) t z
      = -∑ j : Fin 3, planeIntegral L₁ L₂ (partialDeriv j.succ fun y => θ y * u y j) t z := by
    rw [planeIntegral_congr
        (g := fun x => -1 * ∑ j : Fin 3, partialDeriv j.succ (fun y => θ y * u y j) x)
        fun x y => (neg_one_mul _).symm,
      planeIntegral_const_mul, planeIntegral_sum _ fun j _ => c3 j, neg_one_mul]
  rw [neg]
  have e0 : (0 : Fin 3).succ = 1 := rfl
  have e1 : (1 : Fin 3).succ = 2 := rfl
  have e2 : (2 : Fin 3).succ = 3 := rfl
  simp only [Fin.sum_univ_three, e0, e1, e2,
    planeIntegral_partialDeriv_one (hd 1) (pd 1), planeIntegral_partialDeriv_two (hd 2) (pd 2),
    planeIntegral_partialDeriv_one (hflux 0) (pflux 0),
    planeIntegral_partialDeriv_two (hflux 1) (pflux 1), zero_add, sub_eq_add_neg]

/-- `∫ g ∂ₜθ = ∫ u₃θ + (J(∂₃θ) − J(u₃θ))/(2δ)`. -/
theorem hasDerivAt_backgroundExcess (H : IsBoussinesqFlow Pr Ra L₁ L₂ S u θ p) (ht : t ∈ S)
    {δ : ℝ} (hδ : 0 < δ) (h2 : 2 * δ ≤ 1) :
    HasDerivAt (fun s => ∫ z in (0 : ℝ)..1, backgroundExcess δ z * planeIntegral L₁ L₂ θ s z)
      (layerIntegral L₁ L₂ 1 (fun x => u x 2 * θ x) t
        + (((∫ z in (0 : ℝ)..δ, planeIntegral L₁ L₂ (partialDeriv 3 θ) t z)
              + ∫ z in (1 - δ)..1, planeIntegral L₁ L₂ (partialDeriv 3 θ) t z)
            - ((∫ z in (0 : ℝ)..δ, planeIntegral L₁ L₂ (fun x => u x 2 * θ x) t z)
              + ∫ z in (1 - δ)..1, planeIntegral L₁ L₂ (fun x => u x 2 * θ x) t z))
          / (2 * δ)) t := by
  have hv1 : ContDiff ℝ 1 u := H.contDiff_velocity.of_le one_le_two
  have hu : ∀ j, ContDiff ℝ 1 fun y => u y j := contDiff_pi.1 hv1
  have hθ := H.contDiff_temperature
  have hθ1 : ContDiff ℝ 1 θ := hθ.of_le one_le_two
  have hflux : ∀ j : Fin 3, ContDiff ℝ 1 fun y => θ y * u y j := fun j => hθ1.mul (hu j)
  have pflux : ∀ j : Fin 3, IsCellPeriodic L₁ L₂ fun y => θ y * u y j := fun j =>
    H.periodic_temperature.mul (H.periodic_velocity.comp fun w => w j)
  have hd : ∀ κ : Fin 4, ContDiff ℝ 1 (partialDeriv κ θ) := fun _ =>
    contDiff_partialDeriv (n := 1) hθ
  have pd : ∀ κ : Fin 4, IsCellPeriodic L₁ L₂ (partialDeriv κ θ) := fun κ =>
    H.periodic_temperature.partialDeriv κ
  have hv1 : ContDiff ℝ 1 u := H.contDiff_velocity.of_le one_le_two
  have hθ := H.contDiff_temperature
  have hθ1 : ContDiff ℝ 1 θ := hθ.of_le one_le_two
  have hflux : ContDiff ℝ 1 fun y => θ y * u y 2 := hθ1.mul (contDiff_pi.1 hv1 2)
  have hd : ContDiff ℝ 1 (partialDeriv 3 θ) := contDiff_partialDeriv (n := 1) hθ
  refine (hasDerivAt_integral_mul_planeIntegral (continuous_backgroundExcess δ) hθ1
    0 1 t).congr_deriv ?_
  set F : ℝ → ℝ := fun z => planeIntegral L₁ L₂ (partialDeriv 3 θ) t z
    - planeIntegral L₁ L₂ (fun x => θ x * u x 2) t z with hF
  set F' : ℝ → ℝ := fun z => planeIntegral L₁ L₂ (partialDeriv 3 (partialDeriv 3 θ)) t z
    - planeIntegral L₁ L₂ (partialDeriv 3 fun y => θ y * u y 2) t z with hF'
  have dF : ∀ z, HasDerivAt F (F' z) z := fun z =>
    (hasDerivAt_planeIntegral_height hd t z).sub (hasDerivAt_planeIntegral_height hflux t z)
  have cF' : Continuous F' :=
    (continuous_planeIntegral_height (continuous_partialDeriv hd) t).sub
      (continuous_planeIntegral_height (continuous_partialDeriv hflux) t)
  have e : (∫ z in (0 : ℝ)..1,
        backgroundExcess δ z * planeIntegral L₁ L₂ (partialDeriv 0 θ) t z)
      = ∫ z in (0 : ℝ)..1, backgroundExcess δ z * F' z := by
    refine integral_congr fun z hz => ?_
    rw [uIcc_of_le zero_le_one] at hz
    rw [H.planeIntegral_heat ht hz]
  have cP : Continuous (planeIntegral L₁ L₂ (partialDeriv 3 θ) t) :=
    continuous_planeIntegral_height hd.continuous t
  have cQ : Continuous (planeIntegral L₁ L₂ (fun x => θ x * u x 2) t) :=
    continuous_planeIntegral_height hflux.continuous t
  have Fsub : ∀ a b : ℝ, ∫ z in a..b, F z
      = (∫ z in a..b, planeIntegral L₁ L₂ (partialDeriv 3 θ) t z)
        - ∫ z in a..b, planeIntegral L₁ L₂ (fun x => u x 2 * θ x) t z := by
    intro a b
    have comm : (fun x => u x 2 * θ x) = fun x => θ x * u x 2 := by
      funext x
      ring
    rw [comm]
    exact intervalIntegral.integral_sub (cP.intervalIntegrable _ _) (cQ.intervalIntegrable _ _)
  have P0 : (∫ z in (0 : ℝ)..1, planeIntegral L₁ L₂ (partialDeriv 3 θ) t z) = 0 := by
    have h := layerIntegral_partialDeriv_three (L₁ := L₁) (L₂ := L₂) (h := 1) hθ1 t
    have z0 : planeIntegral L₁ L₂ θ t 0 = 0 := by
      rw [planeIntegral_congr (g := fun _ => 0) (H.temperature_lower ht), planeIntegral_const,
        mul_zero]
    have z1 : planeIntegral L₁ L₂ θ t 1 = 0 := by
      rw [planeIntegral_congr (g := fun _ => 0) (H.temperature_upper ht), planeIntegral_const,
        mul_zero]
    rw [z0, z1, sub_zero] at h
    exact h
  have eX : layerIntegral L₁ L₂ 1 (fun x => u x 2 * θ x) t
      = ∫ z in (0 : ℝ)..1, planeIntegral L₁ L₂ (fun x => u x 2 * θ x) t z := rfl
  rw [e, integral_backgroundExcess_mul_deriv dF cF' hδ h2, Fsub, Fsub, Fsub, P0, eX]
  field_simp
  ring

end IsBoussinesqFlow

end PhysicsMath.FluidDynamics.Convection
