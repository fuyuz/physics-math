module

public import PhysicsMath.FluidDynamics.Convection.Boussinesq
public import PhysicsMath.Mathematics.BoundaryLayers
public import PhysicsMath.Mathematics.DecayBound
public import PhysicsMath.Mathematics.LayerColumns

/-!
# A bound on the heat carried by convection

For every solution of the equations of Boussinesq with `Ra ≥ 128/3`, every Prandtl number and
every `T > 0`, the mean over `[0, T]` of the Nusselt number satisfies
`⟨Nu⟩ ≤ (3√3/(16√2)) √Ra − ½ + C/T`,
where `C` is given by the initial data. So for solutions that exist for all times
`limsup ⟨Nu⟩ ≤ (3√3/(16√2)) √Ra − ½`. The bound does not depend on the Prandtl number and holds
between rigid and between free walls. Also `⟨Nu⟩ ≥ 1 − C'/T`.

The proof is the background method of Doering and Constantin, in the form that goes back to
Howard: the temperature is compared with a profile that falls from `1` to `0` in two layers of
width `δ` at the walls and is constant between them.

Whether turbulent convection reaches the power `½` of `Ra` is not decided by an upper bound;
nothing of this kind is claimed here.

## Physical assumptions
The equations and boundary conditions of `Boussinesq.lean`.

## Main results
- `IsBoussinesqFlow.mean_nusselt_le`, `limsup_mean_nusselt_le`
- `IsBoussinesqFlow.le_mean_nusselt`

## References
- L. N. Howard, *Heat transport by turbulent convection*, J. Fluid Mech. **17**, 405 (1963)
- C. R. Doering, P. Constantin, *Variational bounds on energy dissipation in incompressible flows.
  III. Convection*, Phys. Rev. E **53**, 5957 (1996)
-/

@[expose] public section

open MeasureTheory Set Real Filter intervalIntegral PhysicsMath.Mathematics
  PhysicsMath.ContinuumMechanics

namespace PhysicsMath.FluidDynamics.Convection

/-- The profile of conduction minus the background profile: `g = z − ramp/(2δ)`. -/
private noncomputable def excess (δ z : ℝ) : ℝ := z - twoLayerRamp 1 δ z / (2 * δ)

private theorem continuous_excess (δ : ℝ) : Continuous (excess δ) :=
  continuous_id.sub ((continuous_twoLayerRamp 1 δ).div_const _)

private theorem abs_excess_le {δ z : ℝ} (hδ : 0 < δ) (h2 : 2 * δ ≤ 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    excess δ z ^ 2 ≤ 1 := by
  have r0 : 0 ≤ twoLayerRamp 1 δ z :=
    add_nonneg (le_min hz.1 hδ.le) (le_max_right _ _)
  have r1 : twoLayerRamp 1 δ z ≤ 2 * δ := by
    have a : min z δ ≤ δ := min_le_right _ _
    have b : max (z - (1 - δ)) 0 ≤ δ := max_le (by linarith [hz.2]) hδ.le
    unfold twoLayerRamp
    linarith
  have q0 : 0 ≤ twoLayerRamp 1 δ z / (2 * δ) := div_nonneg r0 (by positivity)
  have q1 : twoLayerRamp 1 δ z / (2 * δ) ≤ 1 := (div_le_one (by positivity)).2 r1
  unfold excess
  nlinarith [hz.1, hz.2]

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

/-- The estimate that makes the background admissible:
`J(u₃θ)/δ ≤ ∫|∇θ|² + J(∂₃θ)/δ + (1/(2δ) − 1) L₁L₂ + ∫|∇u|²/(3 Ra)`, where `J` is the integral
over the two layers. -/
private theorem bracket (H : IsBoussinesqFlow Pr Ra L₁ L₂ S u θ p) (ht : t ∈ S) {δ : ℝ}
    (hδ : 0 < δ) (h2 : 2 * δ ≤ 1) (hRa : 0 < Ra) (hsq : δ ^ 2 * (3 * Ra) = 32) :
    ((∫ z in (0 : ℝ)..δ, planeIntegral L₁ L₂ (fun x => u x 2 * θ x) t z)
        + ∫ z in (1 - δ)..1, planeIntegral L₁ L₂ (fun x => u x 2 * θ x) t z) / δ
      ≤ layerIntegral L₁ L₂ 1 (fun x => ∑ j : Fin 3, partialDeriv j.succ θ x ^ 2) t
        + ((∫ z in (0 : ℝ)..δ, planeIntegral L₁ L₂ (partialDeriv 3 θ) t z)
          + ∫ z in (1 - δ)..1, planeIntegral L₁ L₂ (partialDeriv 3 θ) t z) / δ
        + (1 / (2 * δ) - 1) * (L₁ * L₂)
        + layerIntegral L₁ L₂ 1 (gradSq u) t / (3 * Ra) := by
  have hL₁ := H.period_one_pos.le
  have hL₂ := H.period_two_pos.le
  have hv1 : ContDiff ℝ 1 u := H.contDiff_velocity.of_le one_le_two
  have hu2 : ContDiff ℝ 1 fun y => u y 2 := contDiff_pi.1 hv1 2
  have hθ1 : ContDiff ℝ 1 θ := H.contDiff_temperature.of_le one_le_two
  have cθ3 : Continuous (partialDeriv 3 θ) := continuous_partialDeriv hθ1
  set c := 1 - 1 / (2 * δ) with hc
  set Dz : ℝ → ℝ := planeIntegral L₁ L₂ (fun x => ∑ j : Fin 3, partialDeriv j.succ θ x ^ 2) t
    with hDz
  set Pz : ℝ → ℝ := planeIntegral L₁ L₂ (partialDeriv 3 θ) t with hPz
  set Mz : ℝ → ℝ := planeIntegral L₁ L₂ (fun x => partialDeriv 3 (fun y => u y 2) x ^ 2) t
    with hMz
  set Nz : ℝ → ℝ → ℝ := fun c => planeIntegral L₁ L₂ (fun x => (partialDeriv 3 θ x - c) ^ 2) t
    with hNz
  have cS : Continuous fun x => ∑ j : Fin 3, partialDeriv j.succ θ x ^ 2 :=
    continuous_finsetSum _ fun _ _ => (continuous_partialDeriv hθ1).pow 2
  have cM : Continuous fun x => partialDeriv 3 (fun y => u y 2) x ^ 2 :=
    (continuous_partialDeriv hu2).pow 2
  have cN : ∀ c : ℝ, Continuous fun x => (partialDeriv 3 θ x - c) ^ 2 :=
    fun c => (cθ3.sub continuous_const).pow 2
  have iD : ∀ a b, IntervalIntegrable Dz volume a b :=
    fun a b => intervalIntegrable_planeIntegral cS _ _ _
  have iP : ∀ a b, IntervalIntegrable Pz volume a b :=
    fun a b => intervalIntegrable_planeIntegral cθ3 _ _ _
  have iM : ∀ a b, IntervalIntegrable Mz volume a b :=
    fun a b => intervalIntegrable_planeIntegral cM _ _ _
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
      rw [planeIntegral_congr (g := fun _ => 0) (H.temperature_lower ht), planeIntegral_const,
        mul_zero]
    have z1 : planeIntegral L₁ L₂ θ t 1 = 0 := by
      rw [planeIntegral_congr (g := fun _ => 0) (H.temperature_upper ht), planeIntegral_const,
        mul_zero]
    rw [z0, z1, sub_zero] at h
    exact h
  have h1δ : (1 - δ) ≤ 1 := by linarith
  have hmid : δ ≤ 1 - δ := by linarith
  have low := bound 0 δ c hδ.le
  have up := bound (1 - δ) 1 c h1δ
  have mid := (integral_nonneg hmid fun z _ => planeIntegral_nonneg hL₁ hL₂
    (f := fun x => (partialDeriv 3 θ x - 1) ^ 2) (t := t) (z := z) fun _ _ =>
      sq_nonneg _).trans (bound δ (1 - δ) 1 hmid)
  -- the vertical velocity has at most half of `∫|∇u|²`
  have half : 2 * ((∫ z in (0 : ℝ)..δ, Mz z) + ∫ z in (1 - δ)..1, Mz z)
      ≤ layerIntegral L₁ L₂ 1 (gradSq u) t := by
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
    linear_combination le + 2 * M0 - 2 * split iM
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
  have eD : layerIntegral L₁ L₂ 1 (fun x => ∑ j : Fin 3, partialDeriv j.succ θ x ^ 2) t
      = ∫ z in (0 : ℝ)..1, Dz z := rfl
  rw [eD, split iD]
  rw [split iP] at P0
  set G := layerIntegral L₁ L₂ 1 (gradSq u) t
  set Ml := ∫ z in (0 : ℝ)..δ, Mz z
  set Mu := ∫ z in (1 - δ)..1, Mz z
  set Nl := ∫ z in (0 : ℝ)..δ, Nz c z
  set Nu := ∫ z in (1 - δ)..1, Nz c z
  set Pl := ∫ z in (0 : ℝ)..δ, Pz z
  set Pm := ∫ z in δ..(1 - δ), Pz z
  set Pu := ∫ z in (1 - δ)..1, Pz z
  set Dl := ∫ z in (0 : ℝ)..δ, Dz z
  set Dm := ∫ z in δ..(1 - δ), Dz z
  set Du := ∫ z in (1 - δ)..1, Dz z
  have N : Nl + Nu ≤ Dl + Dm + Du + (Pl + Pu) / δ + (1 / (2 * δ) - 1) * (L₁ * L₂) := by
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
private noncomputable def backgroundFunctional (Pr Ra L₁ L₂ δ : ℝ) (u : VectorField)
    (θ : ScalarField) (t : ℝ) : ℝ :=
  1 / 2 * layerIntegral L₁ L₂ 1 (fun x => θ x ^ 2) t
    - 2 * (∫ z in (0 : ℝ)..1, excess δ z * planeIntegral L₁ L₂ θ t z)
    + 1 / 2 * layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) t / Pr / (3 * Ra)

/-- `∫ g ∂ₜθ = ∫ u₃θ + (J(∂₃θ) − J(u₃θ))/(2δ)`. -/
private theorem hasDerivAt_excess (H : IsBoussinesqFlow Pr Ra L₁ L₂ S u θ p) (ht : t ∈ S)
    {δ : ℝ} (hδ : 0 < δ) (h2 : 2 * δ ≤ 1) :
    HasDerivAt (fun s => ∫ z in (0 : ℝ)..1, excess δ z * planeIntegral L₁ L₂ θ s z)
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
  have d0 : Continuous (partialDeriv 0 θ) := continuous_partialDeriv hθ1
  have hd : ∀ κ : Fin 4, ContDiff ℝ 1 (partialDeriv κ θ) := fun _ =>
    contDiff_partialDeriv (n := 1) hθ
  have pd : ∀ κ : Fin 4, IsCellPeriodic L₁ L₂ (partialDeriv κ θ) := fun κ =>
    H.periodic_temperature.partialDeriv κ
  have cg : Continuous fun z => excess δ z := continuous_excess δ
  have der : HasDerivAt (fun s => ∫ z in (0 : ℝ)..1, excess δ z * planeIntegral L₁ L₂ θ s z)
      (∫ z in (0 : ℝ)..1, excess δ z * planeIntegral L₁ L₂ (partialDeriv 0 θ) t z) t :=
    hasDerivAt_intervalIntegral_of_continuous
      (F := fun s z => excess δ z * planeIntegral L₁ L₂ θ s z)
      (F' := fun s z => excess δ z * planeIntegral L₁ L₂ (partialDeriv 0 θ) s z)
      ((cg.comp continuous_snd).mul (continuous_planeIntegral hθ.continuous))
      ((cg.comp continuous_snd).mul (continuous_planeIntegral d0))
      (fun s z => (hasDerivAt_planeIntegral_time hθ1 s z).const_mul _) 0 1 t
  refine der.congr_deriv ?_
  set F : ℝ → ℝ := fun z => planeIntegral L₁ L₂ (partialDeriv 3 θ) t z
    - planeIntegral L₁ L₂ (fun x => θ x * u x 2) t z with hF
  set F' : ℝ → ℝ := fun z => planeIntegral L₁ L₂ (partialDeriv 3 (partialDeriv 3 θ)) t z
    - planeIntegral L₁ L₂ (partialDeriv 3 fun y => θ y * u y 2) t z with hF'
  have dF : ∀ z, HasDerivAt F (F' z) z := fun z =>
    (hasDerivAt_planeIntegral_height (hd 3) t z).sub
      (hasDerivAt_planeIntegral_height (hflux 2) t z)
  have cF' : Continuous F' :=
    (continuous_planeIntegral_height (continuous_partialDeriv (hd 3)) t).sub
      (continuous_planeIntegral_height (continuous_partialDeriv (hflux 2)) t)
  -- the equation of heat, averaged over a plane
  have mean : ∀ z ∈ Icc (0 : ℝ) 1, planeIntegral L₁ L₂ (partialDeriv 0 θ) t z = F' z := by
    intro z hz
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
      planeIntegral_partialDeriv_two (hflux 1) (pflux 1), zero_add, hF', sub_eq_add_neg]
  have cF : Continuous F := continuous_iff_continuousAt.2 fun z => (dF z).continuousAt
  have cr := continuous_twoLayerRamp 1 δ
  have i1 : IntervalIntegrable (fun z => z * F' z) volume 0 1 :=
    (continuous_id.mul cF').intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun z => (2 * δ)⁻¹ * (twoLayerRamp 1 δ z * F' z)) volume 0 1 :=
    (continuous_const.mul (cr.mul cF')).intervalIntegrable _ _
  have split : (∫ z in (0 : ℝ)..1, excess δ z * planeIntegral L₁ L₂ (partialDeriv 0 θ) t z)
      = (∫ z in (0 : ℝ)..1, z * F' z)
        - (2 * δ)⁻¹ * ∫ z in (0 : ℝ)..1, twoLayerRamp 1 δ z * F' z := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i1 i2]
    refine integral_congr fun z hz => ?_
    rw [uIcc_of_le zero_le_one] at hz
    rw [mean z hz, excess]
    ring
  have ibp : (∫ z in (0 : ℝ)..1, z * F' z) = F 1 - ∫ z in (0 : ℝ)..1, F z := by
    rw [integral_mul_deriv_eq_deriv_mul (u := fun z => z) (u' := fun _ => 1)
      (fun z _ => hasDerivAt_id' z) (fun z _ => dF z) intervalIntegrable_const
      (cF'.intervalIntegrable _ _)]
    simp only [one_mul, zero_mul, sub_zero]
  have cP : Continuous (planeIntegral L₁ L₂ (partialDeriv 3 θ) t) :=
    continuous_planeIntegral_height (hd 3).continuous t
  have cQ : Continuous (planeIntegral L₁ L₂ (fun x => θ x * u x 2) t) :=
    continuous_planeIntegral_height (hflux 2).continuous t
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
  rw [split, ibp, integral_twoLayerRamp_mul_deriv dF cF' hδ.le h2, Fsub, Fsub, Fsub, P0, eX]
  field_simp
  ring

/-- The background method: `(2/3) ∫u₃θ ≤ (1/(2δ) − 1) L₁L₂ − dΦ/dt`. -/
private theorem exists_hasDerivAt_backgroundFunctional
    (H : IsBoussinesqFlow Pr Ra L₁ L₂ S u θ p) (ht : t ∈ S) {δ : ℝ} (hδ : 0 < δ)
    (h2 : 2 * δ ≤ 1) (hRa : 0 < Ra) (hsq : δ ^ 2 * (3 * Ra) = 32) :
    ∃ Φ', HasDerivAt (backgroundFunctional Pr Ra L₁ L₂ δ u θ) Φ' t
      ∧ 2 / 3 * layerIntegral L₁ L₂ 1 (fun x => u x 2 * θ x) t + Φ'
        ≤ (1 / (2 * δ) - 1) * (L₁ * L₂) := by
  refine ⟨_, ((H.hasDerivAt_temperature_sq ht).sub
    ((H.hasDerivAt_excess ht hδ h2).const_mul 2)).add
    ((H.hasDerivAt_velocity_sq ht).div_const (3 * Ra)), ?_⟩
  have h := H.bracket ht hδ h2 hRa hsq
  set X := layerIntegral L₁ L₂ 1 (fun x => u x 2 * θ x) t
  set G := layerIntegral L₁ L₂ 1 (gradSq u) t
  set D := layerIntegral L₁ L₂ 1 (fun x => ∑ j : Fin 3, partialDeriv j.succ θ x ^ 2) t
  set J1 := (∫ z in (0 : ℝ)..δ, planeIntegral L₁ L₂ (fun x => u x 2 * θ x) t z)
    + ∫ z in (1 - δ)..1, planeIntegral L₁ L₂ (fun x => u x 2 * θ x) t z
  set J2 := (∫ z in (0 : ℝ)..δ, planeIntegral L₁ L₂ (partialDeriv 3 θ) t z)
    + ∫ z in (1 - δ)..1, planeIntegral L₁ L₂ (partialDeriv 3 θ) t z
  have e : 2 / 3 * X + (X - D - 2 * (X + (J2 - J1) / (2 * δ)) + (Ra * X - G) / (3 * Ra))
      = J1 / δ - J2 / δ - D - G / (3 * Ra) := by
    field_simp
    ring
  rw [e]
  linear_combination h

/-- The mean of `u₃θ` over `[0, T]`. -/
private theorem integral_flux_le (H : IsBoussinesqFlow Pr Ra L₁ L₂ (Icc 0 T) u θ p) (hT : 0 ≤ T)
    {δ : ℝ} (hδ : 0 < δ) (h2 : 2 * δ ≤ 1) (hRa : 0 < Ra) (hsq : δ ^ 2 * (3 * Ra) = 32) :
    2 / 3 * (∫ t in (0 : ℝ)..T, layerIntegral L₁ L₂ 1 (fun x => u x 2 * θ x) t)
        + backgroundFunctional Pr Ra L₁ L₂ δ u θ T
      ≤ (1 / (2 * δ) - 1) * (L₁ * L₂) * T + backgroundFunctional Pr Ra L₁ L₂ δ u θ 0 := by
  set X := layerIntegral L₁ L₂ 1 (fun x => u x 2 * θ x) with hX
  set Φ := backgroundFunctional Pr Ra L₁ L₂ δ u θ with hΦ
  set K := (1 / (2 * δ) - 1) * (L₁ * L₂) with hK
  have Xc : Continuous X := continuous_layerIntegral
    ((contDiff_pi.1 H.contDiff_velocity 2).continuous.mul H.contDiff_temperature.continuous)
  choose! Φ' hΦ' using fun s (hs : s ∈ Icc 0 T) =>
    H.exists_hasDerivAt_backgroundFunctional hs hδ h2 hRa hsq
  rw [← hX, ← hΦ, ← hK] at hΦ'
  have der : ∀ s ∈ Icc 0 T, HasDerivAt
      (fun s => Φ s + 2 / 3 * (∫ r in (0 : ℝ)..s, X r) - K * s) (Φ' s + 2 / 3 * X s - K) s := by
    intro s hs
    refine (((hΦ' s hs).1.add ((Xc.integral_hasStrictDerivAt 0 s).hasDerivAt.const_mul _)).sub
      ((hasDerivAt_id' s).const_mul K)).congr_deriv ?_
    rw [mul_one]
  have h := le_mul_exp_neg_of_hasDerivAt (c := 0) der (fun s hs => by
    rw [neg_zero, zero_mul]
    linear_combination (hΦ' s hs).2) (right_mem_Icc.2 hT)
  rw [neg_zero, zero_mul, exp_zero, mul_one, intervalIntegral.integral_same, mul_zero, mul_zero,
    add_zero, sub_zero] at h
  linear_combination h

private theorem functional_bounds (H : IsBoussinesqFlow Pr Ra L₁ L₂ S u θ p) {δ : ℝ} (hδ : 0 < δ)
    (h2 : 2 * δ ≤ 1) (hRa : 0 < Ra) (t : ℝ) :
    -(2 * (L₁ * L₂)) ≤ backgroundFunctional Pr Ra L₁ L₂ δ u θ t
      ∧ backgroundFunctional Pr Ra L₁ L₂ δ u θ t
        ≤ layerIntegral L₁ L₂ 1 (fun x => θ x ^ 2) t + 2 * (L₁ * L₂)
          + layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) t / (6 * Pr * Ra) := by
  have hL₁ := H.period_one_pos.le
  have hL₂ := H.period_two_pos.le
  have cθ := H.contDiff_temperature.continuous
  have cg : Continuous fun x : Event => excess δ (x 3) :=
    (continuous_excess δ).comp (continuous_apply 3)
  set W : ScalarField := fun x => 1 / 2 * θ x ^ 2 + -2 * (excess δ (x 3) * θ x) with hW
  have c1 : Continuous fun x => 1 / 2 * θ x ^ 2 := continuous_const.mul (cθ.pow 2)
  have c2 : Continuous fun x => -2 * (excess δ (x 3) * θ x) := continuous_const.mul (cg.mul cθ)
  have cW : Continuous W := c1.add c2
  have eg : (∫ z in (0 : ℝ)..1, excess δ z * planeIntegral L₁ L₂ θ t z)
      = layerIntegral L₁ L₂ 1 (fun x => excess δ (x 3) * θ x) t := by
    refine integral_congr fun z _ => ?_
    rw [← planeIntegral_const_mul]
    exact planeIntegral_congr fun x y => by rw [layerPoint_apply_three]
  have eW : 1 / 2 * layerIntegral L₁ L₂ 1 (fun x => θ x ^ 2) t
        - 2 * (∫ z in (0 : ℝ)..1, excess δ z * planeIntegral L₁ L₂ θ t z)
      = layerIntegral L₁ L₂ 1 W t := by
    rw [eg, hW, layerIntegral_add c1 c2, layerIntegral_const_mul, layerIntegral_const_mul]
    ring
  have const : ∀ a : ℝ, layerIntegral L₁ L₂ 1 (fun _ => a) t = L₁ * L₂ * a := fun a => by
    simp [layerIntegral, planeIntegral_const]
  have low : -(2 * (L₁ * L₂)) ≤ layerIntegral L₁ L₂ 1 W t := by
    have h := layerIntegral_mono (t := t) hL₁ hL₂ zero_le_one (f := fun _ => (-2 : ℝ))
      continuous_const cW fun x y z hz => by
        have g := abs_excess_le hδ h2 hz
        simp only [hW, layerPoint_apply_three]
        nlinarith [sq_nonneg (θ (layerPoint t x y z) - 2 * excess δ z)]
    rw [const] at h
    linear_combination h
  have up : layerIntegral L₁ L₂ 1 W t
      ≤ layerIntegral L₁ L₂ 1 (fun x => θ x ^ 2) t + 2 * (L₁ * L₂) := by
    have c3 : Continuous fun x => θ x ^ 2 + 2 := (cθ.pow 2).add continuous_const
    have h := layerIntegral_mono (t := t) hL₁ hL₂ zero_le_one cW c3 fun x y z hz => by
      have g := abs_excess_le hδ h2 hz
      simp only [hW, layerPoint_apply_three]
      nlinarith [sq_nonneg (θ (layerPoint t x y z) + 2 * excess δ z)]
    rw [layerIntegral_add (f := fun x => θ x ^ 2) (cθ.pow 2) continuous_const, const] at h
    linear_combination h
  have U0 : 0 ≤ layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) t :=
    layerIntegral_nonneg hL₁ hL₂ zero_le_one fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have eU : 1 / 2 * layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) t / Pr / (3 * Ra)
      = layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) t / (6 * Pr * Ra) := by
    have := H.prandtl_pos.ne'
    field_simp
    ring
  have q : 0 ≤ layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) t / (6 * Pr * Ra) :=
    div_nonneg U0 (mul_nonneg (mul_nonneg (by norm_num) H.prandtl_pos.le) hRa.le)
  unfold backgroundFunctional
  rw [eW, eU]
  exact ⟨by linarith, by linarith⟩

private theorem continuous_flux (H : IsBoussinesqFlow Pr Ra L₁ L₂ S u θ p) :
    Continuous (layerIntegral L₁ L₂ 1 fun x => u x 2 * θ x) :=
  continuous_layerIntegral
    ((contDiff_pi.1 H.contDiff_velocity 2).continuous.mul H.contDiff_temperature.continuous)

private theorem mean_nusselt_eq (H : IsBoussinesqFlow Pr Ra L₁ L₂ S u θ p) (hT : 0 < T) :
    (∫ t in (0 : ℝ)..T, nusselt L₁ L₂ u θ t) / T
      = 1 + (∫ t in (0 : ℝ)..T, layerIntegral L₁ L₂ 1 (fun x => u x 2 * θ x) t)
          / (L₁ * L₂) / T := by
  unfold nusselt
  rw [intervalIntegral.integral_add intervalIntegrable_const
      ((H.continuous_flux.div_const _).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_div, sub_zero, smul_eq_mul,
    mul_one, add_div, div_self hT.ne']

/-- **The bound on the heat transport**: for `Ra ≥ 128/3` and every Prandtl number the mean of the
Nusselt number over `[0, T]` is at most `(3√3/(16√2))√Ra − ½` plus a term that decays like `1/T`,
given by the initial data. -/
theorem mean_nusselt_le (H : IsBoussinesqFlow Pr Ra L₁ L₂ (Icc 0 T) u θ p) (hT : 0 < T)
    (hRa : 128 / 3 ≤ Ra) :
    (∫ t in (0 : ℝ)..T, nusselt L₁ L₂ u θ t) / T
      ≤ 3 * √3 / (16 * √2) * √Ra - 1 / 2
        + (6 + 3 * (layerIntegral L₁ L₂ 1 (fun x => θ x ^ 2) 0
              + layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) 0 / (6 * Pr * Ra))
            / (2 * (L₁ * L₂))) / T := by
  have Ra0 : 0 < Ra := lt_of_lt_of_le (by norm_num) hRa
  have A0 : 0 < L₁ * L₂ := mul_pos H.period_one_pos H.period_two_pos
  set δ := √(32 / (3 * Ra)) with hδdef
  have hδ : 0 < δ := sqrt_pos.2 (by positivity)
  have hsq : δ ^ 2 * (3 * Ra) = 32 := by
    rw [hδdef, sq_sqrt (by positivity), div_mul_cancel₀]
    positivity
  have h2 : 2 * δ ≤ 1 := by
    have : δ ≤ 1 / 2 := by
      rw [hδdef, sqrt_le_left (by norm_num), div_le_iff₀ (by positivity)]
      linear_combination (3 / 4 : ℝ) * hRa
    linear_combination 2 * this
  have val : 3 / (4 * δ) = 3 * √3 / (16 * √2) * √Ra := by
    have s32 : √32 = 4 * √2 := by
      rw [show (32 : ℝ) = 4 ^ 2 * 2 by norm_num, sqrt_mul (by positivity),
        sqrt_sq (by norm_num)]
    have e : δ = 4 * √2 / (√3 * √Ra) := by
      rw [hδdef, sqrt_div (by norm_num), s32, sqrt_mul (by norm_num)]
    have s2 : (0 : ℝ) < √2 := by positivity
    have s3 : (0 : ℝ) < √3 := by positivity
    have sR : 0 < √Ra := sqrt_pos.2 Ra0
    rw [e]
    field_simp
    ring
  have key := H.integral_flux_le hT.le hδ h2 Ra0 hsq
  have lo := (H.functional_bounds hδ h2 Ra0 T).1
  have hi := (H.functional_bounds hδ h2 Ra0 0).2
  rw [H.mean_nusselt_eq hT, ← val]
  set I := ∫ t in (0 : ℝ)..T, layerIntegral L₁ L₂ 1 (fun x => u x 2 * θ x) t
  set N := layerIntegral L₁ L₂ 1 (fun x => θ x ^ 2) 0
    + layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) 0 / (6 * Pr * Ra) with hN
  have I_le : I ≤ 3 / 2 * ((1 / (2 * δ) - 1) * (L₁ * L₂) * T + N + 4 * (L₁ * L₂)) := by
    rw [hN]
    linear_combination (3 / 2 : ℝ) * key + (3 / 2 : ℝ) * lo + (3 / 2 : ℝ) * hi
  have rhs : 3 / (4 * δ) - 1 / 2 + (6 + 3 * N / (2 * (L₁ * L₂))) / T
      = 1 + 3 / 2 * ((1 / (2 * δ) - 1) * (L₁ * L₂) * T + N + 4 * (L₁ * L₂))
        / (L₁ * L₂) / T := by
    have := H.period_one_pos.ne'
    have := H.period_two_pos.ne'
    have := hT.ne'
    field_simp
    ring
  rw [rhs]
  gcongr

/-- The mean heat flux is at least that of conduction, up to a term that decays like `1/T`:
`⟨Nu⟩ ≥ 1 − ∫|u(0)|²/(2 Pr Ra L₁L₂ T)`. -/
theorem le_mean_nusselt (H : IsBoussinesqFlow Pr Ra L₁ L₂ (Icc 0 T) u θ p) (hT : 0 < T)
    (hRa : 0 < Ra) :
    1 - layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) 0 / (2 * Pr * Ra * (L₁ * L₂)) / T
      ≤ (∫ t in (0 : ℝ)..T, nusselt L₁ L₂ u θ t) / T := by
  have hPr := H.prandtl_pos
  have A0 : 0 < L₁ * L₂ := mul_pos H.period_one_pos H.period_two_pos
  set X := layerIntegral L₁ L₂ 1 (fun x => u x 2 * θ x) with hX
  set K : ℝ → ℝ := fun s =>
    1 / 2 * layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) s / Pr with hK
  have Xc : Continuous X := H.continuous_flux
  have der : ∀ s ∈ Icc 0 T, HasDerivAt (fun s => K s - Ra * ∫ r in (0 : ℝ)..s, X r)
      (-layerIntegral L₁ L₂ 1 (gradSq u) s) s := by
    intro s hs
    refine ((H.hasDerivAt_velocity_sq hs).sub
      ((Xc.integral_hasStrictDerivAt 0 s).hasDerivAt.const_mul Ra)).congr_deriv ?_
    rw [hX]
    ring
  have h := le_mul_exp_neg_of_hasDerivAt (c := 0) der (fun s _ => by
    rw [neg_zero, zero_mul, neg_nonpos]
    exact layerIntegral_nonneg H.period_one_pos.le H.period_two_pos.le zero_le_one
      (gradSq_nonneg u)) (right_mem_Icc.2 hT.le)
  rw [neg_zero, zero_mul, exp_zero, mul_one, intervalIntegral.integral_same, mul_zero,
    sub_zero] at h
  have KT : 0 ≤ K T := div_nonneg (mul_nonneg (by norm_num)
    (layerIntegral_nonneg H.period_one_pos.le H.period_two_pos.le zero_le_one fun _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)) hPr.le
  have I : -(K 0 / Ra) ≤ ∫ r in (0 : ℝ)..T, X r := by
    rw [neg_le, le_div_iff₀ hRa]
    linear_combination h + KT
  rw [H.mean_nusselt_eq hT]
  have e : layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) 0 / (2 * Pr * Ra * (L₁ * L₂))
      = K 0 / Ra / (L₁ * L₂) := by
    have := hPr.ne'
    have := hRa.ne'
    have := H.period_one_pos.ne'
    have := H.period_two_pos.ne'
    simp only [hK]
    field_simp
  rw [e, sub_eq_add_neg, ← neg_div, ← neg_div]
  gcongr

/-- For a solution for all times the mean Nusselt number is in the limit at most
`(3√3/(16√2))√Ra − ½`. -/
theorem limsup_mean_nusselt_le (H : IsBoussinesqFlow Pr Ra L₁ L₂ (Ici 0) u θ p)
    (hRa : 128 / 3 ≤ Ra) :
    limsup (fun T => (∫ t in (0 : ℝ)..T, nusselt L₁ L₂ u θ t) / T) atTop
      ≤ 3 * √3 / (16 * √2) * √Ra - 1 / 2 := by
  have Ra0 : 0 < Ra := lt_of_lt_of_le (by norm_num) hRa
  set B := 3 * √3 / (16 * √2) * √Ra - 1 / 2
  set C := 6 + 3 * (layerIntegral L₁ L₂ 1 (fun x => θ x ^ 2) 0
      + layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) 0 / (6 * Pr * Ra))
    / (2 * (L₁ * L₂))
  set C' := layerIntegral L₁ L₂ 1 (fun x => ∑ i : Fin 3, u x i ^ 2) 0 / (2 * Pr * Ra * (L₁ * L₂))
  have lim : Tendsto (fun T : ℝ => B + C / T) atTop (nhds B) := by
    simpa using (tendsto_const_nhds (x := B)).add (Tendsto.const_div_atTop tendsto_id C)
  have lim' : Tendsto (fun T : ℝ => 1 - C' / T) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (Tendsto.const_div_atTop tendsto_id C')
  have mono : ∀ T : ℝ, IsBoussinesqFlow Pr Ra L₁ L₂ (Icc 0 T) u θ p := fun T =>
    H.mono (Icc_subset_Ici_self : Icc (0 : ℝ) T ⊆ Ici 0)
  have le : ∀ᶠ T in atTop, (∫ t in (0 : ℝ)..T, nusselt L₁ L₂ u θ t) / T ≤ B + C / T := by
    filter_upwards [eventually_gt_atTop 0] with T hT
    exact (mono T).mean_nusselt_le hT hRa
  have ge : ∀ᶠ T in atTop, 0 ≤ (∫ t in (0 : ℝ)..T, nusselt L₁ L₂ u θ t) / T := by
    filter_upwards [eventually_gt_atTop 0,
      lim'.eventually (eventually_ge_nhds zero_lt_one)] with T hT h
    exact h.trans ((mono T).le_mean_nusselt hT Ra0)
  exact (limsup_le_limsup le (isCoboundedUnder_le_of_eventually_le _ ge)
    lim.isBoundedUnder_le).trans_eq lim.limsup_eq

end IsBoussinesqFlow

end PhysicsMath.FluidDynamics.Convection
