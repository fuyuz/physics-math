module

public import PhysicsMath.Mathematics.ProductRule
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import PhysicsMath.FluidDynamics.ShearFlows.Couette
public import PhysicsMath.Mathematics.BoundaryLayers

/-!
# The background method for the flow between two plates

The flow is split as `v = φ(x₃) e₁ + w`, where `φ` rises from `0` to `U` in two layers of width
`δ = 4√2 ν/U` at the plates. Then
`ν‖∇v‖² = ν∫φ'² − (ν‖∇w‖² + 2∫φ' w₁w₃) − d/dt ‖w‖²`,
and the bracket is not negative since `w₁` and `w₃` vanish at the plates. The bounds that follow
are in `DoeringConstantin.lean`.

## Physical assumptions
Those of `IsCouetteFlow`.

## Main definitions
- `couetteBackground U ν h`, `backgroundDeviation`: `∫ |v − φ e₁|²`

## Main results
- `IsCouetteFlow.deriv_deviation_le`

## Identity
`IsCouetteFlow.hasDerivAt_backgroundDeviation` is the identity of the method for any width of the
layers; `deriv_deviation_le` chooses the width and fixes the sign.

## References
- C. R. Doering, P. Constantin, *Variational bounds on energy dissipation in incompressible flows:
  Shear flow*, Phys. Rev. E **49**, 4087 (1994)
-/

@[expose] public section

open MeasureTheory Set Real PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
  PhysicsMath.FluidDynamics.Viscous PhysicsMath.FluidDynamics.Layers

namespace PhysicsMath.FluidDynamics.ShearFlows

/-- The **background flow**: it rises from `0` to `U` in the two layers of width `4√2 ν/U` at the
plates and is `U/2` between them. -/
noncomputable def couetteBackground (U ν h z : ℝ) : ℝ :=
  U / (2 * (4 * √2 * ν / U)) * twoLayerRamp h (4 * √2 * ν / U) z

/-- `∫ |v − φ(x₃) e₁|²`, the distance from the profile `φ`. -/
noncomputable def backgroundDeviation (L₁ L₂ h : ℝ) (φ : ℝ → ℝ) (v : VectorField) (t : ℝ) : ℝ :=
  layerIntegral L₁ L₂ h (fun x => (v x 0 - φ (x 3)) ^ 2 + v x 1 ^ 2 + v x 2 ^ 2) t

theorem continuous_couetteBackground (U ν h : ℝ) : Continuous (couetteBackground U ν h) :=
  continuous_const.mul (continuous_twoLayerRamp _ _)

/-- `∫ |v − φ e₁|² = ∫ |v|² − 2 ∫ φ (∫∫ v₁) + L₁L₂ ∫ φ²`. -/
private theorem backgroundDeviation_eq {L₁ L₂ h : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ)
    {v : VectorField} (hv : Continuous v) (t : ℝ) :
    backgroundDeviation L₁ L₂ h φ v t
      = layerIntegral L₁ L₂ h (fun x => ∑ i : Fin 3, v x i ^ 2) t
        - 2 * (∫ z in (0 : ℝ)..h, φ z * planeIntegral L₁ L₂ (fun x => v x 0) t z)
        + layerIntegral L₁ L₂ h (fun x => φ (x 3) ^ 2) t := by
  have hvc : ∀ j, Continuous fun x => v x j := fun j => (continuous_apply j).comp hv
  have hφ3 : Continuous fun x : Event => φ (x 3) := hφ.comp (continuous_apply 3)
  have c1 : Continuous fun x => ∑ i : Fin 3, v x i ^ 2 :=
    continuous_finsetSum _ fun i _ => (hvc i).pow 2
  have c2 : Continuous fun x => φ (x 3) * v x 0 := hφ3.mul (hvc 0)
  have c3 : Continuous fun x => (-2) * (φ (x 3) * v x 0) := continuous_const.mul c2
  have c4 : Continuous fun x : Event => φ (x 3) ^ 2 := hφ3.pow 2
  have c13 : Continuous fun x => (∑ i : Fin 3, v x i ^ 2) + (-2) * (φ (x 3) * v x 0) := c1.add c3
  have e : (∫ z in (0 : ℝ)..h, φ z * planeIntegral L₁ L₂ (fun x => v x 0) t z)
      = layerIntegral L₁ L₂ h (fun x => φ (x 3) * v x 0) t :=
    intervalIntegral.integral_congr fun z _ =>
      (planeIntegral_mul_left (c := fun x => φ (x 3)) fun _ _ => rfl).symm
  have split : (fun x => (v x 0 - φ (x 3)) ^ 2 + v x 1 ^ 2 + v x 2 ^ 2)
      = fun x => (∑ i : Fin 3, v x i ^ 2) + (-2) * (φ (x 3) * v x 0) + φ (x 3) ^ 2 := by
    funext x
    rw [Fin.sum_univ_three]
    ring
  rw [e, backgroundDeviation, split, layerIntegral_add c13 c4, layerIntegral_add c1 c3,
    layerIntegral_const_mul]
  ring

theorem backgroundDeviation_nonneg {L₁ L₂ h : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hh : 0 ≤ h)
    (φ : ℝ → ℝ) (v : VectorField) (t : ℝ) : 0 ≤ backgroundDeviation L₁ L₂ h φ v t :=
  layerIntegral_nonneg hL₁ hL₂ hh fun _ => by positivity

namespace IsCouetteFlow

variable {lam mu ρ₀ h L₁ L₂ U : ℝ} {S : Set ℝ} {v : VectorField} {p : ScalarField}

/-- The equation of motion averaged over a cross-section:
`∫∫ ∂ₜv₁ = ∂₃ (ν ∫∫ ∂₃v₁ − ∫∫ v₃v₁)`. -/
private theorem planeIntegral_time (H : IsCouetteFlow lam mu ρ₀ h L₁ L₂ U S v p) {t : ℝ}
    (ht : t ∈ S) {z : ℝ} (hz : z ∈ Icc 0 h) :
    planeIntegral L₁ L₂ (partialDeriv 0 fun y => v y 0) t z
      = -planeIntegral L₁ L₂ (partialDeriv 3 fun y => v y 2 * v y 0) t z
        + mu / ρ₀ * planeIntegral L₁ L₂ (partialDeriv 3 (partialDeriv 3 fun y => v y 0)) t z := by
  have hv := H.contDiff_velocity
  have hvj : ∀ j, ContDiff ℝ 2 fun y => v y j := contDiff_pi.1 hv
  have hv1 : ∀ j, ContDiff ℝ 1 fun y => v y j := fun j => (hvj j).of_le one_le_two
  have pv : ∀ j : Fin 3, IsCellPeriodic L₁ L₂ fun y => v y j := fun j =>
    H.periodic_velocity.comp fun w => w j
  have hprod : ∀ j, ContDiff ℝ 1 fun y => v y j * v y 0 := fun j => (hv1 j).mul (hv1 0)
  have pprod : ∀ j : Fin 3, IsCellPeriodic L₁ L₂ fun y => v y j * v y 0 := fun j =>
    (pv j).mul (pv 0)
  have hd : ∀ κ : Fin 4, ContDiff ℝ 1 (partialDeriv κ fun y => v y 0) := fun _ =>
    contDiff_partialDeriv (n := 1) (hvj 0)
  have c1 : ∀ j : Fin 3, ∀ κ : Fin 4, Continuous (partialDeriv κ fun y => v y j * v y 0) :=
    fun j _ => continuous_partialDeriv (hprod j)
  have c2 : ∀ κ : Fin 4, Continuous (partialDeriv κ (partialDeriv κ fun y => v y 0)) :=
    fun κ => continuous_partialDeriv (hd κ)
  have cp : Continuous (partialDeriv 1 p) := continuous_partialDeriv H.contDiff_pressure
  set ν := mu / ρ₀ with hν
  -- the equation at the points of the cross-section
  set R : ScalarField := fun q =>
    (((-1) * partialDeriv 1 (fun y => v y 0 * v y 0) q
        + (-1) * partialDeriv 2 (fun y => v y 1 * v y 0) q)
        + (-1) * partialDeriv 3 (fun y => v y 2 * v y 0) q)
      + (-ρ₀⁻¹) * partialDeriv 1 p q
      + ((ν * partialDeriv 1 (partialDeriv 1 fun y => v y 0) q
        + ν * partialDeriv 2 (partialDeriv 2 fun y => v y 0) q)
        + ν * partialDeriv 3 (partialDeriv 3 fun y => v y 0) q) with hR
  have pt : ∀ x y, partialDeriv 0 (fun y => v y 0) (layerPoint t x y z)
      = R (layerPoint t x y z) := by
    intro x y
    have hns := H.toIsLayerFlow.navierStokes ht x y hz 0
    have h0 := H.div_eq_zero ht x y z hz
    set q := layerPoint t x y z with hq
    have e0 : (0 : Fin 3).succ = 1 := rfl
    have e1 : (1 : Fin 3).succ = 2 := rfl
    have e2 : (2 : Fin 3).succ = 3 := rfl
    have prod : ∀ (j : Fin 3) (κ : Fin 4), partialDeriv κ (fun y => v y j * v y 0) q
        = partialDeriv κ (fun y => v y j) q * v q 0
          + v q j * partialDeriv κ (fun y => v y 0) q := by
      intro j κ
      exact partialDeriv_mul ((hv1 j).differentiable one_ne_zero q)
        ((hv1 0).differentiable one_ne_zero q)
    simp only [materialDeriv, spatialDiv, spatialLaplacian, Fin.sum_univ_three, e0, e1, e2,
      Pi.zero_apply, add_zero, ← hν] at hns h0
    simp only [hR]
    rw [prod, prod, prod]
    linear_combination hns + v q 0 * h0
  have a1 : Continuous fun x => (-1) * partialDeriv 1 (fun y => v y 0 * v y 0) x :=
    continuous_const.mul (c1 0 1)
  have a2 : Continuous fun x => (-1) * partialDeriv 2 (fun y => v y 1 * v y 0) x :=
    continuous_const.mul (c1 1 2)
  have a3 : Continuous fun x => (-1) * partialDeriv 3 (fun y => v y 2 * v y 0) x :=
    continuous_const.mul (c1 2 3)
  have a4 : Continuous fun x => (-ρ₀⁻¹) * partialDeriv 1 p x := continuous_const.mul cp
  have a5 : Continuous fun x => ν * partialDeriv 1 (partialDeriv 1 fun y => v y 0) x :=
    continuous_const.mul (c2 1)
  have a6 : Continuous fun x => ν * partialDeriv 2 (partialDeriv 2 fun y => v y 0) x :=
    continuous_const.mul (c2 2)
  have a7 : Continuous fun x => ν * partialDeriv 3 (partialDeriv 3 fun y => v y 0) x :=
    continuous_const.mul (c2 3)
  have a12 := a1.fun_add a2
  have a123 := a12.fun_add a3
  have a1234 := a123.fun_add a4
  have a56 := a5.fun_add a6
  have a567 := a56.fun_add a7
  rw [planeIntegral_congr (g := R) pt, hR, planeIntegral_add a1234 a567, planeIntegral_add a123 a4,
    planeIntegral_add a12 a3, planeIntegral_add a1 a2, planeIntegral_add a56 a7,
    planeIntegral_add a5 a6]
  simp only [planeIntegral_const_mul]
  rw [planeIntegral_partialDeriv_one (hprod 0) (pprod 0),
    planeIntegral_partialDeriv_two (hprod 1) (pprod 1),
    planeIntegral_partialDeriv_one H.contDiff_pressure H.periodic_pressure,
    planeIntegral_partialDeriv_one (hd 1) ((pv 0).partialDeriv 1),
    planeIntegral_partialDeriv_two (hd 2) ((pv 0).partialDeriv 2)]
  ring

/-- **The identity of the background method** for the profile with two layers of thickness `δ`:
`d/dt ∫|v − φe₁|² = (U/δ) J(ν ∂₃v̄₁ − v̄₃v̄₁) − 2ν ∫|∇v|²`, where `J` is the integral over the two
layers and the bars denote integrals over a cross-section. -/
theorem hasDerivAt_backgroundDeviation (H : IsCouetteFlow lam mu ρ₀ h L₁ L₂ U S v p) {t : ℝ}
    (ht : t ∈ S) {δ : ℝ} (hδ0 : 0 < δ) (h2δ : 2 * δ ≤ h) :
    HasDerivAt (backgroundDeviation L₁ L₂ h (fun z => U / (2 * δ) * twoLayerRamp h δ z) v)
      (U / δ * ((∫ z in (0 : ℝ)..δ,
              (-planeIntegral L₁ L₂ (fun y => v y 2 * v y 0) t z
                + mu / ρ₀ * planeIntegral L₁ L₂ (partialDeriv 3 fun y => v y 0) t z))
            + ∫ z in (h - δ)..h,
              (-planeIntegral L₁ L₂ (fun y => v y 2 * v y 0) t z
                + mu / ρ₀ * planeIntegral L₁ L₂ (partialDeriv 3 fun y => v y 0) t z))
        - 2 * (mu / ρ₀) * layerIntegral L₁ L₂ h (gradSq v) t) t := by
  have hh := H.height_pos
  have hρ := H.density_pos
  set ν := mu / ρ₀ with hν
  set c := U / (2 * δ) with hc
  set φ : ℝ → ℝ := fun z => c * twoLayerRamp h δ z with hφ
  have hφc : Continuous φ := continuous_const.mul (continuous_twoLayerRamp _ _)
  have hv := H.contDiff_velocity
  have hvj : ∀ j, ContDiff ℝ 2 fun y => v y j := contDiff_pi.1 hv
  have hv1 : ∀ j, ContDiff ℝ 1 fun y => v y j := fun j => (hvj j).of_le one_le_two
  have hd3 : ContDiff ℝ 1 (partialDeriv 3 fun y => v y 0) := contDiff_partialDeriv (n := 1) (hvj 0)
  have hG : ContDiff ℝ 1 fun y => v y 2 * v y 0 := (hv1 2).mul (hv1 0)
  -- the cross-section averages
  set G : ℝ → ℝ := planeIntegral L₁ L₂ (fun y => v y 2 * v y 0) t with hGdef
  set F' : ℝ → ℝ := planeIntegral L₁ L₂ (partialDeriv 3 fun y => v y 0) t with hFdef
  have Gtop : G h = 0 := by
    rw [hGdef, planeIntegral_congr (g := fun _ => 0) fun x y => by
      rw [H.normal_upper ht, zero_mul], planeIntegral_const, mul_zero]
  set D := layerIntegral L₁ L₂ h (gradSq v) t with hD
  -- the derivative of `∫ φ ∫∫ v₁`
  have hcross := hasDerivAt_integral_mul_planeIntegral (L₁ := L₁) (L₂ := L₂) hφc (hv1 0) 0 h t
  have hcrossval : (∫ z in (0 : ℝ)..h,
      φ z * planeIntegral L₁ L₂ (partialDeriv 0 fun y => v y 0) t z)
      = ν * U * F' h - c * ((∫ z in (0 : ℝ)..δ, (-G z + ν * F' z))
          + ∫ z in (h - δ)..h, (-G z + ν * F' z)) := by
    set K' : ℝ → ℝ := fun z => -planeIntegral L₁ L₂ (partialDeriv 3 fun y => v y 2 * v y 0) t z
      + ν * planeIntegral L₁ L₂ (partialDeriv 3 (partialDeriv 3 fun y => v y 0)) t z with hK'
    have hK : ∀ z, HasDerivAt (fun z => -G z + ν * F' z) (K' z) z := fun z =>
      (hasDerivAt_planeIntegral_height hG t z).neg.add
        ((hasDerivAt_planeIntegral_height hd3 t z).const_mul ν)
    have K'c : Continuous K' :=
      (continuous_planeIntegral_height (continuous_partialDeriv hG) t).neg.add
        (continuous_const.mul (continuous_planeIntegral_height (continuous_partialDeriv hd3) t))
    have e : (∫ z in (0 : ℝ)..h, φ z * planeIntegral L₁ L₂ (partialDeriv 0 fun y => v y 0) t z)
        = c * ∫ z in (0 : ℝ)..h, twoLayerRamp h δ z * K' z := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [uIcc_of_le hh.le] at hz
      rw [H.planeIntegral_time ht hz, hK', hφ, mul_assoc]
    rw [e, integral_twoLayerRamp_mul_deriv hK K'c hδ0.le h2δ, Gtop, neg_zero, zero_add]
    have : c * (2 * δ) = U := by
      rw [hc]
      field_simp
    linear_combination (ν * F' h) * this
  have henergy : HasDerivAt
      (fun s => layerIntegral L₁ L₂ h (fun x => ∑ i : Fin 3, v x i ^ 2) s)
      (2 * (ν * U * F' h - ν * D)) t := by
    have h1 := (H.hasDerivAt_energy ht).const_mul (2 / ρ₀)
    have e : ∀ a : ℝ, 2 / ρ₀ * (ρ₀ / 2 * a) = a := fun a => by field_simp
    simp only [e] at h1
    refine h1.congr_deriv ?_
    rw [hν, hFdef, ← hD]
    field_simp
  have e : backgroundDeviation L₁ L₂ h φ v = fun s =>
      layerIntegral L₁ L₂ h (fun x => ∑ i : Fin 3, v x i ^ 2) s
        - 2 * (∫ z in (0 : ℝ)..h, φ z * planeIntegral L₁ L₂ (fun x => v x 0) s z)
        + layerIntegral L₁ L₂ h (fun x => φ (x 3) ^ 2) 0 :=
    funext fun s => by
      rw [backgroundDeviation_eq hφc hv.continuous]
      rfl
  rw [e]
  refine ((henergy.sub (hcross.const_mul 2)).add_const _).congr_deriv ?_
  have e' : U / δ = 2 * c := by
    rw [hc]
    field_simp
  rw [hcrossval, e']
  ring

/-- **The identity of the background method** and the sign of its bracket: for `Re ≥ 8√2`,
`d/dt ∫|v − φe₁|² ≤ L₁L₂ U³/(8√2) − ν ∫|∇v|²`. -/
theorem deriv_deviation_le (H : IsCouetteFlow lam mu ρ₀ h L₁ L₂ U S v p) {t : ℝ}
    (ht : t ∈ S) (hRe : 8 * √2 ≤ U * h / (mu / ρ₀)) :
    ∃ W' : ℝ, HasDerivAt (backgroundDeviation L₁ L₂ h (couetteBackground U (mu / ρ₀) h) v) W' t
      ∧ W' ≤ L₁ * L₂ * (U ^ 3 / (8 * √2))
        - mu / ρ₀ * layerIntegral L₁ L₂ h (gradSq v) t := by
  have hh := H.height_pos
  have hU := H.speed_pos
  have hρ := H.density_pos
  have hmu := H.viscosity_pos
  have hL₁ := H.period_one_pos.le
  have hL₂ := H.period_two_pos.le
  set ν := mu / ρ₀ with hν
  have hν0 : 0 < ν := div_pos hmu hρ
  have s2 : (0 : ℝ) < √2 := by positivity
  have ss : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  set δ := 4 * √2 * ν / U with hδ
  have hδ0 : 0 < δ := by positivity
  have h2δ : 2 * δ ≤ h := by
    rw [le_div_iff₀ hν0] at hRe
    have : 2 * δ = 8 * √2 * ν / U := by
      rw [hδ]
      ring
    rw [this, div_le_iff₀ hU]
    linarith
  set c := U / (2 * δ) with hc
  have hv := H.contDiff_velocity
  have hvj : ∀ j, ContDiff ℝ 2 fun y => v y j := contDiff_pi.1 hv
  have hv1 : ∀ j, ContDiff ℝ 1 fun y => v y j := fun j => (hvj j).of_le one_le_two
  have hd3 : ContDiff ℝ 1 (partialDeriv 3 fun y => v y 0) := contDiff_partialDeriv (n := 1) (hvj 0)
  have hG : ContDiff ℝ 1 fun y => v y 2 * v y 0 := (hv1 2).mul (hv1 0)
  set G : ℝ → ℝ := planeIntegral L₁ L₂ (fun y => v y 2 * v y 0) t with hGdef
  set F' : ℝ → ℝ := planeIntegral L₁ L₂ (partialDeriv 3 fun y => v y 0) t with hFdef
  have Gc : Continuous G := continuous_planeIntegral_height hG.continuous t
  have F'c : Continuous F' := continuous_planeIntegral_height hd3.continuous t
  set D := layerIntegral L₁ L₂ h (gradSq v) t with hD
  refine ⟨_, H.hasDerivAt_backgroundDeviation ht hδ0 h2δ, ?_⟩
  rw [← hGdef, ← hFdef, ← hν, ← hD]
  -- the parts in the two layers
  set w₃ : ScalarField := fun x => v x 2 with hw₃
  set fb : ScalarField := fun x => v x 0 - c * x 3 with hfb
  set ft : ScalarField := fun x => v x 0 - U + c * (h - x 3) with hft
  have h3 : ContDiff ℝ 1 fun x : Event => x 3 := contDiff_pi.1 contDiff_id (3 : Fin 4)
  have cfb : ContDiff ℝ 1 fb := (hv1 0).sub (contDiff_const.mul h3)
  have cft : ContDiff ℝ 1 ft :=
    ((hv1 0).sub contDiff_const).add (contDiff_const.mul (contDiff_const.sub h3))
  have d3 : ∀ x : Event, DifferentiableAt ℝ (fun y : Event => y 3) x := fun x =>
    h3.differentiable one_ne_zero x
  have e3 : ∀ x : Event, partialDeriv 3 (fun y : Event => y 3) x = 1 := fun x => by
    rw [partialDeriv_coord, Pi.single_eq_same]
  have dfb : partialDeriv 3 fb = fun x => partialDeriv 3 (fun y => v y 0) x - c := by
    funext x
    rw [hfb, partialDeriv_sub ((hv1 0).differentiable one_ne_zero x) ((d3 x).const_mul c),
      partialDeriv_const_mul c (d3 x), e3, mul_one]
  have dft : partialDeriv 3 ft = fun x => partialDeriv 3 (fun y => v y 0) x - c := by
    funext x
    have d0 := (hv1 0).differentiable one_ne_zero x
    have dh : DifferentiableAt ℝ (fun y : Event => h - y 3) x := (d3 x).const_sub h
    rw [hft, partialDeriv_add (d0.sub_const U) (dh.const_mul c),
      partialDeriv_sub d0 (differentiableAt_const _), partialDeriv_const_mul c dh,
      partialDeriv_sub (differentiableAt_const _) (d3 x), partialDeriv_const, partialDeriv_const,
      e3]
    ring
  -- the mean of `v₃` vanishes, so the background drops out of the products
  have mean3 : ∀ z ∈ Icc 0 h, planeIntegral L₁ L₂ w₃ t z = 0 := fun z hz =>
    planeIntegral_normal_eq_zero (hv.of_le one_le_two) H.periodic_velocity (H.div_eq_zero ht)
      (H.normal_lower ht) hz
  have prod : ∀ (f : ScalarField) (g : ℝ → ℝ), ContDiff ℝ 1 f →
      (∀ x y z, f (layerPoint t x y z) = v (layerPoint t x y z) 0 - g z) →
      ∀ z ∈ Icc 0 h, planeIntegral L₁ L₂ (fun x => f x * w₃ x) t z = G z := by
    intro f g hf hfg z hz
    have cG : Continuous fun x => w₃ x * v x 0 := hG.continuous
    have c3 : Continuous fun x => (-g z) * w₃ x := continuous_const.mul (hv1 2).continuous
    rw [planeIntegral_congr (g := fun x => w₃ x * v x 0 + (-g z) * w₃ x) fun x y => by
        rw [hfg]
        ring,
      planeIntegral_add cG c3, planeIntegral_const_mul, mean3 z hz, mul_zero, add_zero]
  set s : ℝ := √2 / 2 with hs
  have hs0 : 0 < s := by positivity
  set A : ℝ → ℝ := planeIntegral L₁ L₂ (fun x => (partialDeriv 3 (fun y => v y 0) x - c) ^ 2) t
    with hA
  set B : ℝ → ℝ := planeIntegral L₁ L₂ (fun x => partialDeriv 3 w₃ x ^ 2) t with hB
  have cA : Continuous fun x => (partialDeriv 3 (fun y => v y 0) x - c) ^ 2 :=
    (hd3.continuous.sub continuous_const).pow 2
  have cB : Continuous fun x => partialDeriv 3 w₃ x ^ 2 := (continuous_partialDeriv (hv1 2)).pow 2
  have layer : ∀ (a b : ℝ) (f : ScalarField), ContDiff ℝ 1 f → a ≤ b → b - a = δ → 0 ≤ a →
      b ≤ h → ((∀ x y, f (layerPoint t x y a) = 0 ∧ w₃ (layerPoint t x y a) = 0)
        ∨ ∀ x y, f (layerPoint t x y b) = 0 ∧ w₃ (layerPoint t x y b) = 0) →
      (∀ z ∈ Icc a b, planeIntegral L₁ L₂ (fun x => f x * w₃ x) t z = G z) →
      partialDeriv 3 f = (fun x => partialDeriv 3 (fun y => v y 0) x - c) →
      U / δ * |∫ z in a..b, G z| ≤ ν * ((∫ z in a..b, A z) + 2 * ∫ z in a..b, B z) := by
    intro a b f hf hab hba ha hb h0 hfG hdf
    have key := abs_integral_planeIntegral_mul_le hL₁ hL₂ hf (hv1 2) hab h0 hs0
    rw [intervalIntegral.integral_congr (g := G) (fun z hz => by
      rw [uIcc_of_le hab] at hz
      exact hfG z hz), hdf, hba] at key
    refine (mul_le_mul_of_nonneg_left key (div_nonneg hU.le hδ0.le)).trans_eq ?_
    have e1 : U / δ * (δ ^ 2 / 4) * s = ν := by
      rw [hδ, hs]
      field_simp
      linear_combination ss
    have e2 : U / δ * (δ ^ 2 / 4) * s⁻¹ = 2 * ν := by
      rw [hδ, hs]
      field_simp
    linear_combination (∫ z in a..b, A z) * e1 + (∫ z in a..b, B z) * e2
  have bot := layer 0 δ fb cfb hδ0.le (sub_zero δ) le_rfl (by linarith)
    (Or.inl fun x y => ⟨by
      simp only [hfb, H.lower.layerPoint ht, layerPoint_apply_three]
      simp, H.normal_lower ht x y⟩)
    (fun z hz => prod fb (fun z => c * z) cfb (fun _ _ _ => rfl) z ⟨hz.1, hz.2.trans (by linarith)⟩)
    dfb
  have top := layer (h - δ) h ft cft (by linarith) (by ring) (by linarith) le_rfl
    (Or.inr fun x y => ⟨by
      simp only [hft, H.upper.layerPoint ht, layerPoint_apply_three]
      simp, H.normal_upper ht x y⟩)
    (fun z hz => prod ft (fun z => U - c * (h - z)) cft
      (fun _ _ _ => by
        simp only [hft, layerPoint_apply_three]
        ring) z ⟨le_trans (by linarith) hz.1, hz.2⟩)
    dft
  -- the gradient controls `A` and `B`
  have cd2 : Continuous fun x => partialDeriv 3 (fun y => v y 0) x ^ 2 := hd3.continuous.pow 2
  have cB2 : Continuous fun x => 2 * partialDeriv 3 w₃ x ^ 2 := continuous_const.mul cB
  set P : ℝ → ℝ := planeIntegral L₁ L₂ (fun x => partialDeriv 3 (fun y => v y 0) x ^ 2) t with hP
  have Pc : Continuous P := continuous_planeIntegral_height cd2 t
  have Bc : Continuous B := continuous_planeIntegral_height cB t
  have P0 : ∀ z, 0 ≤ P z := fun z => planeIntegral_nonneg hL₁ hL₂ fun _ _ => sq_nonneg _
  have B0 : ∀ z, 0 ≤ B z := fun z => planeIntegral_nonneg hL₁ hL₂ fun _ _ => sq_nonneg _
  have grad : (∫ z in (0 : ℝ)..h, (P z + 2 * B z)) ≤ D := by
    have h1 := le_layerIntegral_gradSq hh.le hL₁ hL₂ hv H.periodic_velocity (H.div_eq_zero ht)
    refine le_trans (intervalIntegral.integral_mono_on hh.le
      ((Pc.add (continuous_const.mul Bc)).intervalIntegrable _ _) ?_ fun z _ => ?_) h1
    · refine (continuous_planeIntegral_height ?_ t).intervalIntegrable _ _
      exact ((continuous_const.mul ((continuous_partialDeriv (hv1 2)).pow 2)).add
        ((continuous_partialDeriv (hv1 0)).pow 2)).add ((continuous_partialDeriv (hv1 1)).pow 2)
    · have e : P z + 2 * B z = planeIntegral L₁ L₂
          (fun x => partialDeriv 3 (fun y => v y 0) x ^ 2 + 2 * partialDeriv 3 w₃ x ^ 2) t z := by
        rw [planeIntegral_add cd2 cB2, planeIntegral_const_mul]
      rw [e]
      refine planeIntegral_mono hL₁ hL₂ (cd2.add cB2) ?_ fun x y => ?_
      · exact ((continuous_const.mul ((continuous_partialDeriv (hv1 2)).pow 2)).add
          ((continuous_partialDeriv (hv1 0)).pow 2)).add ((continuous_partialDeriv (hv1 1)).pow 2)
      · simp only [hw₃]
        linarith [sq_nonneg (partialDeriv 3 (fun y => v y 1) (layerPoint t x y z))]
  have Aeq : ∀ z, A z = P z - 2 * c * F' z + c ^ 2 * (L₁ * L₂) := by
    intro z
    have c3 : Continuous fun x => (-(2 * c)) * partialDeriv 3 (fun y => v y 0) x :=
      continuous_const.mul hd3.continuous
    have c4 : Continuous fun x => partialDeriv 3 (fun y => v y 0) x ^ 2
        + (-(2 * c)) * partialDeriv 3 (fun y => v y 0) x := cd2.add c3
    have c5 : Continuous fun _ : Event => c ^ 2 := continuous_const
    rw [hA]
    rw [planeIntegral_congr (g := fun x => partialDeriv 3 (fun y => v y 0) x ^ 2
      + (-(2 * c)) * partialDeriv 3 (fun y => v y 0) x + c ^ 2) fun x y => by ring,
      planeIntegral_add c4 c5, planeIntegral_add cd2 c3, planeIntegral_const_mul,
      planeIntegral_const, ← hP, ← hFdef]
    ring
  have Ac : Continuous A := continuous_planeIntegral_height cA t
  have i : ∀ {g : ℝ → ℝ}, Continuous g → ∀ a b, IntervalIntegrable g volume a b :=
    fun hg a b => hg.intervalIntegrable a b
  have Asum : ∀ a b : ℝ, (∫ z in a..b, A z)
      = (∫ z in a..b, P z) - 2 * c * (∫ z in a..b, F' z) + c ^ 2 * (L₁ * L₂) * (b - a) := by
    intro a b
    have c6 : Continuous fun z => 2 * c * F' z := continuous_const.mul F'c
    rw [intervalIntegral.integral_congr (g := fun z => P z - 2 * c * F' z + c ^ 2 * (L₁ * L₂))
        fun z _ => Aeq z,
      intervalIntegral.integral_add ((i Pc a b).sub (i c6 a b)) intervalIntegrable_const,
      intervalIntegral.integral_sub (i Pc a b) (i c6 a b), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a)]
  have parts : (∫ z in (0 : ℝ)..δ, P z) + (∫ z in (h - δ)..h, P z) ≤ ∫ z in (0 : ℝ)..h, P z := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (i Pc 0 (h - δ)) (i Pc (h - δ) h)]
    refine add_le_add (intervalIntegral.integral_mono_interval le_rfl hδ0.le (by linarith)
      (ae_of_all _ P0) (i Pc _ _)) le_rfl
  have partsB : (∫ z in (0 : ℝ)..δ, B z) + (∫ z in (h - δ)..h, B z) ≤ ∫ z in (0 : ℝ)..h, B z := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (i Bc 0 (h - δ)) (i Bc (h - δ) h)]
    refine add_le_add (intervalIntegral.integral_mono_interval le_rfl hδ0.le (by linarith)
      (ae_of_all _ B0) (i Bc _ _)) le_rfl
  have c7 : Continuous fun z => 2 * B z := continuous_const.mul Bc
  rw [intervalIntegral.integral_add (i Pc 0 h) (i c7 0 h),
    intervalIntegral.integral_const_mul] at grad
  have split : ∀ a b : ℝ, (∫ z in a..b, (-G z + ν * F' z))
      = -(∫ z in a..b, G z) + ν * ∫ z in a..b, F' z := by
    intro a b
    have c8 : Continuous fun z => -G z := Gc.neg
    have c9 : Continuous fun z => ν * F' z := continuous_const.mul F'c
    rw [intervalIntegral.integral_add (i c8 a b) (i c9 a b), intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul]
  have hcδ : c * (2 * δ) = U := by
    rw [hc]
    field_simp
  have hcU : U / δ = 2 * c := by
    rw [hc]
    field_simp
  have hK : ν * (c ^ 2 * (L₁ * L₂) * (2 * δ)) = L₁ * L₂ * (U ^ 3 / (8 * √2)) := by
    rw [hc, hδ]
    field_simp
    ring
  rw [hcU] at bot top
  rw [Asum, sub_zero] at bot
  rw [Asum, sub_sub_cancel] at top
  have b1 := mul_le_mul_of_nonneg_left (neg_le_abs (∫ z in (0 : ℝ)..δ, G z))
    (show 0 ≤ 2 * c by positivity)
  have t1 := mul_le_mul_of_nonneg_left (neg_le_abs (∫ z in (h - δ)..h, G z))
    (show 0 ≤ 2 * c by positivity)
  have m1 := mul_le_mul_of_nonneg_left (add_le_add parts
    (mul_le_mul_of_nonneg_left partsB zero_le_two)) hν0.le
  have m2 := mul_le_mul_of_nonneg_left grad hν0.le
  rw [split, split, hcU, ← hK]
  linarith

end IsCouetteFlow

end PhysicsMath.FluidDynamics.ShearFlows
