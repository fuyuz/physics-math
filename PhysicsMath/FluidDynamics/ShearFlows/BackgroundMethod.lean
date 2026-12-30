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

/-- `∫∫ (g − c)² = ∫∫ g² − 2c ∫∫ g + c² L₁L₂` over a cross-section. -/
private theorem planeIntegral_sub_const_sq {L₁ L₂ : ℝ} {g : ScalarField} (hg : Continuous g)
    (c t z : ℝ) :
    planeIntegral L₁ L₂ (fun x => (g x - c) ^ 2) t z
      = planeIntegral L₁ L₂ (fun x => g x ^ 2) t z - 2 * c * planeIntegral L₁ L₂ g t z
        + c ^ 2 * (L₁ * L₂) := by
  have c2 : Continuous fun x => g x ^ 2 := hg.pow 2
  have c3 : Continuous fun x => (-(2 * c)) * g x := continuous_const.mul hg
  have c4 : Continuous fun x => g x ^ 2 + (-(2 * c)) * g x := c2.add c3
  have c5 : Continuous fun _ : Event => c ^ 2 := continuous_const
  rw [planeIntegral_congr (g := fun x => g x ^ 2 + (-(2 * c)) * g x + c ^ 2) fun x y => by ring,
    planeIntegral_add c4 c5, planeIntegral_add c2 c3, planeIntegral_const_mul,
    planeIntegral_const]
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

/-- The shear `∂₃v₁` and the stretching `∂₃v₃` are a part of the dissipation:
`∫ (∂₃v₁)² + 2 ∫ (∂₃v₃)² ≤ ∫ |∇v|²`. -/
private theorem integral_shear_add_le_gradSq (H : IsCouetteFlow lam mu ρ₀ h L₁ L₂ U S v p)
    {t : ℝ} (ht : t ∈ S) :
    (∫ z in (0 : ℝ)..h,
          planeIntegral L₁ L₂ (fun x => partialDeriv 3 (fun y => v y 0) x ^ 2) t z)
        + 2 * (∫ z in (0 : ℝ)..h,
          planeIntegral L₁ L₂ (fun x => partialDeriv 3 (fun y => v y 2) x ^ 2) t z)
      ≤ layerIntegral L₁ L₂ h (gradSq v) t := by
  have hh := H.height_pos.le
  have hL₁ := H.period_one_pos.le
  have hL₂ := H.period_two_pos.le
  have hv := H.contDiff_velocity
  have hv1 : ∀ j, ContDiff ℝ 1 fun y => v y j := fun j =>
    (contDiff_pi.1 hv j).of_le one_le_two
  have cd : ∀ j, Continuous fun x => partialDeriv 3 (fun y => v y j) x ^ 2 := fun j =>
    (continuous_partialDeriv (hv1 j)).pow 2
  have cB2 : Continuous fun x => 2 * partialDeriv 3 (fun y => v y 2) x ^ 2 :=
    continuous_const.mul (cd 2)
  have csum : Continuous fun x => 2 * partialDeriv 3 (fun y => v y 2) x ^ 2
      + partialDeriv 3 (fun y => v y 0) x ^ 2 + partialDeriv 3 (fun y => v y 1) x ^ 2 :=
    (cB2.add (cd 0)).add (cd 1)
  have Pc := continuous_planeIntegral_height (L₁ := L₁) (L₂ := L₂) (cd 0) t
  have Bc := continuous_planeIntegral_height (L₁ := L₁) (L₂ := L₂) (cd 2) t
  have c2B : Continuous fun z => 2 * planeIntegral L₁ L₂
      (fun x => partialDeriv 3 (fun y => v y 2) x ^ 2) t z := continuous_const.mul Bc
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (Pc.intervalIntegrable _ _) (c2B.intervalIntegrable _ _)]
  refine le_trans (intervalIntegral.integral_mono_on hh
    ((Pc.add c2B).intervalIntegrable _ _)
    ((continuous_planeIntegral_height csum t).intervalIntegrable _ _) fun z _ => ?_)
    (le_layerIntegral_gradSq hh hL₁ hL₂ hv H.periodic_velocity (H.div_eq_zero ht))
  rw [← planeIntegral_const_mul, ← planeIntegral_add (cd 0) cB2]
  refine planeIntegral_mono hL₁ hL₂ ((cd 0).add cB2) csum fun x y => ?_
  linarith [sq_nonneg (partialDeriv 3 (fun y => v y 1) (layerPoint t x y z))]

/-- **The estimate for one boundary layer** of width `δ = 4√2 ν/U`: if `f` differs from `v₁` by a
function of the height with slope `c` and vanishes, like `v₃`, at one end of the layer, then the
Reynolds stress `v₃v₁` in the layer is bounded by the dissipation there. -/
private theorem abs_integral_stress_le (H : IsCouetteFlow lam mu ρ₀ h L₁ L₂ U S v p) {t : ℝ}
    (ht : t ∈ S) {f : ScalarField} {g : ℝ → ℝ} {c a b δ : ℝ} (hf : ContDiff ℝ 1 f)
    (hfg : ∀ x y z, f (layerPoint t x y z) = v (layerPoint t x y z) 0 - g z)
    (hdf : partialDeriv 3 f = fun x => partialDeriv 3 (fun y => v y 0) x - c)
    (hδ0 : 0 < δ) (hUδ : U * δ = 4 * √2 * (mu / ρ₀)) (hba : b - a = δ) (ha : 0 ≤ a)
    (hb : b ≤ h)
    (h0 : (∀ x y, f (layerPoint t x y a) = 0 ∧ v (layerPoint t x y a) 2 = 0)
      ∨ ∀ x y, f (layerPoint t x y b) = 0 ∧ v (layerPoint t x y b) 2 = 0) :
    U / δ * |∫ z in a..b, planeIntegral L₁ L₂ (fun y => v y 2 * v y 0) t z|
      ≤ mu / ρ₀
        * ((∫ z in a..b,
              planeIntegral L₁ L₂ (fun x => (partialDeriv 3 (fun y => v y 0) x - c) ^ 2) t z)
          + 2 * ∫ z in a..b,
              planeIntegral L₁ L₂ (fun x => partialDeriv 3 (fun y => v y 2) x ^ 2) t z) := by
  have hL₁ := H.period_one_pos.le
  have hL₂ := H.period_two_pos.le
  have hU := H.speed_pos
  have hv := H.contDiff_velocity
  have hv1 : ∀ j, ContDiff ℝ 1 fun y => v y j := fun j =>
    (contDiff_pi.1 hv j).of_le one_le_two
  have hab : a ≤ b := by linarith
  -- the mean of `v₃` vanishes, so the background drops out of the product
  have prod : ∀ z ∈ Icc a b, planeIntegral L₁ L₂ (fun x => f x * v x 2) t z
      = planeIntegral L₁ L₂ (fun y => v y 2 * v y 0) t z := by
    intro z hz
    have mean3 : planeIntegral L₁ L₂ (fun x => v x 2) t z = 0 :=
      planeIntegral_normal_eq_zero (hv.of_le one_le_two) H.periodic_velocity (H.div_eq_zero ht)
        (H.normal_lower ht) ⟨ha.trans hz.1, hz.2.trans hb⟩
    have cG : Continuous fun x => v x 2 * v x 0 := (hv1 2).continuous.mul (hv1 0).continuous
    have c3 : Continuous fun x => (-g z) * v x 2 := continuous_const.mul (hv1 2).continuous
    rw [planeIntegral_congr (g := fun x => v x 2 * v x 0 + (-g z) * v x 2) fun x y => by
        rw [hfg]
        ring,
      planeIntegral_add cG c3, planeIntegral_const_mul, mean3, mul_zero, add_zero]
  have key := abs_integral_planeIntegral_mul_le hL₁ hL₂ hf (hv1 2) hab h0
    (s := √2 / 2) (by positivity)
  rw [intervalIntegral.integral_congr (g := planeIntegral L₁ L₂ (fun y => v y 2 * v y 0) t)
    (fun z hz => by
      rw [uIcc_of_le hab] at hz
      exact prod z hz), hdf, hba] at key
  refine (mul_le_mul_of_nonneg_left key (div_nonneg hU.le hδ0.le)).trans_eq ?_
  have ss : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have e1 : U / δ * (δ ^ 2 / 4) * (√2 / 2) = mu / ρ₀ := by
    field_simp
    linear_combination √2 * hUδ + 4 * (mu / ρ₀) * ss
  have e2 : U / δ * (δ ^ 2 / 4) * (√2 / 2)⁻¹ = 2 * (mu / ρ₀) := by
    field_simp
    linear_combination hUδ
  linear_combination
    (∫ z in a..b,
        planeIntegral L₁ L₂ (fun x => (partialDeriv 3 (fun y => v y 0) x - c) ^ 2) t z) * e1
      + (∫ z in a..b,
        planeIntegral L₁ L₂ (fun x => partialDeriv 3 (fun y => v y 2) x ^ 2) t z) * e2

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
  set δ := 4 * √2 * ν / U with hδ
  have hδ0 : 0 < δ := by positivity
  have hUδ : U * δ = 4 * √2 * ν := by
    rw [hδ]
    field_simp
  have h2δ : 2 * δ ≤ h := by
    rw [le_div_iff₀ hν0] at hRe
    have : 2 * δ = 8 * √2 * ν / U := by
      rw [hδ]
      ring
    rw [this, div_le_iff₀ hU]
    linarith
  set c := U / (2 * δ) with hc
  have hv := H.contDiff_velocity
  have hv1 : ∀ j, ContDiff ℝ 1 fun y => v y j := fun j =>
    (contDiff_pi.1 hv j).of_le one_le_two
  have hd3 : ContDiff ℝ 1 (partialDeriv 3 fun y => v y 0) :=
    contDiff_partialDeriv (n := 1) (contDiff_pi.1 hv 0)
  refine ⟨_, H.hasDerivAt_backgroundDeviation ht hδ0 h2δ, ?_⟩
  rw [← hν]
  -- the flow minus the background in the two layers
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
  have bot := H.abs_integral_stress_le ht (g := fun z => c * z) (a := 0) (b := δ) cfb
    (fun _ _ _ => rfl) dfb hδ0 hUδ (sub_zero δ) le_rfl (by linarith)
    (Or.inl fun x y => ⟨by
      simp only [hfb, H.lower.layerPoint ht, layerPoint_apply_three]
      simp, H.normal_lower ht x y⟩)
  have top := H.abs_integral_stress_le ht (g := fun z => U - c * (h - z)) (a := h - δ) (b := h) cft
    (fun _ _ _ => by
      simp only [hft, layerPoint_apply_three]
      ring) dft hδ0 hUδ (by ring) (by linarith) le_rfl
    (Or.inr fun x y => ⟨by
      simp only [hft, H.upper.layerPoint ht, layerPoint_apply_three]
      simp, H.normal_upper ht x y⟩)
  set G : ℝ → ℝ := planeIntegral L₁ L₂ (fun y => v y 2 * v y 0) t with hGdef
  set F' : ℝ → ℝ := planeIntegral L₁ L₂ (partialDeriv 3 fun y => v y 0) t with hFdef
  set P : ℝ → ℝ := planeIntegral L₁ L₂ (fun x => partialDeriv 3 (fun y => v y 0) x ^ 2) t with hP
  set B : ℝ → ℝ := planeIntegral L₁ L₂ (fun x => partialDeriv 3 (fun y => v y 2) x ^ 2) t with hB
  set D := layerIntegral L₁ L₂ h (gradSq v) t with hD
  have Gc : Continuous G :=
    continuous_planeIntegral_height ((hv1 2).mul (hv1 0)).continuous t
  have F'c : Continuous F' := continuous_planeIntegral_height hd3.continuous t
  have Pc : Continuous P := continuous_planeIntegral_height (hd3.continuous.pow 2) t
  have Bc : Continuous B :=
    continuous_planeIntegral_height ((continuous_partialDeriv (hv1 2)).pow 2) t
  have P0 : ∀ z, 0 ≤ P z := fun z => planeIntegral_nonneg hL₁ hL₂ fun _ _ => sq_nonneg _
  have B0 : ∀ z, 0 ≤ B z := fun z => planeIntegral_nonneg hL₁ hL₂ fun _ _ => sq_nonneg _
  have i : ∀ {g : ℝ → ℝ}, Continuous g → ∀ a b, IntervalIntegrable g volume a b :=
    fun hg a b => hg.intervalIntegrable a b
  -- the square of the shear in excess of the background
  have Asum : ∀ a b : ℝ, (∫ z in a..b,
        planeIntegral L₁ L₂ (fun x => (partialDeriv 3 (fun y => v y 0) x - c) ^ 2) t z)
      = (∫ z in a..b, P z) - 2 * c * (∫ z in a..b, F' z) + c ^ 2 * (L₁ * L₂) * (b - a) := by
    intro a b
    have c6 : Continuous fun z => 2 * c * F' z := continuous_const.mul F'c
    rw [intervalIntegral.integral_congr (g := fun z => P z - 2 * c * F' z + c ^ 2 * (L₁ * L₂))
        fun z _ => planeIntegral_sub_const_sq hd3.continuous c t z,
      intervalIntegral.integral_add ((i Pc a b).sub (i c6 a b)) intervalIntegrable_const,
      intervalIntegral.integral_sub (i Pc a b) (i c6 a b), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a)]
  have two : ∀ {g : ℝ → ℝ}, Continuous g → (∀ z, 0 ≤ g z) →
      (∫ z in (0 : ℝ)..δ, g z) + (∫ z in (h - δ)..h, g z) ≤ ∫ z in (0 : ℝ)..h, g z := by
    intro g hg g0
    rw [← intervalIntegral.integral_add_adjacent_intervals (i hg 0 (h - δ)) (i hg (h - δ) h)]
    exact add_le_add (intervalIntegral.integral_mono_interval le_rfl hδ0.le (by linarith)
      (ae_of_all _ g0) (i hg _ _)) le_rfl
  have grad : (∫ z in (0 : ℝ)..h, P z) + 2 * (∫ z in (0 : ℝ)..h, B z) ≤ D :=
    H.integral_shear_add_le_gradSq ht
  have split : ∀ a b : ℝ, (∫ z in a..b, (-G z + ν * F' z))
      = -(∫ z in a..b, G z) + ν * ∫ z in a..b, F' z := by
    intro a b
    have c8 : Continuous fun z => -G z := Gc.neg
    have c9 : Continuous fun z => ν * F' z := continuous_const.mul F'c
    rw [intervalIntegral.integral_add (i c8 a b) (i c9 a b), intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul]
  have hcU : U / δ = 2 * c := by
    rw [hc]
    field_simp
  have hK : ν * (c ^ 2 * (L₁ * L₂) * (2 * δ)) = L₁ * L₂ * (U ^ 3 / (8 * √2)) := by
    rw [hc, hδ]
    field_simp
    ring
  rw [hcU, Asum, sub_zero] at bot
  rw [hcU, Asum, sub_sub_cancel] at top
  have hc0 : 0 ≤ 2 * c := by positivity
  have b1 := mul_le_mul_of_nonneg_left (neg_le_abs (∫ z in (0 : ℝ)..δ, G z)) hc0
  have t1 := mul_le_mul_of_nonneg_left (neg_le_abs (∫ z in (h - δ)..h, G z)) hc0
  have m1 := mul_le_mul_of_nonneg_left (add_le_add (two Pc P0)
    (mul_le_mul_of_nonneg_left (two Bc B0) zero_le_two)) hν0.le
  have m2 := mul_le_mul_of_nonneg_left grad hν0.le
  rw [split, split, hcU, ← hK]
  linarith

end IsCouetteFlow

end PhysicsMath.FluidDynamics.ShearFlows
