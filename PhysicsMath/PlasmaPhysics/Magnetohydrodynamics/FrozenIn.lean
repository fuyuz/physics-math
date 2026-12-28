module

public import PhysicsMath.FluidDynamics.Ideal.Calculus
public import PhysicsMath.Mathematics.LinearODEUnique
public import PhysicsMath.PlasmaPhysics.Magnetohydrodynamics.Basic

/-!
# The frozen-in magnetic field

In a perfectly conducting fluid the lines of the magnetic field move with the fluid (Alfvén).
The quotient `B/ρ` obeys `D/Dt (B/ρ) = ((B/ρ)·∇) v`, the equation of a short piece of a material
line, so it is carried by the derivative of the flow.

## Physical assumptions
- The balance of mass, the induction equation and `∇·B = 0` (see `Basic.lean`). The equation of
  motion is not used.
- The flow of the velocity field is given (`IsFluidFlow`), twice continuously differentiable.

## Main definitions
- `IsFluidFlow v φ`: `φ t x` is the position at the time `t` of the particle of fluid that is at
  `x` at the time `0`

## Main results
- `materialDeriv_field_div_density`: `D/Dt (B/ρ) = ((B/ρ)·∇) v`
- `field_div_density_eq_fderiv_flow`: `B(t, φ_t x)/ρ(t, φ_t x) = Dφ_t(x) (B(0, x)/ρ(0, x))`
- `hasDerivAt_flow_fieldLine`: **a curve that is tangent to `B` at time `0` is carried by the flow
  into a curve that is tangent to `B` at time `t`**

## Not covered
- The existence of the flow.
- Reconnection, which needs resistance or other terms in Ohm's law.

## References
- H. Alfvén, *Existence of electromagnetic-hydrodynamic waves*, Nature **150**, 405 (1942)
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open PhysicsMath.FluidDynamics.Ideal
open scoped ContDiff Topology

namespace PhysicsMath.PlasmaPhysics

/-- The **flow** of the velocity field `v`: `φ t x` is the position at the time `t` of the particle
of fluid that is at `x` at the time `0`. -/
structure IsFluidFlow (v : VectorField) (φ : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 fun z : ℝ × (Fin 3 → ℝ) => φ z.1 z.2
  initial : ∀ x, φ 0 x = x
  /-- `∂_t φ = v (t, φ)`. -/
  moves : ∀ t x, HasDerivAt (fun τ => φ τ x) (v (event t (φ t x))) t

variable {ρ : ScalarField} {v B : VectorField} {φ : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}

/-- **`D/Dt (B/ρ) = ((B/ρ)·∇) v`**: the field divided by the density changes like a material line
element. -/
theorem materialDeriv_field_div_density (hc : SolvesContinuity ρ v) (hi : SolvesInduction v B)
    {x : Event} (hdiv : spatialDiv B x = 0) (hρ : ρ x ≠ 0) (i : Fin 3) :
    materialDeriv v (fun y => B y i / ρ y) x
      = ∑ j, B x j / ρ x * partialDeriv j.succ (fun y => v y i) x := by
  have hρd : DifferentiableAt ℝ ρ x := hc.contDiff_density.differentiable one_ne_zero x
  have hv : DifferentiableAt ℝ v x := hc.contDiff_velocity.differentiable one_ne_zero x
  have hB : DifferentiableAt ℝ B x := hi.contDiff_field.differentiable one_ne_zero x
  have hv' := differentiableAt_pi.1 hv
  have hq : DifferentiableAt ℝ (fun y => B y i / ρ y) x := by
    simp only [div_eq_mul_inv]
    exact (differentiableAt_pi.1 hB i).mul (hρd.fun_inv hρ)
  have hprod : ∀ κ, partialDeriv κ (fun y => B y i) x
      = partialDeriv κ (fun y => B y i / ρ y) x * ρ x
        + B x i / ρ x * partialDeriv κ ρ x := by
    intro κ
    have he : (fun y => B y i) =ᶠ[𝓝 x] fun y => B y i / ρ y * ρ y := by
      filter_upwards [hρd.continuousAt.eventually_ne hρ] with y hy
      rw [div_mul_cancel₀ _ hy]
    rw [← partialDeriv_mul hq hρd, partialDeriv, partialDeriv, he.fderiv_eq]
  have hmass : materialDeriv v ρ x = -(ρ x * spatialDiv v x) := by
    have h := hc.eq x
    have hd : spatialDiv (fun y j => ρ y * v y j) x
        = ∑ j, v x j * partialDeriv j.succ ρ x + ρ x * spatialDiv v x := by
      simp only [spatialDiv, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [partialDeriv_mul hρd (hv' j), mul_comm (v x j)]
    rw [materialDeriv]
    linear_combination h - hd
  have hind : materialDeriv v (fun y => B y i) x
      = ∑ j, B x j * partialDeriv j.succ (fun y => v y i) x - spatialDiv v x * B x i := by
    have h := hi.eq x i
    rw [spatialCurl_cross hv hB, hdiv] at h
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, zero_smul, Pi.zero_apply,
      smul_eq_mul, convectiveDeriv] at h
    rw [materialDeriv]
    linear_combination h
  have hD : materialDeriv v (fun y => B y i) x
      = materialDeriv v (fun y => B y i / ρ y) x * ρ x + B x i / ρ x * materialDeriv v ρ x := by
    simp only [materialDeriv, hprod, mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
      Finset.sum_mul]
    have h1 : ∑ j, v x j * (partialDeriv j.succ (fun y => B y i / ρ y) x * ρ x)
        = ∑ j, v x j * partialDeriv j.succ (fun y => B y i / ρ y) x * ρ x :=
      Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
    have h2 : ∑ j, v x j * (B x i / ρ x * partialDeriv j.succ ρ x)
        = ∑ j, B x i / ρ x * (v x j * partialDeriv j.succ ρ x) :=
      Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    rw [h1, h2]
    ring
  have hsum : ∑ j, B x j / ρ x * partialDeriv j.succ (fun y => v y i) x
      = (∑ j, B x j * partialDeriv j.succ (fun y => v y i) x) / ρ x := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => div_mul_eq_mul_div _ _ _
  rw [hind, hmass] at hD
  rw [hsum, eq_div_iff hρ]
  have h3 : B x i / ρ x * -(ρ x * spatialDiv v x) = -(spatialDiv v x * B x i) := by
    field_simp
  linear_combination -hD - h3

/-- **The frozen-in field**: along the flow, `B/ρ` is carried by the derivative of the flow,
`B(t, φ_t x)/ρ(t, φ_t x) = Dφ_t(x) (B(0, x)/ρ(0, x))`. -/
theorem field_div_density_eq_fderiv_flow (hc : SolvesContinuity ρ v) (hi : SolvesInduction v B)
    (hφ : IsFluidFlow v φ) {x : Fin 3 → ℝ} (hdiv : ∀ t, spatialDiv B (event t (φ t x)) = 0)
    (hρ : ∀ t, ρ (event t (φ t x)) ≠ 0) (t : ℝ) :
    (ρ (event t (φ t x)))⁻¹ • B (event t (φ t x))
      = fderiv ℝ (φ t) x ((ρ (event 0 x))⁻¹ • B (event 0 x)) := by
  set Φ : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ := fun z => φ z.1 z.2 with hΦ
  have hΦ2 : ContDiff ℝ 2 Φ := hφ.contDiff
  -- the inclusion of displacements in space into displacements of events
  set ι : (Fin 3 → ℝ) →L[ℝ] Event := ContinuousLinearMap.pi (Fin.cons 0 fun i =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) with hι
  have hι' : ∀ w, ι w = event 0 w := fun w => by
    funext κ
    refine Fin.cases ?_ (fun i => ?_) κ <;> simp [hι]
  set M : ℝ → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    fun t => (fderiv ℝ v (event t (φ t x))).comp ι with hM
  have hpath : Continuous fun t => event t (φ t x) := by
    refine continuous_pi fun κ => ?_
    refine Fin.cases ?_ (fun i => ?_) κ
    · exact continuous_id
    · exact (continuous_apply i).comp (hΦ2.continuous.comp (Continuous.prodMk_left x))
  have hMc : Continuous M :=
    ((hc.contDiff_velocity.continuous_fderiv one_ne_zero).comp hpath).clm_comp continuous_const
  set u0 : Fin 3 → ℝ := (ρ (event 0 x))⁻¹ • B (event 0 x) with hu0
  set u : ℝ → Fin 3 → ℝ := fun t => (ρ (event t (φ t x)))⁻¹ • B (event t (φ t x)) with hu
  have hud : ∀ s, HasDerivAt u (M s (u s)) s := by
    intro s
    refine hasDerivAt_pi.2 fun i => ?_
    have hρd : DifferentiableAt ℝ ρ (event s (φ s x)) :=
      hc.contDiff_density.differentiable one_ne_zero _
    have hq : DifferentiableAt ℝ (fun y => B y i / ρ y) (event s (φ s x)) := by
      simp only [div_eq_mul_inv]
      exact ((contDiff_pi.1 hi.contDiff_field i).differentiable one_ne_zero _).mul
        (hρd.fun_inv (hρ s))
    have h := hasDerivAt_along (f := fun y => B y i / ρ y) (τ := fun r => r)
      (γ := fun r => φ r x) hq (hasDerivAt_id' s) (hφ.moves s x)
    have he : (fun r => u r i) = fun r => B (event r (φ r x)) i / ρ (event r (φ r x)) := by
      funext r
      simp [hu, div_eq_inv_mul]
    rw [he]
    refine h.congr_deriv ?_
    rw [one_mul]
    have hD := materialDeriv_field_div_density hc hi (hdiv s) (hρ s) i
    rw [materialDeriv] at hD
    rw [hD]
    have hMu : M s (u s) i
        = fderiv ℝ (fun y => v y i) (event s (φ s x)) (event 0 (u s)) := by
      rw [fderiv_apply (hc.contDiff_velocity.differentiable one_ne_zero _)]
      simp [hM, hι']
    rw [hMu, fderiv_apply_eq_sum]
    conv_rhs => rw [Fin.sum_univ_succ, event_zero, zero_smul, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hu, div_eq_inv_mul]
  set w : ℝ → Fin 3 → ℝ := fun t => fderiv ℝ Φ (t, x) (0, u0) with hw
  have hwd : ∀ s, HasDerivAt w (M s (w s)) s := by
    intro s
    have hd : DifferentiableAt ℝ (fderiv ℝ Φ) (s, x) :=
      (hΦ2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero _
    have hsl : HasDerivAt (fun r : ℝ => (r, x)) ((1 : ℝ), (0 : Fin 3 → ℝ)) s :=
      (hasDerivAt_id' s).prodMk (hasDerivAt_const s x)
    have h1 : HasDerivAt w (fderiv ℝ (fderiv ℝ Φ) (s, x) (1, 0) (0, u0)) s := by
      have h2 : HasDerivAt (fun r => fderiv ℝ Φ (r, x))
          (fderiv ℝ (fderiv ℝ Φ) (s, x) (1, 0)) s :=
        HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ Φ) s hd.hasFDerivAt hsl
      have h := h2.clm_apply (hasDerivAt_const s ((0 : ℝ), u0))
      rwa [map_zero, add_zero] at h
    refine h1.congr_deriv ?_
    have hsymm : fderiv ℝ (fderiv ℝ Φ) (s, x) (1, 0) (0, u0)
        = fderiv ℝ (fderiv ℝ Φ) (s, x) (0, u0) (1, 0) :=
      (hΦ2.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
    have hap : fderiv ℝ (fun z => fderiv ℝ Φ z (1, 0)) (s, x) (0, u0)
        = fderiv ℝ (fderiv ℝ Φ) (s, x) (0, u0) (1, 0) := by
      rw [fderiv_clm_apply hd (differentiableAt_const _)]
      simp
    have ht : (fun z => fderiv ℝ Φ z (1, 0)) = fun z => v (event z.1 (Φ z)) := by
      funext z
      have h2 : HasDerivAt (fun τ => Φ (τ, z.2)) (fderiv ℝ Φ z (1, 0)) z.1 :=
        HasFDerivAt.comp_hasDerivAt (l := Φ) z.1 (hΦ2.differentiable two_ne_zero z).hasFDerivAt
          ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))
      exact h2.unique (hφ.moves z.1 z.2)
    have hev : HasFDerivAt (fun z : ℝ × (Fin 3 → ℝ) => event z.1 (Φ z))
        (ContinuousLinearMap.pi (Fin.cons (ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ))
          fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
            (fderiv ℝ Φ (s, x)))) (s, x) := by
      refine hasFDerivAt_pi.2 fun κ => ?_
      refine Fin.cases ?_ (fun i => ?_) κ
      · simpa using hasFDerivAt_fst
      · simpa using hasFDerivAt_pi'.1 (hΦ2.differentiable two_ne_zero (s, x)).hasFDerivAt i
    have hcomp := (hc.contDiff_velocity.differentiable one_ne_zero
      (event s (Φ (s, x)))).hasFDerivAt.comp (s, x) hev
    rw [hsymm, ← hap, ht]
    refine (congrArg (fun L => L ((0 : ℝ), u0)) hcomp.fderiv).trans ?_
    rw [hM]
    simp only [ContinuousLinearMap.comp_apply, hι', hΦ, hw]
    congr 1
    funext κ
    refine Fin.cases ?_ (fun i => ?_) κ <;> simp
  have hspace : ∀ t, fderiv ℝ (φ t) x u0 = w t := by
    intro t
    have h : HasFDerivAt (φ t) ((fderiv ℝ Φ (t, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ))) x :=
      (hΦ2.differentiable two_ne_zero (t, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
    simp only [h.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hw]
  have h0 : u 0 = w 0 := by
    have hid : φ 0 = id := funext hφ.initial
    rw [← hspace 0, hid, fderiv_id]
    simp [hu, hu0, hφ.initial]
  rw [hspace t]
  exact congrFun (eq_of_hasDerivAt_linear hMc hud hwd h0) t

/-- **The field lines move with the fluid**: if a curve `γ` is tangent to `B` at the time `0`,
`γ' = a B`, then its image `φ_t ∘ γ` under the flow is tangent to `B` at the time `t`. -/
theorem hasDerivAt_flow_fieldLine (hc : SolvesContinuity ρ v) (hi : SolvesInduction v B)
    (hφ : IsFluidFlow v φ) (hdiv : ∀ x, spatialDiv B x = 0) (hρ : ∀ x, ρ x ≠ 0)
    {γ : ℝ → Fin 3 → ℝ} {a s : ℝ} (hγ : HasDerivAt γ (a • B (event 0 (γ s))) s) (t : ℝ) :
    HasDerivAt (fun r => φ t (γ r))
      ((a * ρ (event 0 (γ s)) / ρ (event t (φ t (γ s)))) • B (event t (φ t (γ s)))) s := by
  have hd : DifferentiableAt ℝ (φ t) (γ s) :=
    (hφ.contDiff.comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero _
  refine (hd.hasFDerivAt.comp_hasDerivAt s hγ).congr_deriv ?_
  have h := field_div_density_eq_fderiv_flow hc hi hφ (x := γ s) (fun _ => hdiv _)
    (fun _ => hρ _) t
  have h0 : a • B (event 0 (γ s))
      = (a * ρ (event 0 (γ s))) • (ρ (event 0 (γ s)))⁻¹ • B (event 0 (γ s)) := by
    rw [smul_smul, mul_inv_cancel_right₀ (hρ _)]
  rw [h0, map_smul, ← h, smul_smul, div_eq_mul_inv]

end PhysicsMath.PlasmaPhysics
