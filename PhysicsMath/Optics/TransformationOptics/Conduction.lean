module

public import PhysicsMath.Optics.TransformationOptics.Transformation

/-!
# A deformation of space is a conductivity

The static conduction equation `∇·(σ∇u) = 0` keeps its form under a change of coordinates
`y = F x` with `u' = u∘F⁻¹` and `σ' = (J σ Jᵀ/det J)∘F⁻¹`, and the energy `∫⟨σ∇u, ∇u⟩` is
unchanged. If `F` is the identity near the boundary, `σ` and `σ'` give the same measurements
there, although in general they differ inside: this is why the problem of Calderón, to find the
conductivity from the measurements at the boundary, needs isotropic conductivities. In the shell of
`ExpandedCloak.lean` the map is the identity on the boundary itself only.

## Physical assumptions
Stationary conduction: the current density is `-σ∇u` and is free of divergence. The matrix of
**conductivities** `σ(x)` is an input that describes the system.

Not covered: sources of current, and an explicit deformation that is the identity near the boundary
and for which `σ' ≠ σ`.

## Main definitions
- `conductionFlux`, `ConductionAt`, `conductionEnergy`

## Main results
- `ConductionAt.transform_two`, `ConductionAt.transform_three`
- `Deformation.conductionEnergy_image`: the energy is unchanged
- `Deformation.same_measurements`: a deformation inside does not change the
  measurements

## References
- A. Greenleaf, M. Lassas, G. Uhlmann, *On nonuniqueness for Calderón's inverse problem*, Math.
  Res. Lett. **10**, 685 (2003)
- R. V. Kohn, H. Shen, M. S. Vogelius, M. I. Weinstein, *Cloaking via change of variables in
  electric impedance tomography*, Inverse Problems **24**, 015016 (2008)
-/

@[expose] public section

open Matrix Filter MeasureTheory PhysicsMath.Mathematics
open PhysicsMath.Mathematics.PseudoRiemannian PhysicsMath.Electromagnetism.Electrostatics
open scoped Topology

namespace PhysicsMath.Optics.TransformationOptics

variable {n : ℕ} {y : Space} {F G : (Fin n → ℝ) → Fin n → ℝ} {z : Fin n → ℝ}

/-- The current density `σ∇u` for the potential `u`, up to the sign. -/
noncomputable def conductionFlux (σ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  matVec (σ x) fun i => partialDeriv i u x

/-- **The conduction equation** `∇·(σ∇u) = 0` at the point `x`. -/
structure ConductionAt (σ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (u : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : Prop where
  differentiable_u : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ u z
  differentiable_flux : DifferentiableAt ℝ (conductionFlux σ u) x
  div_flux : fieldDiv (conductionFlux σ u) x = 0

variable {σ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {u : (Fin n → ℝ) → ℝ}

/-- The flux of the transformed potential is the transformed flux. -/
theorem eventually_conductionFlux (c : IsChangeAt F G z)
    (hu : ∀ᶠ w in 𝓝 (G z), DifferentiableAt ℝ u w) :
    conductionFlux (transformMaterial F G σ) (fun w => u (G w))
      =ᶠ[𝓝 z] pullDensity G (conductionFlux σ u) := by
  have hG : Tendsto G (𝓝 z) (𝓝 (G z)) := c.contDiffAt.continuousAt
  filter_upwards [c.eventually.eventually_nhds, hG.eventually hu] with w hw huw
  have hGw := hw.self_of_nhds.2.2.1
  have hg : (fun i => partialDeriv i (fun v => u (G v)) w)
      = pullCovector G (fun v i => partialDeriv i u v) w := by
    funext i
    exact partialDeriv_comp_map huw hGw i
  rw [conductionFlux, hg]
  exact matVec_transformMaterial σ (fun v i => partialDeriv i u v) (hw.mono fun _ h => h.1)
    hw.self_of_nhds.2.1 hGw

private theorem ConductionAt.transform (c : IsChangeAt F G z) (h : ConductionAt σ u (G z))
    (hdiff : DifferentiableAt ℝ (pullDensity G (conductionFlux σ u)) z)
    (hdiv : fieldDiv (pullDensity G (conductionFlux σ u)) z
      = (jacobian G z).det • fieldDiv (conductionFlux σ u) (G z)) :
    ConductionAt (transformMaterial F G σ) (fun w => u (G w)) z := by
  have he := eventually_conductionFlux (σ := σ) c h.differentiable_u
  have hG : Tendsto G (𝓝 z) (𝓝 (G z)) := c.contDiffAt.continuousAt
  refine ⟨?_, hdiff.congr_of_eventuallyEq he, ?_⟩
  · filter_upwards [c.eventually, hG.eventually h.differentiable_u] with w hw huw
    exact huw.comp w hw.2.2.1
  · have : fieldDiv (conductionFlux (transformMaterial F G σ) fun w => u (G w)) z
        = fieldDiv (pullDensity G (conductionFlux σ u)) z := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := he.fun_comp (· i)
      simp only [Function.comp_def] at hi
      rw [partialDeriv, partialDeriv, hi.fderiv_eq]
    rw [this, hdiv, h.div_flux, smul_zero]

/-- **The conduction equation keeps its form** under a change of coordinates of the plane. -/
theorem ConductionAt.transform_two {F G : (Fin 2 → ℝ) → Fin 2 → ℝ} {y : Fin 2 → ℝ}
    {σ : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {u : (Fin 2 → ℝ) → ℝ} (c : IsChangeAt F G y)
    (h : ConductionAt σ u (G y)) :
    ConductionAt (transformMaterial F G σ) (fun w => u (G w)) y :=
  ConductionAt.transform c h
    (differentiableAt_pullDensity_two c.contDiffAt h.differentiable_flux)
    (fieldDiv_pullDensity_two c.contDiffAt h.differentiable_flux)

/-- **The conduction equation keeps its form** under a change of coordinates of space. -/
theorem ConductionAt.transform_three {F G : Space → Space} {σ : Space → Matrix (Fin 3) (Fin 3) ℝ}
    {u : Space → ℝ} (c : IsChangeAt F G y) (h : ConductionAt σ u (G y)) :
    ConductionAt (transformMaterial F G σ) (fun w => u (G w)) y :=
  ConductionAt.transform c h
    (differentiableAt_pullDensity_three c.contDiffAt h.differentiable_flux)
    (fieldDiv_pullDensity_three c.contDiffAt h.differentiable_flux)

/-- The energy `∫ ⟨σ∇u, ∇u⟩` in `Ω`, the power of the currents. -/
noncomputable def conductionEnergy (σ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (u : (Fin n → ℝ) → ℝ) (Ω : Set (Fin n → ℝ)) : ℝ :=
  ∫ x in Ω, conductionFlux σ u x ⬝ᵥ fun i => partialDeriv i u x

/-- **The energy is unchanged** by a deformation that preserves the orientation, and the integral
for one side converges exactly if that for the other does. -/
theorem Deformation.conductionEnergy_image {Ω Ω' : Set (Fin n → ℝ)} (d : Deformation Ω Ω')
    (hpos : ∀ x ∈ Ω, 0 < (jacobian d.toFun x).det) (hu : ∀ x ∈ Ω, DifferentiableAt ℝ u x) :
    conductionEnergy (transformMaterial d.toFun d.invFun σ) (fun w => u (d.invFun w)) Ω'
        = conductionEnergy σ u Ω ∧
      (IntegrableOn (fun y => conductionFlux (transformMaterial d.toFun d.invFun σ)
            (fun w => u (d.invFun w)) y ⬝ᵥ fun i => partialDeriv i (fun w => u (d.invFun w)) y) Ω'
        ↔ IntegrableOn (fun x => conductionFlux σ u x ⬝ᵥ fun i => partialDeriv i u x) Ω) := by
  have himage : d.toFun '' Ω = Ω' :=
    Set.Subset.antisymm (Set.image_subset_iff.2 d.mapsTo) fun w hw =>
      ⟨d.invFun w, d.mapsTo_inv hw, d.right_inv w hw⟩
  have hf : ∀ x ∈ Ω, HasFDerivWithinAt d.toFun (fderiv ℝ d.toFun x) Ω x := fun x hx =>
    ((d.contDiffAt_toFun x hx).differentiableAt two_ne_zero).hasFDerivAt.hasFDerivWithinAt
  have hinj : Set.InjOn d.toFun Ω := Set.LeftInvOn.injOn d.left_inv
  have hmeas := d.isOpen_source.measurableSet
  set g : (Fin n → ℝ) → ℝ := fun y =>
    conductionFlux (transformMaterial d.toFun d.invFun σ) (fun w => u (d.invFun w)) y
      ⬝ᵥ fun i => partialDeriv i (fun w => u (d.invFun w)) y with hg
  have key : Set.EqOn (fun x => |(fderiv ℝ d.toFun x).det| • g (d.toFun x))
      (fun x => conductionFlux σ u x ⬝ᵥ fun i => partialDeriv i u x) Ω := by
    intro x hx
    have hy := d.mapsTo hx
    have c := d.isChangeAt hy
    have hxy := d.left_inv x hx
    have hFd := (d.contDiffAt_toFun x hx).differentiableAt two_ne_zero
    have hGd := (d.contDiffAt_invFun _ hy).differentiableAt two_ne_zero
    have hleft : ∀ᶠ w in 𝓝 (d.toFun x), d.toFun (d.invFun w) = w :=
      c.eventually.mono fun _ h => h.1
    have hF' : DifferentiableAt ℝ d.toFun (d.invFun (d.toFun x)) := by rwa [hxy]
    have h1 := jacobian_mul_jacobian_of_inverse hleft hF' hGd
    have hgrad : (fun i => partialDeriv i (fun w => u (d.invFun w)) (d.toFun x))
        = pullCovector d.invFun (fun v i => partialDeriv i u v) (d.toFun x) := by
      funext i
      exact partialDeriv_comp_map (by rw [hxy]; exact hu x hx) hGd i
    have hm := matVec_transformMaterial (F := d.toFun) (G := d.invFun) σ
      (fun v i => partialDeriv i u v) hleft hF' hGd
    have hpd : pullDensity d.invFun
          (fun w => matVec (σ w) fun i => partialDeriv i u w) (d.toFun x)
        = (jacobian d.toFun x).det⁻¹ • matVec (jacobian d.toFun x) (conductionFlux σ u x) := by
      rw [pullDensity, adjugate_jacobian_of_inverse hleft hF' hGd, matVec_smul, hxy, conductionFlux]
    have hflux : conductionFlux (transformMaterial d.toFun d.invFun σ)
          (fun w => u (d.invFun w)) (d.toFun x)
        = (jacobian d.toFun x).det⁻¹ • matVec (jacobian d.toFun x) (conductionFlux σ u x) := by
      rw [conductionFlux, hgrad, hm, hpd]
    have hmv : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ), matVec M v = M *ᵥ v :=
      fun _ _ => rfl
    have hdet := hpos x hx
    rw [hxy] at h1
    simp only [hg, hflux, hgrad, pullCovector, hxy, hmv]
    rw [det_jacobian hFd, abs_of_pos hdet, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      mul_inv_cancel_left₀ hdet.ne', dotProduct_mulVec, vecMul_transpose, mulVec_mulVec,
      mul_eq_one_comm.1 h1, one_mulVec]
  have hint := integral_image_eq_integral_abs_det_fderiv_smul volume hmeas hf hinj g
  have hiff := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hmeas hf hinj g
  rw [himage] at hint hiff
  exact ⟨hint.trans (setIntegral_congr_fun hmeas key),
    hiff.trans (integrableOn_congr_fun key hmeas)⟩

/-! ### Different conductivities with the same measurements -/

/-- **A deformation that is the identity near the boundary** changes neither the potential nor the
current there, although it may change the conductivity inside. With `ConductionAt.transform_two` or
`transform_three` the transformed potential solves the transformed equation. -/
theorem Deformation.same_measurements {m : ℕ} {Ω Ω' U : Set (Fin m → ℝ)}
    (d : Deformation Ω Ω') (hU : IsOpen U) (hΩ : U ⊆ Ω) (hid : ∀ x ∈ U, d.toFun x = x)
    (κ : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ) (u : (Fin m → ℝ) → ℝ) {y : Fin m → ℝ}
    (hy : y ∈ U) :
    u (d.invFun y) = u y ∧
      transformMaterial d.toFun d.invFun κ y = κ y ∧
      conductionFlux (transformMaterial d.toFun d.invFun κ) (fun w => u (d.invFun w)) y
        = conductionFlux κ u y := by
  have hinv : ∀ x ∈ U, d.invFun x = x := fun x hx => by
    conv_lhs => rw [← hid x hx]
    exact d.left_inv x (hΩ hx)
  have hn : ∀ᶠ z in 𝓝 y, z ∈ U := hU.mem_nhds hy
  have eF : d.toFun =ᶠ[𝓝 y] fun z => z := hn.mono hid
  have eG : d.invFun =ᶠ[𝓝 y] fun z => z := hn.mono hinv
  have hJ : jacobian d.toFun (d.invFun y) = 1 := by
    rw [hinv y hy, Filter.EventuallyEq.jacobian_eq eF, jacobian_id]
  have hM : transformMaterial d.toFun d.invFun κ y = κ y := by
    rw [transformMaterial, hJ, det_one, inv_one, one_smul, transpose_one, Matrix.one_mul,
      Matrix.mul_one, hinv y hy]
  refine ⟨by rw [hinv y hy], hM, ?_⟩
  have eu : (fun w => u (d.invFun w)) =ᶠ[𝓝 y] u := eG.mono fun z hz => by simp only [hz]
  rw [conductionFlux, conductionFlux, hM]
  congr 1
  funext i
  rw [partialDeriv, partialDeriv, eu.fderiv_eq]

end PhysicsMath.Optics.TransformationOptics
