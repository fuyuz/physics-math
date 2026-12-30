module

public import PhysicsMath.Elasticity.Statics.Basic
public import PhysicsMath.Mathematics.ComplexPlaneDeriv

/-!
# Displacements that depend on two coordinates

A long body with a load or a defect that is the same in every cross section: the displacement
`(U, V, W)` depends on `z = x + i y` only. The equations of equilibrium split into those of
**plane strain** for `U`, `V` and `ΔW = 0` for the **antiplane** component `W`. With a holomorphic
`f` and `W = Im f / mu` the two stresses are `σ_yz + i σ_xz = f'(z)`.

## Physical assumptions
- The equation of Navier and Cauchy, through `IsEquilibriumAt` (`Basic.lean`).

## Main definitions
- `planeDisp U V W`, `antiplane W`
- `antiplaneStress lam mu W z = σ_yz + i σ_xz`

## Main results
- `isEquilibriumAt_planeDisp_iff`: the three equations of equilibrium in the plane
- `isEquilibriumAt_antiplane_iff`: `(0, 0, W)` is in equilibrium iff `ΔW = 0`
- `isEquilibriumAt_antiplane_im`, `antiplaneStress_im`: the complex potential

## Not covered
Bodies that are not long, plane stress, and body forces.

## References
- L. D. Landau, E. M. Lifshitz, *Theory of Elasticity*, §7
-/

@[expose] public section

open Complex Filter PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
  PhysicsMath.Elasticity.Linear
open scoped ContDiff Topology Matrix

namespace PhysicsMath.Elasticity.Statics

variable {U V W : ℂ → ℝ} {lam mu : ℝ} {x : Event}

/-- The displacement `(U, V, W)` as a function of `z = x₁ + i x₂` alone. -/
noncomputable def planeDisp (U V W : ℂ → ℝ) : VectorField :=
  fun x => ![U (complexCoord x), V (complexCoord x), W (complexCoord x)]

/-- The **antiplane** displacement `(0, 0, W(x, y))` along a long body. -/
noncomputable def antiplane (W : ℂ → ℝ) : VectorField := planeDisp (fun _ => 0) (fun _ => 0) W

/-- The complex combination `σ_yz + i σ_xz` of the two stresses of an antiplane displacement. -/
noncomputable def antiplaneStress (lam mu : ℝ) (W : ℂ → ℝ) (x : Event) : ℂ :=
  ⟨stress lam mu (antiplane W) x 1 2, stress lam mu (antiplane W) x 0 2⟩

theorem contDiffAt_planeDisp {n : ℕ∞ω} (hU : ContDiffAt ℝ n U (complexCoord x))
    (hV : ContDiffAt ℝ n V (complexCoord x)) (hW : ContDiffAt ℝ n W (complexCoord x)) :
    ContDiffAt ℝ n (planeDisp U V W) x := by
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · exact hU.comp x complexCoord.contDiff.contDiffAt
  · exact hV.comp x complexCoord.contDiff.contDiffAt
  · exact hW.comp x complexCoord.contDiff.contDiffAt

/-- The gradient of a plane displacement. -/
theorem gradient_planeDisp (hU : DifferentiableAt ℝ U (complexCoord x))
    (hV : DifferentiableAt ℝ V (complexCoord x)) (hW : DifferentiableAt ℝ W (complexCoord x)) :
    gradient (planeDisp U V W) x
      = !![xDeriv U (complexCoord x), yDeriv U (complexCoord x), 0;
        xDeriv V (complexCoord x), yDeriv V (complexCoord x), 0;
        xDeriv W (complexCoord x), yDeriv W (complexCoord x), 0] := by
  ext i j
  have h : ∀ g : ℂ → ℝ, DifferentiableAt ℝ g (complexCoord x) → ∀ k : Fin 3,
      partialDeriv k.succ (fun y => g (complexCoord y)) x
        = (![xDeriv g (complexCoord x), yDeriv g (complexCoord x), 0] : Fin 3 → ℝ) k := by
    intro g hg k
    rw [partialDeriv_comp_complexCoord hg]
    fin_cases k <;> simp [xDeriv, yDeriv]
  fin_cases i
  · exact (h U hU j).trans (by fin_cases j <;> rfl)
  · exact (h V hV j).trans (by fin_cases j <;> rfl)
  · exact (h W hW j).trans (by fin_cases j <;> rfl)

/-- The equations of equilibrium of a plane displacement: two coupled equations of plane strain for
`U` and `V`, and `mu ΔW = 0`. -/
theorem isEquilibriumAt_planeDisp_iff (hU : ContDiffAt ℝ 2 U (complexCoord x))
    (hV : ContDiffAt ℝ 2 V (complexCoord x)) (hW : ContDiffAt ℝ 2 W (complexCoord x)) :
    IsEquilibriumAt lam mu (planeDisp U V W) x ↔
      (lam + mu) * (xDeriv (xDeriv U) (complexCoord x) + xDeriv (yDeriv V) (complexCoord x))
          + mu * (xDeriv (xDeriv U) (complexCoord x) + yDeriv (yDeriv U) (complexCoord x)) = 0
        ∧ (lam + mu) * (yDeriv (xDeriv U) (complexCoord x) + yDeriv (yDeriv V) (complexCoord x))
          + mu * (xDeriv (xDeriv V) (complexCoord x) + yDeriv (yDeriv V) (complexCoord x)) = 0
        ∧ mu * (xDeriv (xDeriv W) (complexCoord x) + yDeriv (yDeriv W) (complexCoord x)) = 0 := by
  have hsecond : ∀ g : ℂ → ℝ, ContDiffAt ℝ 2 g (complexCoord x) →
      spatialLaplacian (fun y => g (complexCoord y)) x
        = xDeriv (xDeriv g) (complexCoord x) + yDeriv (yDeriv g) (complexCoord x) := by
    intro g hg
    simp only [spatialLaplacian, Fin.sum_univ_three,
      partialDeriv_partialDeriv_comp_complexCoord hg, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl, Matrix.cons_val, map_zero, add_zero]
    rfl
  have hdiv : spatialDiv (planeDisp U V W)
      =ᶠ[𝓝 x] fun y => (fun w => xDeriv U w + yDeriv V w) (complexCoord y) := by
    have hU' := (hU.eventually (by simp)).mono fun w hw => hw.differentiableAt two_ne_zero
    have hV' := (hV.eventually (by simp)).mono fun w hw => hw.differentiableAt two_ne_zero
    have hW' := (hW.eventually (by simp)).mono fun w hw => hw.differentiableAt two_ne_zero
    have hc := complexCoord.continuous.continuousAt (x := x)
    filter_upwards [hc.eventually hU', hc.eventually hV', hc.eventually hW'] with y h1 h2 h3
    rw [← trace_gradient, gradient_planeDisp h1 h2 h3, Matrix.trace_fin_three]
    simp
  have hU1 : ContDiffAt ℝ 1 (xDeriv U) (complexCoord x) := contDiffAt_xDeriv hU
  have hV1 : ContDiffAt ℝ 1 (yDeriv V) (complexCoord x) := contDiffAt_yDeriv hV
  have hd : DifferentiableAt ℝ (fun w => xDeriv U w + yDeriv V w) (complexCoord x) :=
    (hU1.differentiableAt one_ne_zero).add (hV1.differentiableAt one_ne_zero)
  have hgrad : ∀ i : Fin 3, partialDeriv i.succ (spatialDiv (planeDisp U V W)) x
      = (![xDeriv (xDeriv U) (complexCoord x) + xDeriv (yDeriv V) (complexCoord x),
          yDeriv (xDeriv U) (complexCoord x) + yDeriv (yDeriv V) (complexCoord x), 0] :
          Fin 3 → ℝ) i := by
    intro i
    have h1 : partialDeriv i.succ (spatialDiv (planeDisp U V W)) x
        = partialDeriv i.succ
          (fun y => (fun w => xDeriv U w + yDeriv V w) (complexCoord y)) x := by
      rw [partialDeriv, partialDeriv, hdiv.fderiv_eq]
    have h2 : fderiv ℝ (fun w => xDeriv U w + yDeriv V w) (complexCoord x)
        = fderiv ℝ (xDeriv U) (complexCoord x) + fderiv ℝ (yDeriv V) (complexCoord x) :=
      fderiv_fun_add (hU1.differentiableAt one_ne_zero) (hV1.differentiableAt one_ne_zero)
    rw [h1, partialDeriv_comp_complexCoord hd, h2]
    fin_cases i
    · rfl
    · rfl
    · exact map_zero _
  have hcomp : ∀ i : Fin 3, spatialLaplacian (fun y => planeDisp U V W y i) x
      = (![xDeriv (xDeriv U) (complexCoord x) + yDeriv (yDeriv U) (complexCoord x),
          xDeriv (xDeriv V) (complexCoord x) + yDeriv (yDeriv V) (complexCoord x),
          xDeriv (xDeriv W) (complexCoord x) + yDeriv (yDeriv W) (complexCoord x)] :
          Fin 3 → ℝ) i := by
    intro i
    fin_cases i
    · exact hsecond U hU
    · exact hsecond V hV
    · exact hsecond W hW
  constructor
  · intro h
    have h0 := h.eq 0
    have h1 := h.eq 1
    have h2 := h.eq 2
    rw [hgrad, hcomp] at h0 h1 h2
    simp only [Matrix.cons_val, mul_zero, zero_add] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨contDiffAt_planeDisp hU hV hW, fun i => ?_⟩
    rw [hgrad, hcomp]
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2

/-- **Antiplane strain**: the displacement `(0, 0, W(x, y))` is in equilibrium iff `W` is
harmonic. -/
theorem isEquilibriumAt_antiplane_iff (hmu : mu ≠ 0)
    (hW : ContDiffAt ℝ 2 W (complexCoord x)) :
    IsEquilibriumAt lam mu (antiplane W) x ↔
      xDeriv (xDeriv W) (complexCoord x) + yDeriv (yDeriv W) (complexCoord x) = 0 := by
  rw [antiplane, isEquilibriumAt_planeDisp_iff contDiffAt_const contDiffAt_const hW]
  have h1 : xDeriv (fun _ : ℂ => (0 : ℝ)) = fun _ => 0 := by
    funext w
    simp [xDeriv]
  have h2 : yDeriv (fun _ : ℂ => (0 : ℝ)) = fun _ => 0 := by
    funext w
    simp [yDeriv]
  have h3 : ∀ w : ℂ, xDeriv (fun _ : ℂ => (0 : ℝ)) w = 0 := congrFun h1
  have h4 : ∀ w : ℂ, yDeriv (fun _ : ℂ => (0 : ℝ)) w = 0 := congrFun h2
  simp [h1, h2, h3, h4, hmu]

/-- The stresses of an antiplane displacement: `σ_xz = mu ∂_x W`, `σ_yz = mu ∂_y W`. -/
theorem antiplaneStress_eq (hW : DifferentiableAt ℝ W (complexCoord x)) :
    antiplaneStress lam mu W x
      = ⟨mu * yDeriv W (complexCoord x), mu * xDeriv W (complexCoord x)⟩ := by
  have h := gradient_planeDisp (U := fun _ => 0) (V := fun _ => 0)
    (differentiableAt_const _) (differentiableAt_const _) hW
  have h0 : xDeriv (fun _ : ℂ => (0 : ℝ)) (complexCoord x) = 0 := by simp [xDeriv]
  have h1 : yDeriv (fun _ : ℂ => (0 : ℝ)) (complexCoord x) = 0 := by simp [yDeriv]
  rw [h0, h1] at h
  unfold antiplaneStress stress antiplane
  rw [h]
  refine Complex.ext ?_ ?_ <;>
    simp [isotropicStress, Matrix.vecHead, Matrix.vecTail]

section Holomorphic

variable {f : ℂ → ℂ} {s : Set ℂ}

/-- `∂_x Im f = Im f'` and `∂_y Im f = Re f'`. -/
theorem xDeriv_im_holomorphic {f' : ℂ} {z : ℂ} (hf : HasDerivAt f f' z) (c : ℝ) :
    xDeriv (fun w => (f w).im / c) z = f'.im / c ∧
      yDeriv (fun w => (f w).im / c) z = f'.re / c := by
  have h : HasFDerivAt (fun w => (f w).im / c)
      (c⁻¹ • imCLM.comp ((fderiv ℂ f z).restrictScalars ℝ)) z := by
    have h1 := imCLM.hasFDerivAt.comp z
      (hf.differentiableAt.hasFDerivAt.restrictScalars ℝ)
    simpa [div_eq_inv_mul, Function.comp_def] using h1.const_mul c⁻¹
  have h2 : ∀ v : ℂ, fderiv ℂ f z v = v * f' := by
    intro v
    rw [hf.hasFDerivAt.fderiv]
    simp
  constructor
  · rw [xDeriv, h.fderiv]
    simp [h2, div_eq_inv_mul]
  · rw [yDeriv, h.fderiv]
    simp [h2, div_eq_inv_mul]

/-- **A holomorphic function gives an equilibrium**: for `f` holomorphic on the open set `s`, the
displacement `W = Im f / mu` along the body is in equilibrium at all points over `s`. -/
theorem isEquilibriumAt_antiplane_im (hf : DifferentiableOn ℂ f s) (hs : IsOpen s)
    (hx : complexCoord x ∈ s) (mu' : ℝ) :
    IsEquilibriumAt lam mu (antiplane fun w => (f w).im / mu') x := by
  have hc : ContDiffAt ℝ 2 (fun w => (f w).im / mu') (complexCoord x) :=
    (imCLM.contDiff.contDiffAt.comp _ (contDiffAt_of_differentiableOn hf hs hx)).div_const _
  rw [antiplane, isEquilibriumAt_planeDisp_iff contDiffAt_const contDiffAt_const hc]
  have hz0 : xDeriv (fun _ : ℂ => (0 : ℝ)) = fun _ => 0 := by
    funext w
    simp [xDeriv]
  have hz1 : yDeriv (fun _ : ℂ => (0 : ℝ)) = fun _ => 0 := by
    funext w
    simp [yDeriv]
  have hd : ∀ w ∈ s, HasDerivAt f (deriv f w) w := fun w hw =>
    (hf.differentiableAt (hs.mem_nhds hw)).hasDerivAt
  have hd' : HasDerivAt (deriv f) (deriv (deriv f) (complexCoord x)) (complexCoord x) :=
    ((hf.deriv hs).differentiableAt (hs.mem_nhds hx)).hasDerivAt
  have e1 : xDeriv (fun w => (f w).im / mu')
      =ᶠ[𝓝 (complexCoord x)] fun w => (deriv f w).im / mu' :=
    eventually_of_mem (hs.mem_nhds hx) fun w hw => (xDeriv_im_holomorphic (hd w hw) mu').1
  have h1 : xDeriv (xDeriv fun w => (f w).im / mu') (complexCoord x)
      = (deriv (deriv f) (complexCoord x)).im / mu' := by
    rw [xDeriv_congr e1, (xDeriv_im_holomorphic hd' mu').1]
  have h2 : yDeriv (yDeriv fun w => (f w).im / mu') (complexCoord x)
      = -(deriv (deriv f) (complexCoord x)).im / mu' := by
    have h3 : HasDerivAt (fun w => I * deriv f w)
        (I * deriv (deriv f) (complexCoord x)) (complexCoord x) := hd'.const_mul I
    have e2 : yDeriv (fun w => (f w).im / mu')
        =ᶠ[𝓝 (complexCoord x)] fun w => (I * deriv f w).im / mu' := by
      refine eventually_of_mem (hs.mem_nhds hx) fun w hw => ?_
      rw [(xDeriv_im_holomorphic (hd w hw) mu').2]
      simp
    rw [yDeriv_congr e2, (xDeriv_im_holomorphic h3 mu').2]
    simp
  refine ⟨?_, ?_, ?_⟩
  · simp [hz0, hz1, show ∀ w : ℂ, xDeriv (fun _ : ℂ => (0 : ℝ)) w = 0 from congrFun hz0,
      show ∀ w : ℂ, yDeriv (fun _ : ℂ => (0 : ℝ)) w = 0 from congrFun hz1]
  · simp [hz0, hz1, show ∀ w : ℂ, xDeriv (fun _ : ℂ => (0 : ℝ)) w = 0 from congrFun hz0,
      show ∀ w : ℂ, yDeriv (fun _ : ℂ => (0 : ℝ)) w = 0 from congrFun hz1]
  · rw [h1, h2]
    ring

/-- The stresses of the displacement `Im f / mu` are `σ_yz + i σ_xz = f'(z)`. -/
theorem antiplaneStress_im (hmu : mu ≠ 0) {f' : ℂ} (hf : HasDerivAt f f' (complexCoord x)) :
    antiplaneStress lam mu (fun w => (f w).im / mu) x = f' := by
  have him : DifferentiableAt ℝ (fun w => (f w).im) (complexCoord x) :=
    imCLM.differentiableAt.comp (complexCoord x) (hf.differentiableAt.restrictScalars ℝ)
  have hd : DifferentiableAt ℝ (fun w => (f w).im / mu) (complexCoord x) := by
    simpa only [div_eq_mul_inv] using him.mul_const mu⁻¹
  obtain ⟨h1, h2⟩ := xDeriv_im_holomorphic hf mu
  rw [antiplaneStress_eq hd, h1, h2, mul_div_cancel₀ _ hmu, mul_div_cancel₀ _ hmu]

end Holomorphic

end PhysicsMath.Elasticity.Statics
