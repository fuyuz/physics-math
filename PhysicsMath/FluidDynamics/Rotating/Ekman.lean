module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import PhysicsMath.FluidDynamics.Rotating.Basic
public import PhysicsMath.FluidDynamics.Viscous.NavierStokes
public import PhysicsMath.Mathematics.BoundedExponential

/-!
# The boundary layer of Ekman

A viscous fluid in the rotating frame has boundary layers of the thickness `δ = √(2ν/f)`,
`ν = μ/ρ`, `f = 2Ω`. For a velocity that depends on the height `z = x₃` alone, the Navier–Stokes
equations are linear: with `w = u₁ + i u₂` and the geostrophic flow `(U, 0)` of the pressure
`p = −ρ f U x₂` they read `ν w'' = i f (w − U)`.

* Above a plate at rest (`ekmanSpiral`): `w = U (1 − e^{−(1+i)z/δ})`.
* Below the surface `z = 0` of the half space `z < 0` under a wind with the stress `ρτ e₁`
  (`windDrift`): `w = (τ/(νλ)) e^{λz}`, `λ = (1+i)/δ`.

The fields are defined at every height and satisfy the equations there; the fluid is above the
plate (or below the surface), and only there the flow is required to be bounded.

## Physical assumptions
`SolvesNavierStokes` (`Viscous/NavierStokes.lean`) with constant density in the rotating frame (see
`FrameViscous.lean`). The pressure of the geostrophic flow, the conditions at the plate and at the
surface, and the stress of the wind are inputs.

## Main results
- `solvesNavierStokes_layerVelocity_iff`: the linear equation `ν w'' = i f (w − U)`
- `solvesNavierStokes_ekmanSpiral`, `eq_ekmanSpiral_of_bounded`: the only bounded flow above the
  plate that depends on `z` alone
- `integral_im_ekmanSpiral`: the transport `Uδ/2` towards the lower pressure;
  `hasDerivAt_ekmanSpiral_zero`: the flow at the plate is at `45°` to the flow above
- `solvesNavierStokes_windDrift`, `eq_windDrift_of_bounded`, `windDrift_zero`: the surface moves
  at `45°` to the right of the wind
- `integral_windDrift`: the total transport `−iτ/f` is at a right angle to the wind and does not
  depend on the viscosity

## Not covered
The interaction of the layer with the interior (Ekman pumping), turbulence, and the stability of
these flows.

## References
- V. W. Ekman, *On the influence of the earth's rotation on ocean-currents*, Ark. Mat. Astr. Fys.
  **2**, no. 11 (1905)
-/

@[expose] public section

open MeasureTheory Set Complex PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
  PhysicsMath.FluidDynamics.Viscous

namespace PhysicsMath.FluidDynamics.Rotating

/-- The velocity `(Re w, Im w, 0)` at the height `x₃`, for a complex profile `w = u₁ + i u₂`. -/
def layerVelocity (w : ℝ → ℂ) : VectorField := fun x => ![(w (x 3)).re, (w (x 3)).im, 0]

/-- The pressure `−ρ f U x₂` that holds the geostrophic flow `(U, 0)` in balance. -/
def ekmanPressure (ρ Ω U : ℝ) : ScalarField := fun x => -(ρ * (2 * Ω) * U) * x 2

/-- The **thickness of Ekman's layer** `δ = √(2ν/f)`. -/
noncomputable def ekmanDepth (ν f : ℝ) : ℝ := √(2 * ν / f)

/-- The complex decay rate `λ = (1 + i)/δ`. -/
noncomputable def ekmanRate (ν f : ℝ) : ℂ := (1 + I) / (ekmanDepth ν f : ℂ)

/-- **The spiral of Ekman** above a plate, `U (1 − e^{−λz})`. -/
noncomputable def ekmanSpiral (ν f U : ℝ) (z : ℝ) : ℂ := U * (1 - exp (-(ekmanRate ν f * z)))

/-- **Ekman's wind drift** below the surface, `(τ/(νλ)) e^{λz}`, for the stress per density `τ`. -/
noncomputable def windDrift (ν f τ : ℝ) (z : ℝ) : ℂ :=
  τ / (ν * ekmanRate ν f) * exp (ekmanRate ν f * z)

private theorem partialDeriv_height {g : ℝ → ℝ} (hg : Differentiable ℝ g) (κ : Fin 4)
    (x : Event) :
    partialDeriv κ (fun y : Event => g (y 3)) x = if κ = 3 then deriv g (x 3) else 0 := by
  have h : HasFDerivAt (fun y : Event => g (y 3))
      (deriv g (x 3) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) x :=
    (hg (x 3)).hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_apply 3 x)
  rw [partialDeriv, h.fderiv]
  rcases eq_or_ne κ 3 with rfl | hκ
  · simp
  · simp [hκ, hκ.symm]

private theorem partialDeriv_ekmanPressure (ρ Ω U : ℝ) (κ : Fin 4) (x : Event) :
    partialDeriv κ (ekmanPressure ρ Ω U) x = if κ = 2 then -(ρ * (2 * Ω) * U) else 0 := by
  have h : HasFDerivAt (ekmanPressure ρ Ω U)
      (-(ρ * (2 * Ω) * U) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2) x :=
    (hasFDerivAt_apply 2 x).const_mul _
  rw [partialDeriv, h.fderiv]
  rcases eq_or_ne κ 2 with rfl | hκ
  · simp
  · simp [hκ, hκ.symm]

/-- The Navier–Stokes equations in the rotating frame for a velocity `a(x₃)` that depends on the
height alone. -/
theorem solvesNavierStokes_profile_iff {lam μ ρ Ω U : ℝ} {a : ℝ → Fin 3 → ℝ}
    (ha : ContDiff ℝ 2 a) :
    SolvesNavierStokes lam μ (fun _ => ρ) (fun x => a (x 3)) (ekmanPressure ρ Ω U)
        (-coriolis Ω fun x => a (x 3)) ↔
      ∀ z, ρ * (a z 2 * deriv (fun s => a s 0) z)
          = μ * deriv (deriv fun s => a s 0) z + ρ * (2 * Ω) * a z 1
        ∧ ρ * (a z 2 * deriv (fun s => a s 1) z)
          = ρ * (2 * Ω) * U + μ * deriv (deriv fun s => a s 1) z - ρ * (2 * Ω) * a z 0
        ∧ ρ * (a z 2 * deriv (fun s => a s 2) z)
          = μ * deriv (deriv fun s => a s 2) z
            + (lam + μ) * deriv (deriv fun s => a s 2) z := by
  have hai : ∀ i, ContDiff ℝ 2 fun s => a s i := contDiff_pi.1 ha
  have d1 : ∀ i, Differentiable ℝ fun s => a s i := fun i => (hai i).differentiable two_ne_zero
  have d2 : ∀ i, Differentiable ℝ (deriv fun s => a s i) := fun i =>
    ((contDiff_succ_iff_deriv.1
      (show ContDiff ℝ (1 + 1) fun s => a s i from hai i)).2.2).differentiable one_ne_zero
  have m : ∀ (x : Event) i, materialDeriv (fun x => a (x 3)) (fun y => a (y 3) i) x
      = a (x 3) 2 * deriv (fun s => a s i) (x 3) := by
    intro x i
    simp only [materialDeriv, partialDeriv_height (d1 i), Fin.sum_univ_three,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl,
      Fin.reduceEq, ite_true, ite_false, mul_zero, add_zero, zero_add]
  have lap : ∀ (x : Event) i, spatialLaplacian (fun y : Event => a (y 3) i) x
      = deriv (deriv fun s => a s i) (x 3) := by
    intro x i
    have h : ∀ κ : Fin 4, (partialDeriv κ fun y : Event => a (y 3) i)
        = fun y => if κ = 3 then deriv (fun s => a s i) (y 3) else 0 := fun κ =>
      funext fun y => partialDeriv_height (d1 i) κ y
    simp only [spatialLaplacian, h, Fin.sum_univ_three, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl, Fin.reduceEq, ite_true,
      ite_false, partialDeriv_const, zero_add, partialDeriv_height (d2 i)]
  have div : spatialDiv (fun x : Event => a (x 3)) = fun x => deriv (fun s => a s 2) (x 3) := by
    funext x
    simp only [spatialDiv, Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (2 : Fin 3).succ = 3 from rfl, partialDeriv_height (d1 _), Fin.reduceEq, ite_true,
      ite_false, zero_add]
  have gdiv : ∀ (x : Event) (κ : Fin 4), partialDeriv κ (spatialDiv fun x : Event => a (x 3)) x
      = if κ = 3 then deriv (deriv fun s => a s 2) (x 3) else 0 := fun x κ => by
    rw [div, partialDeriv_height (d2 2)]
  have eqs : ∀ x : Event, (∀ i, (fun _ : Event => ρ) x
        * materialDeriv (fun x => a (x 3)) (fun y => a (y 3) i) x
        = -partialDeriv i.succ (ekmanPressure ρ Ω U) x
          + μ * spatialLaplacian (fun y : Event => a (y 3) i) x
          + (lam + μ) * partialDeriv i.succ (spatialDiv fun x : Event => a (x 3)) x
          + (fun _ : Event => ρ) x * (-coriolis Ω fun x => a (x 3)) x i) ↔
      (ρ * (a (x 3) 2 * deriv (fun s => a s 0) (x 3))
          = μ * deriv (deriv fun s => a s 0) (x 3) + ρ * (2 * Ω) * a (x 3) 1
        ∧ ρ * (a (x 3) 2 * deriv (fun s => a s 1) (x 3))
          = ρ * (2 * Ω) * U + μ * deriv (deriv fun s => a s 1) (x 3) - ρ * (2 * Ω) * a (x 3) 0
        ∧ ρ * (a (x 3) 2 * deriv (fun s => a s 2) (x 3))
          = μ * deriv (deriv fun s => a s 2) (x 3)
            + (lam + μ) * deriv (deriv fun s => a s 2) (x 3)) := by
    intro x
    simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, m, lap, gdiv,
      partialDeriv_ekmanPressure, Pi.neg_apply, coriolis, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (2 : Fin 3).succ = 3 from rfl, Fin.reduceEq, ite_true, ite_false]
    refine and_congr ?_ (and_congr ?_ ?_) <;> constructor <;> intro h <;> linear_combination h
  constructor
  · intro H z
    exact (eqs ![0, 0, 0, z]).1 fun i => H.eq _ i
  · intro H
    refine ⟨contDiff_pi.2 fun i => (hai i).comp (contDiff_pi.1 (contDiff_id (E := Event)) 3),
      contDiff_const.mul (contDiff_pi.1 (contDiff_id (E := Event)) 2), fun x i => (eqs x).2 (H _) i⟩

private theorem deriv_deriv_re_im {w : ℝ → ℂ} (hw : ContDiff ℝ 2 w) :
    (deriv fun s => (w s).re) = (fun s => (deriv w s).re)
      ∧ (deriv fun s => (w s).im) = (fun s => (deriv w s).im)
      ∧ (∀ z, deriv (deriv fun s => (w s).re) z = (deriv (deriv w) z).re)
      ∧ ∀ z, deriv (deriv fun s => (w s).im) z = (deriv (deriv w) z).im := by
  have d1 : ∀ z, HasDerivAt w (deriv w z) z := fun z =>
    (hw.differentiable two_ne_zero z).hasDerivAt
  have d2 : ∀ z, HasDerivAt (deriv w) (deriv (deriv w) z) z := fun z =>
    (((contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) w from hw)).2.2).differentiable
      one_ne_zero z).hasDerivAt
  have r : (deriv fun s => (w s).re) = fun s => (deriv w s).re :=
    funext fun z => (reCLM.hasFDerivAt.comp_hasDerivAt z (d1 z)).deriv
  have i : (deriv fun s => (w s).im) = fun s => (deriv w s).im :=
    funext fun z => (imCLM.hasFDerivAt.comp_hasDerivAt z (d1 z)).deriv
  refine ⟨r, i, fun z => ?_, fun z => ?_⟩
  · rw [r]
    exact (reCLM.hasFDerivAt.comp_hasDerivAt z (d2 z)).deriv
  · rw [i]
    exact (imCLM.hasFDerivAt.comp_hasDerivAt z (d2 z)).deriv

/-- **The equation of Ekman's layer**: the horizontal velocity `w(x₃)` solves the Navier–Stokes
equations in the rotating frame with the pressure of the geostrophic flow `(U, 0)` if and only if
`ν w'' = i f (w − U)`. -/
theorem solvesNavierStokes_layerVelocity_iff {lam μ ρ Ω U : ℝ} (hρ : ρ ≠ 0) {w : ℝ → ℂ}
    (hw : ContDiff ℝ 2 w) :
    SolvesNavierStokes lam μ (fun _ => ρ) (layerVelocity w) (ekmanPressure ρ Ω U)
        (-coriolis Ω (layerVelocity w)) ↔
      ∀ z, (μ / ρ : ℝ) * deriv (deriv w) z = I * (2 * Ω : ℝ) * (w z - U) := by
  have ha : ContDiff ℝ 2 fun s => (![(w s).re, (w s).im, 0] : Fin 3 → ℝ) := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact reCLM.contDiff.comp hw
    · exact imCLM.contDiff.comp hw
    · exact contDiff_const
  obtain ⟨-, -, r2, i2⟩ := deriv_deriv_re_im hw
  unfold layerVelocity
  rw [solvesNavierStokes_profile_iff ha]
  refine forall_congr' fun z => ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, mul_zero,
    deriv_const', r2, i2, add_zero, and_true]
  rw [Complex.ext_iff]
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, sub_re, sub_im, zero_mul,
    mul_zero, sub_zero, add_zero, zero_add, one_mul, zero_sub]
  refine and_congr ?_ ?_ <;> rw [div_mul_eq_mul_div, div_eq_iff hρ] <;> constructor <;>
    intro h <;> linear_combination -h

section Rate

variable {ν f : ℝ}

theorem ekmanDepth_pos (hν : 0 < ν) (hf : 0 < f) : 0 < ekmanDepth ν f :=
  Real.sqrt_pos.2 (by positivity)

theorem re_ekmanRate (hν : 0 < ν) (hf : 0 < f) : 0 < (ekmanRate ν f).re := by
  have h := ekmanDepth_pos hν hf
  rw [ekmanRate, div_ofReal_re]
  simpa using h

theorem ekmanRate_ne_zero (hν : 0 < ν) (hf : 0 < f) : ekmanRate ν f ≠ 0 := fun h => by
  simpa [h] using re_ekmanRate hν hf

/-- `λ² = i f/ν`. -/
theorem ekmanRate_sq (hν : 0 < ν) (hf : 0 < f) : ν * ekmanRate ν f ^ 2 = I * f := by
  have hd : (ekmanDepth ν f : ℂ) ≠ 0 := ofReal_ne_zero.2 (ekmanDepth_pos hν hf).ne'
  have hs : (ekmanDepth ν f : ℂ) ^ 2 = 2 * ν / f := by
    have h : ekmanDepth ν f ^ 2 = 2 * ν / f := Real.sq_sqrt (by positivity)
    exact_mod_cast congrArg ((↑) : ℝ → ℂ) h
  have hf' : (f : ℂ) ≠ 0 := ofReal_ne_zero.2 hf.ne'
  have hν' : (ν : ℂ) ≠ 0 := ofReal_ne_zero.2 hν.ne'
  have i2 : (1 + I) ^ 2 = 2 * I := by
    rw [add_sq, I_sq]
    ring
  rw [ekmanRate, div_pow, hs, i2]
  field_simp

private theorem hasDerivAt_cexp (m : ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => exp (m * r)) (m * exp (m * s)) s := by
  rw [mul_comm]
  simpa using (((hasDerivAt_id s).ofReal_comp).const_mul m).cexp

private theorem contDiff_cexp (m : ℂ) : ContDiff ℝ 2 fun r : ℝ => exp (m * r) :=
  (contDiff_const.mul ofRealCLM.contDiff).cexp

theorem contDiff_ekmanSpiral (U : ℝ) : ContDiff ℝ 2 (ekmanSpiral ν f U) := by
  have h := contDiff_cexp (-ekmanRate ν f)
  simp only [neg_mul] at h
  exact contDiff_const.mul (contDiff_const.sub h)

theorem contDiff_windDrift (τ : ℝ) : ContDiff ℝ 2 (windDrift ν f τ) :=
  contDiff_const.mul (contDiff_cexp _)

theorem hasDerivAt_ekmanSpiral (U z : ℝ) :
    HasDerivAt (ekmanSpiral ν f U) (U * ekmanRate ν f * exp (-ekmanRate ν f * z)) z := by
  have h := ((hasDerivAt_cexp (-ekmanRate ν f) z).const_sub 1).const_mul (U : ℂ)
  unfold ekmanSpiral
  simp only [neg_mul, neg_neg, ← mul_assoc] at h ⊢
  exact h

/-- At the plate the flow has the direction of `1 + i`, at `45°` to the flow `(U, 0)` above. -/
theorem hasDerivAt_ekmanSpiral_zero (U : ℝ) :
    HasDerivAt (ekmanSpiral ν f U) (U * (1 + I) / ekmanDepth ν f) 0 := by
  refine (hasDerivAt_ekmanSpiral U 0).congr_deriv ?_
  rw [ofReal_zero, mul_zero, exp_zero, mul_one, ekmanRate, mul_div_assoc]

end Rate

section Flows

variable {lam μ ρ Ω U τ : ℝ}

/-- The spiral of Ekman solves the Navier–Stokes equations in the rotating frame. -/
theorem solvesNavierStokes_ekmanSpiral (hρ : 0 < ρ) (hμ : 0 < μ) (hΩ : 0 < Ω) :
    SolvesNavierStokes lam μ (fun _ => ρ) (layerVelocity (ekmanSpiral (μ / ρ) (2 * Ω) U))
      (ekmanPressure ρ Ω U)
      (-coriolis Ω (layerVelocity (ekmanSpiral (μ / ρ) (2 * Ω) U))) := by
  have hν : 0 < μ / ρ := div_pos hμ hρ
  have hf : 0 < 2 * Ω := by positivity
  rw [solvesNavierStokes_layerVelocity_iff hρ.ne' (contDiff_ekmanSpiral U)]
  intro z
  have d1 : deriv (ekmanSpiral (μ / ρ) (2 * Ω) U) = fun z : ℝ =>
      U * ekmanRate (μ / ρ) (2 * Ω) * exp (-ekmanRate (μ / ρ) (2 * Ω) * z) :=
    funext fun z => (hasDerivAt_ekmanSpiral U z).deriv
  rw [d1, ((hasDerivAt_cexp _ z).const_mul _).deriv, ← ekmanRate_sq hν hf, ekmanSpiral,
    neg_mul]
  ring_nf

/-- **The spiral of Ekman is the only bounded flow above the plate**: a flow that depends on the
height alone, has no divergence, solves the Navier–Stokes equations in the rotating frame with the
pressure of the geostrophic flow `(U, 0)`, vanishes on the plate `x₃ = 0` and stays bounded above
it is the spiral. -/
theorem eq_ekmanSpiral_of_bounded (hρ : 0 < ρ) (hμ : 0 < μ) (hΩ : 0 < Ω) {a : ℝ → Fin 3 → ℝ}
    (ha : ContDiff ℝ 2 a)
    (H : SolvesNavierStokes lam μ (fun _ => ρ) (fun x => a (x 3)) (ekmanPressure ρ Ω U)
      (-coriolis Ω fun x => a (x 3)))
    (hdiv : ∀ x, spatialDiv (fun x : Event => a (x 3)) x = 0) (h0 : a 0 = 0)
    (hb : ∃ C, ∀ z, 0 ≤ z → ‖a z‖ ≤ C) :
    ∀ z, 0 ≤ z → (fun i => a z i) = ![(ekmanSpiral (μ / ρ) (2 * Ω) U z).re,
      (ekmanSpiral (μ / ρ) (2 * Ω) U z).im, 0] := by
  have hν : 0 < μ / ρ := div_pos hμ hρ
  have hf : 0 < 2 * Ω := by positivity
  have d1 : ∀ i, Differentiable ℝ fun s => a s i := fun i =>
    (contDiff_pi.1 ha i).differentiable two_ne_zero
  have a2' : ∀ z, deriv (fun s => a s 2) z = 0 := by
    intro z
    have e := hdiv ![0, 0, 0, z]
    have h : ∀ (i : Fin 3) (κ : Fin 4),
        partialDeriv κ (fun y : Event => a (y 3) i) ![0, 0, 0, z]
          = if κ = 3 then deriv (fun s => a s i) z else 0 := fun i κ =>
      partialDeriv_height (d1 i) κ _
    simpa only [spatialDiv, Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (2 : Fin 3).succ = 3 from rfl, h, Fin.reduceEq, ite_true, ite_false, zero_add] using e
  have a2 : ∀ z, a z 2 = 0 := fun z => by
    rw [is_const_of_deriv_eq_zero (d1 2) a2' z 0, h0, Pi.zero_apply]
  -- the complex profile
  set w : ℝ → ℂ := fun s => a s 0 + a s 1 * I with hw
  have cw : ContDiff ℝ 2 w := (ofRealCLM.contDiff.comp (contDiff_pi.1 ha 0)).add
    ((ofRealCLM.contDiff.comp (contDiff_pi.1 ha 1)).mul contDiff_const)
  have e : (fun x : Event => a (x 3)) = layerVelocity w := by
    funext x i
    fin_cases i <;> simp [layerVelocity, hw, a2]
  rw [e, solvesNavierStokes_layerVelocity_iff hρ.ne' cw] at H
  have dw : ∀ z, HasDerivAt w (deriv w z) z := fun z =>
    (cw.differentiable two_ne_zero z).hasDerivAt
  have cw1 := (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) w from cw)).2.2
  have dw' : ∀ z, HasDerivAt (deriv w) (deriv (deriv w) z) z := fun z =>
    (cw1.differentiable one_ne_zero z).hasDerivAt
  obtain ⟨C, hC⟩ := hb
  have key := eq_exp_of_bounded (y := fun s => w s - U) (y' := deriv w)
    (l := ekmanRate (μ / ρ) (2 * Ω)) (re_ekmanRate hν hf)
    (cw.continuous.sub continuous_const).continuousOn cw1.continuous.continuousOn
    (fun s _ => (dw s).sub_const _)
    (fun s _ => (dw' s).congr_deriv (by
      have hν' : ((μ / ρ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hν.ne'
      refine mul_left_cancel₀ hν' ?_
      rw [H s, ← ekmanRate_sq hν hf, mul_assoc]))
    ⟨C + C + ‖(U : ℂ)‖, fun s hs => by
      refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_real]
        exact (norm_le_pi_norm (a s) 0).trans (hC s hs)
      · rw [norm_mul, norm_I, mul_one, norm_real]
        exact (norm_le_pi_norm (a s) 1).trans (hC s hs)⟩
  intro z hz
  have w0 : w 0 = 0 := by simp [hw, h0]
  have h : w z = ekmanSpiral (μ / ρ) (2 * Ω) U z := by
    have h := key.1 z hz
    rw [w0, zero_sub] at h
    rw [ekmanSpiral]
    linear_combination h
  have := congrFun (congrFun e ![0, 0, 0, z])
  funext i
  refine (this i).trans ?_
  rw [← h]
  rfl

/-- **The transport of the boundary layer** towards the lower pressure: `∫₀^∞ u₂ = Uδ/2`. -/
theorem integral_im_ekmanSpiral {ν f : ℝ} (hν : 0 < ν) (hf : 0 < f) (U : ℝ) :
    ∫ z in Ioi (0 : ℝ), (ekmanSpiral ν f U z).im = U * ekmanDepth ν f / 2 := by
  have hl : (-ekmanRate ν f).re < 0 := by simpa using re_ekmanRate hν hf
  have hd := (ekmanDepth_pos hν hf).ne'
  have int : IntegrableOn (fun z : ℝ => -(U : ℂ) * exp (-ekmanRate ν f * z)) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi hl 0).const_mul _
  have e : ∀ z : ℝ, (ekmanSpiral ν f U z).im
      = RCLike.im (-(U : ℂ) * exp (-ekmanRate ν f * z)) := by
    intro z
    rw [ekmanSpiral, neg_mul (ekmanRate ν f), RCLike.im_to_complex, mul_sub, mul_one, sub_im,
      ofReal_im, neg_mul, neg_im, zero_sub]
  simp only [e]
  rw [integral_im int, integral_const_mul, integral_exp_mul_complex_Ioi hl, ofReal_zero,
    mul_zero, exp_zero]
  have v : -(U : ℂ) * (-1 / -ekmanRate ν f) = -((U * ekmanDepth ν f / 2 : ℝ) : ℂ) * (1 - I) := by
    have h1 : (1 : ℂ) + I ≠ 0 := fun h => by simpa using congrArg re h
    have hd' : (ekmanDepth ν f : ℂ) ≠ 0 := ofReal_ne_zero.2 hd
    have i2 : (1 - I) * (1 + I) = 2 := by
      ring_nf
      rw [I_sq]
      ring
    rw [ekmanRate, neg_div_neg_eq, one_div_div]
    push_cast
    field_simp
    linear_combination i2 + (1 - (U : ℂ)) * I_sq
  rw [v]
  simp

/-- **Ekman's wind drift** solves the Navier–Stokes equations in the rotating frame without a
pressure gradient. -/
theorem solvesNavierStokes_windDrift (hρ : 0 < ρ) (hμ : 0 < μ) (hΩ : 0 < Ω) :
    SolvesNavierStokes lam μ (fun _ => ρ) (layerVelocity (windDrift (μ / ρ) (2 * Ω) τ))
      (ekmanPressure ρ Ω 0) (-coriolis Ω (layerVelocity (windDrift (μ / ρ) (2 * Ω) τ))) := by
  have hν : 0 < μ / ρ := div_pos hμ hρ
  have hf : 0 < 2 * Ω := by positivity
  rw [solvesNavierStokes_layerVelocity_iff hρ.ne' (contDiff_windDrift τ)]
  intro z
  have d1 : deriv (windDrift (μ / ρ) (2 * Ω) τ) = fun z : ℝ =>
      τ / ((μ / ρ : ℝ) * ekmanRate (μ / ρ) (2 * Ω))
        * (ekmanRate (μ / ρ) (2 * Ω) * exp (ekmanRate (μ / ρ) (2 * Ω) * z)) :=
    funext fun z => ((hasDerivAt_cexp _ z).const_mul _).deriv
  rw [d1, (((hasDerivAt_cexp _ z).const_mul _).const_mul _).deriv, ofReal_zero, sub_zero,
    ← ekmanRate_sq hν hf, windDrift]
  ring

/-- The wind drift carries the stress of the wind: `ν w'(0) = τ`. -/
theorem hasDerivAt_windDrift_zero {ν f : ℝ} (hν : 0 < ν) (hf : 0 < f) (τ : ℝ) :
    HasDerivAt (windDrift ν f τ) (τ / ν) 0 := by
  have hl := ekmanRate_ne_zero hν hf
  have hν' : (ν : ℂ) ≠ 0 := ofReal_ne_zero.2 hν.ne'
  refine ((hasDerivAt_cexp (ekmanRate ν f) 0).const_mul
    (τ / (ν * ekmanRate ν f) : ℂ)).congr_deriv ?_
  rw [ofReal_zero, mul_zero, exp_zero]
  field_simp

/-- **The surface moves at `45°` to the right of the wind**: `w(0) = τδ(1 − i)/(2ν)`. -/
theorem windDrift_zero {ν f : ℝ} (hν : 0 < ν) (hf : 0 < f) (τ : ℝ) :
    windDrift ν f τ 0 = (τ * ekmanDepth ν f / (2 * ν) : ℝ) * (1 - I) := by
  have h1 : (1 : ℂ) + I ≠ 0 := fun h => by simpa using congrArg re h
  have hd' : (ekmanDepth ν f : ℂ) ≠ 0 := ofReal_ne_zero.2 (ekmanDepth_pos hν hf).ne'
  have hν' : (ν : ℂ) ≠ 0 := ofReal_ne_zero.2 hν.ne'
  have i2 : (1 - I) * (1 + I) = 2 := by
    ring_nf
    rw [I_sq]
    ring
  rw [windDrift, ofReal_zero, mul_zero, exp_zero, mul_one, ekmanRate]
  push_cast
  field_simp
  linear_combination -i2 + ((τ : ℂ) - 1) * I_sq

/-- **The wind drift is the only bounded one**: a horizontal flow `w(x₃)` that solves the equations
without a pressure gradient, carries the stress `ν w'(0) = τ` at the surface and stays bounded
below it is Ekman's. -/
theorem eq_windDrift_of_bounded (hρ : 0 < ρ) (hμ : 0 < μ) (hΩ : 0 < Ω) {w : ℝ → ℂ}
    (cw : ContDiff ℝ 2 w)
    (H : SolvesNavierStokes lam μ (fun _ => ρ) (layerVelocity w) (ekmanPressure ρ Ω 0)
      (-coriolis Ω (layerVelocity w)))
    (hτ : (μ / ρ : ℝ) * deriv w 0 = τ) (hb : ∃ C, ∀ z ≤ 0, ‖w z‖ ≤ C) :
    ∀ z ≤ 0, w z = windDrift (μ / ρ) (2 * Ω) τ z := by
  have hν : 0 < μ / ρ := div_pos hμ hρ
  have hf : 0 < 2 * Ω := by positivity
  have hν' : ((μ / ρ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hν.ne'
  have hl := ekmanRate_ne_zero hν hf
  rw [solvesNavierStokes_layerVelocity_iff hρ.ne' cw] at H
  have dw : ∀ z, HasDerivAt w (deriv w z) z := fun z =>
    (cw.differentiable two_ne_zero z).hasDerivAt
  have cw1 := (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) w from cw)).2.2
  have dw' : ∀ z, HasDerivAt (deriv w) (deriv (deriv w) z) z := fun z =>
    (cw1.differentiable one_ne_zero z).hasDerivAt
  obtain ⟨C, hC⟩ := hb
  have key := eq_exp_of_bounded (y := fun s => w (-s)) (y' := fun s => -deriv w (-s))
    (l := ekmanRate (μ / ρ) (2 * Ω)) (re_ekmanRate hν hf)
    (cw.continuous.comp continuous_neg).continuousOn
    (cw1.continuous.comp continuous_neg).neg.continuousOn
    (fun s _ => ((dw (-s)).scomp s (hasDerivAt_neg s)).congr_deriv (neg_one_smul ℝ _))
    (fun s _ => (((dw' (-s)).scomp s (hasDerivAt_neg s)).neg).congr_deriv (by
      rw [neg_one_smul, neg_neg]
      refine mul_left_cancel₀ hν' ?_
      rw [H, ofReal_zero, sub_zero, ← ekmanRate_sq hν hf, mul_assoc]))
    ⟨C, fun s hs => hC _ (neg_nonpos.2 hs)⟩
  have w0 : w 0 = τ / ((μ / ρ : ℝ) * ekmanRate (μ / ρ) (2 * Ω)) := by
    have h := key.2
    simp only [neg_zero, neg_inj] at h
    rw [h] at hτ
    rw [eq_div_iff (mul_ne_zero hν' hl), ← hτ]
    ring
  intro z hz
  have h := key.1 (-z) (neg_nonneg.2 hz)
  simp only [neg_neg, neg_zero] at h
  rw [h, w0, windDrift, ofReal_neg, mul_neg, neg_neg]

/-- **Ekman transport**: the total flow below the surface is `−iτ/f`, at a right angle to the right
of the wind, whatever the viscosity. -/
theorem integral_windDrift {ν f : ℝ} (hν : 0 < ν) (hf : 0 < f) (τ : ℝ) :
    ∫ z in Iic (0 : ℝ), windDrift ν f τ z = -(I * (τ / f : ℝ)) := by
  have hl := ekmanRate_ne_zero hν hf
  have hν' : (ν : ℂ) ≠ 0 := ofReal_ne_zero.2 hν.ne'
  have hf' : (f : ℂ) ≠ 0 := ofReal_ne_zero.2 hf.ne'
  have h := ekmanRate_sq hν hf
  simp only [windDrift]
  rw [integral_const_mul, integral_exp_mul_complex_Iic (re_ekmanRate hν hf), ofReal_zero,
    mul_zero, exp_zero, ofReal_div]
  field_simp
  linear_combination (τ : ℂ) * h + (τ : ℂ) * ν * ekmanRate ν f ^ 2 * I_sq
    + (τ : ℂ) * (I - I ^ 2 - 2) * h + (τ : ℂ) * f * (1 - I) * I_sq

end Flows

end PhysicsMath.FluidDynamics.Rotating
