module

public import PhysicsMath.Elasticity.Statics.Basic
public import PhysicsMath.Mathematics.AnnulusIntegrals

/-!
# Torsion of a round rod: why a tube is as good as a rod

Twisting a round rod or tube by the angle `φ` per length is the displacement `φ z (-y, x, 0)`. It
is an equilibrium with free sides, and the torque is `mu φ π (R₂⁴ - R₁⁴)/2`. At the same mass, a
tube is much stiffer than a solid rod.

## Physical assumptions
- Linear isotropic elasticity (`Linear/Postulates.lean`).

## Main definitions
- `torsionDisp φ`, `torsionTorque lam mu φ R₁ R₂ h`

## Main results
- `isEquilibriumAt_torsionDisp`, `torsion_sides_free`
- `torsionTorque_eq`: `mu φ π (R₂⁴ - R₁⁴)/2`
- `torsionTorque_tube`: the tube and the solid rod of the same mass

## Not covered
Rods whose cross section is not round, which warp.

## References
- L. D. Landau, E. M. Lifshitz, *Theory of Elasticity*, §16
-/

@[expose] public section

open MeasureTheory PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
  PhysicsMath.Elasticity.Linear
open Real

namespace PhysicsMath.Elasticity.Statics

variable {lam mu φ R R₁ R₂ h : ℝ} {x : Event}

/-- The twist by the angle `φ` per length: the cross section at the height `z` turns by `φ z`. -/
noncomputable def torsionDisp (φ : ℝ) : VectorField :=
  fun x => ![-φ * (x 3 * x 2), φ * (x 3 * x 1), 0]

private theorem partialDeriv_mul_coord (c : ℝ) (a b κ : Fin 4) :
    partialDeriv κ (fun y : Event => c * (y a * y b))
      = fun x => c * ((Pi.single κ 1 : Event) a * x b + x a * (Pi.single κ 1 : Event) b) := by
  funext x
  have h : HasFDerivAt (fun y : Event => c * (y a * y b))
      (c • (x a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) b
        + x b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a)) x :=
    ((hasFDerivAt_apply a x).mul (hasFDerivAt_apply b x)).const_mul c
  rw [partialDeriv, h.fderiv]
  simp
  ring

private theorem partialDeriv_affine (c d e : ℝ) (a b κ : Fin 4) (x : Event) :
    partialDeriv κ (fun y : Event => c * (d * y b + y a * e)) x
      = c * (d * (Pi.single κ 1 : Event) b + (Pi.single κ 1 : Event) a * e) := by
  have h : HasFDerivAt (fun y : Event => c * (d * y b + y a * e))
      (c • (d • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) b
        + e • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a)) x :=
    (((hasFDerivAt_apply b x).const_mul d).add ((hasFDerivAt_apply a x).mul_const e)).const_mul c
  rw [partialDeriv, h.fderiv]
  simp
  ring

/-- The displacement gradient of the twist. -/
private theorem gradient_torsionDisp (φ : ℝ) (x : Event) :
    gradient (torsionDisp φ) x
      = !![0, -(φ * x 3), -(φ * x 2); φ * x 3, 0, φ * x 1; 0, 0, 0] := by
  have h0 : (fun y => torsionDisp φ y 0) = fun y : Event => -φ * (y 3 * y 2) := rfl
  have h1 : (fun y => torsionDisp φ y 1) = fun y : Event => φ * (y 3 * y 1) := rfl
  have h2 : (fun y => torsionDisp φ y 2) = fun _ : Event => (0 : ℝ) := rfl
  have e0 : ∀ κ, partialDeriv κ (fun y => torsionDisp φ y 0) x
      = -φ * ((Pi.single κ 1 : Event) 3 * x 2 + x 3 * (Pi.single κ 1 : Event) 2) := fun κ => by
    rw [h0, partialDeriv_mul_coord]
  have e1 : ∀ κ, partialDeriv κ (fun y => torsionDisp φ y 1) x
      = φ * ((Pi.single κ 1 : Event) 3 * x 1 + x 3 * (Pi.single κ 1 : Event) 1) := fun κ => by
    rw [h1, partialDeriv_mul_coord]
  have e2 : ∀ κ, partialDeriv κ (fun y => torsionDisp φ y 2) x = 0 := fun κ => by
    simp [h2, partialDeriv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gradient, e0, e1, e2]

/-- **The twisted rod is in equilibrium.** -/
theorem isEquilibriumAt_torsionDisp (lam mu φ : ℝ) (x : Event) :
    IsEquilibriumAt lam mu (torsionDisp φ) x := by
  have h0 : (fun y => torsionDisp φ y 0) = fun y : Event => -φ * (y 3 * y 2) := rfl
  have h1 : (fun y => torsionDisp φ y 1) = fun y : Event => φ * (y 3 * y 1) := rfl
  have h2 : (fun y => torsionDisp φ y 2) = fun _ : Event => (0 : ℝ) := rfl
  have hc : ContDiff ℝ 2 (torsionDisp φ) := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 3).mul
        (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 2))
    · exact contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 3).mul
        (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 1))
    · exact contDiff_const
  have hdiv : spatialDiv (torsionDisp φ) = fun _ => 0 := by
    funext y
    rw [← trace_gradient, gradient_torsionDisp, Matrix.trace_fin_three]
    simp
  have hlap : ∀ i : Fin 3, spatialLaplacian (fun y => torsionDisp φ y i) x = 0 := by
    intro i
    have h3 : ∀ (c : ℝ) (a b : Fin 4), a ≠ b →
        spatialLaplacian (fun y : Event => c * (y a * y b)) x = 0 := by
      intro c a b hab
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [partialDeriv_mul_coord, partialDeriv_affine]
      rcases eq_or_ne j.succ a with e | e
      · have : j.succ ≠ b := e ▸ hab
        simp [Ne.symm this]
      · simp [Ne.symm e]
    fin_cases i
    · exact h3 (-φ) 3 2 (by decide)
    · exact h3 φ 3 1 (by decide)
    · have hz : ∀ κ, partialDeriv κ (fun _ : Event => (0 : ℝ)) = fun _ => 0 := fun κ => by
        funext y
        simp [partialDeriv]
      simp [h2, spatialLaplacian, hz]
  refine ⟨hc.contDiffAt, fun i => ?_⟩
  rw [hdiv, hlap]
  simp [partialDeriv]

/-- The stresses of the twist: `σ_xz = -mu φ y`, `σ_yz = mu φ x`, and all others vanish. -/
theorem stress_torsionDisp (lam mu φ : ℝ) (x : Event) :
    stress lam mu (torsionDisp φ) x
      = !![0, 0, -(mu * φ * x 2); 0, 0, mu * φ * x 1; -(mu * φ * x 2), mu * φ * x 1, 0] := by
  unfold stress
  rw [gradient_torsionDisp]
  ext i j
  fin_cases i <;> fin_cases j <;> 
    simp [isotropicStress, Matrix.trace_fin_three, Matrix.vecHead, Matrix.vecTail, mul_assoc]

/-- **The sides are free**: the traction on a cylinder around the axis vanishes. -/
theorem torsion_sides_free (lam mu φ : ℝ) (x : Event) (i : Fin 3) :
    stress lam mu (torsionDisp φ) x i 0 * x 1 + stress lam mu (torsionDisp φ) x i 1 * x 2 = 0 := by
  rw [stress_torsionDisp]
  fin_cases i <;> simp
  ring

/-- The **torque** `∫ (x σ_yz - y σ_xz)` on the cross section `R₁ < r ≤ R₂` at the height `h`. -/
noncomputable def torsionTorque (lam mu φ R₁ R₂ h : ℝ) : ℝ :=
  ∫ z in annulus R₁ R₂, (z.re * stress lam mu (torsionDisp φ) ![0, z.re, z.im, h] 1 2
    - z.im * stress lam mu (torsionDisp φ) ![0, z.re, z.im, h] 0 2)

/-- **The torque of a twisted tube** is `mu φ π (R₂⁴ - R₁⁴)/2`. -/
theorem torsionTorque_eq (h0 : 0 ≤ R₁) (hR : R₁ ≤ R₂) (lam mu φ h : ℝ) :
    torsionTorque lam mu φ R₁ R₂ h = mu * φ * π * (R₂ ^ 4 - R₁ ^ 4) / 2 := by
  have h1 : ∀ z : ℂ, z.re * stress lam mu (torsionDisp φ) ![0, z.re, z.im, h] 1 2
      - z.im * stress lam mu (torsionDisp φ) ![0, z.re, z.im, h] 0 2 = mu * φ * ‖z‖ ^ 2 := by
    intro z
    rw [stress_torsionDisp, Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  unfold torsionTorque
  simp only [h1]
  rw [integral_const_mul, integral_annulus (fun r => r ^ 2) h0 hR]
  have h2 : ∫ r in R₁..R₂, r * r ^ 2 = (R₂ ^ 4 - R₁ ^ 4) / 4 := by
    simp only [← pow_succ']
    rw [integral_pow]
    norm_num
  rw [h2]
  ring

/-- **A tube against a rod of the same mass**: with `R₂² - R₁² = R²` the torque of the tube is that
of the solid rod of radius `R` times `1 + 2 R₁²/R²`. -/
theorem torsionTorque_tube (h0 : 0 ≤ R₁) (hR : 0 < R) (h2 : 0 ≤ R₂)
    (hm : R₂ ^ 2 - R₁ ^ 2 = R ^ 2) (lam mu φ h : ℝ) :
    torsionTorque lam mu φ R₁ R₂ h
      = (1 + 2 * R₁ ^ 2 / R ^ 2) * torsionTorque lam mu φ 0 R h := by
  have h3 : R₁ ≤ R₂ := (pow_le_pow_iff_left₀ h0 h2 two_ne_zero).1 (by nlinarith [sq_nonneg R])
  rw [torsionTorque_eq h0 h3, torsionTorque_eq le_rfl hR.le]
  have h4 : R₂ ^ 2 = R ^ 2 + R₁ ^ 2 := by linear_combination hm
  have h5 : R₂ ^ 4 - R₁ ^ 4 = R ^ 2 * (R ^ 2 + 2 * R₁ ^ 2) := by
    rw [show R₂ ^ 4 = (R₂ ^ 2) ^ 2 by ring, h4]
    ring
  rw [h5]
  field_simp
  ring

end PhysicsMath.Elasticity.Statics
