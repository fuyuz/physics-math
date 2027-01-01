module

public import Mathlib.MeasureTheory.Group.Integral
public import PhysicsMath.ParticlePhysics.Skyrmions.EnergyBound

/-!
# Two Skyrmions far apart

Two fields, each equal to `1` where the other one is not: for the product `U₁ U₂` the energies and
the baryon numbers add up.

## Physical assumptions
Those of `Energy.lean`.

## Main definitions
- `pionProduct φ₁ φ₂`: the field `U₁ U₂`

## Main results
- `energy_and_baryonNumber_pionProduct`, `energy_and_baryonNumber_pionProduct_translate`

## Not covered
Fields with overlapping tails, and the forces between Skyrmions.

## References
- T. H. R. Skyrme, *A unified field theory of mesons and baryons*, Nucl. Phys. **31**, 556 (1962)
-/

@[expose] public section

open MeasureTheory Filter Matrix PhysicsMath.Mathematics
  PhysicsMath.ParticlePhysics.ChiralSymmetry
open scoped ContDiff Topology

namespace PhysicsMath.ParticlePhysics.Skyrmions

/-! ### Two fields far apart -/

variable {φ₁ φ₂ : (Fin 3 → ℝ) → Fin 4 → ℝ}

/-- The field of the product `U₁ U₂`. -/
noncomputable def pionProduct (φ₁ φ₂ : (Fin 3 → ℝ) → Fin 4 → ℝ) (x : Fin 3 → ℝ) : Fin 4 → ℝ :=
  fieldOfMatrix (sigmaMatrix (φ₁ x) * sigmaMatrix (φ₂ x))

private theorem skyrmeCurrent_congr {ψ χ : (Fin 3 → ℝ) → Fin 4 → ℝ} {x : Fin 3 → ℝ}
    (h : ψ =ᶠ[𝓝 x] χ) : skyrmeCurrent ψ x = skyrmeCurrent χ x := by
  simp only [skyrmeCurrent, partialDeriv, h.fderiv_eq, h.eq_of_nhds]

private theorem skyrmeCurrent_of_eventually_vacuum {ψ : (Fin 3 → ℝ) → Fin 4 → ℝ}
    {x : Fin 3 → ℝ} (h : ψ =ᶠ[𝓝 x] fun _ => Pi.single 0 1) : skyrmeCurrent ψ x = 0 := by
  rw [skyrmeCurrent_congr h]
  ext i a
  simp [skyrmeCurrent, frameCoefficients]

private theorem pionProduct_eventually {x : Fin 3 → ℝ}
    (h : φ₁ =ᶠ[𝓝 x] fun _ => Pi.single 0 1) : pionProduct φ₁ φ₂ =ᶠ[𝓝 x] φ₂ := by
  filter_upwards [h] with y hy
  rw [pionProduct, hy, sigmaMatrix_single_zero, Matrix.one_mul, fieldOfMatrix_sigmaMatrix]

private theorem pionProduct_eventually' {x : Fin 3 → ℝ}
    (h : φ₂ =ᶠ[𝓝 x] fun _ => Pi.single 0 1) : pionProduct φ₁ φ₂ =ᶠ[𝓝 x] φ₁ := by
  filter_upwards [h] with y hy
  rw [pionProduct, hy, sigmaMatrix_single_zero, Matrix.mul_one, fieldOfMatrix_sigmaMatrix]

/-- **Two fields far apart**: if near every point one of `U₁`, `U₂` equals `1`, then `U₁ U₂` is a
pion field whose energy and baryon number are the sums of those of the two. -/
theorem energy_and_baryonNumber_pionProduct (h₁ : IsPionField φ₁) (h₂ : IsPionField φ₂)
    (hsep : ∀ x, (φ₁ =ᶠ[𝓝 x] fun _ => Pi.single 0 1) ∨ φ₂ =ᶠ[𝓝 x] fun _ => Pi.single 0 1)
    (i₁ : Integrable (skyrmeDensity φ₁)) (i₂ : Integrable (skyrmeDensity φ₂)) :
    IsPionField (pionProduct φ₁ φ₂)
      ∧ ∫ x, skyrmeDensity (pionProduct φ₁ φ₂) x
        = (∫ x, skyrmeDensity φ₁ x) + ∫ x, skyrmeDensity φ₂ x
      ∧ baryonNumber (pionProduct φ₁ φ₂) = baryonNumber φ₁ + baryonNumber φ₂ := by
  have hJ : ∀ x, (skyrmeCurrent φ₁ x = 0 ∧ skyrmeCurrent (pionProduct φ₁ φ₂) x
        = skyrmeCurrent φ₂ x)
      ∨ (skyrmeCurrent φ₂ x = 0 ∧ skyrmeCurrent (pionProduct φ₁ φ₂) x = skyrmeCurrent φ₁ x) :=
    fun x => (hsep x).imp
      (fun h => ⟨skyrmeCurrent_of_eventually_vacuum h,
        skyrmeCurrent_congr (pionProduct_eventually h)⟩)
      fun h => ⟨skyrmeCurrent_of_eventually_vacuum h,
        skyrmeCurrent_congr (pionProduct_eventually' h)⟩
  have hadd : ∀ (F : Matrix (Fin 3) (Fin 3) ℝ → ℝ), F 0 = 0 → ∀ x,
      F (skyrmeCurrent (pionProduct φ₁ φ₂) x)
        = F (skyrmeCurrent φ₁ x) + F (skyrmeCurrent φ₂ x) := by
    intro F hF x
    rcases hJ x with ⟨h0, h⟩ | ⟨h0, h⟩
    · rw [h, h0, hF, zero_add]
    · rw [h, h0, hF, add_zero]
  have hdet : ∀ ψ : (Fin 3 → ℝ) → Fin 4 → ℝ, IsPionField ψ → Integrable (skyrmeDensity ψ) →
      Integrable fun x => (skyrmeCurrent ψ x).det := by
    intro ψ hψ hi
    refine (hi.div_const 6).mono'
      (continuous_skyrmeCurrent hψ.contDiff).matrix_det.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have := six_mul_abs_det_le (skyrmeCurrent ψ x)
    rw [Real.norm_eq_abs, skyrmeDensity, quadraticDensity, quarticDensity]
    linarith
  have hP : IsPionField (pionProduct φ₁ φ₂) := by
    refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, fun x => ?_⟩
    · rcases hsep x with h | h
      · exact h₂.contDiff.contDiffAt.congr_of_eventuallyEq (pionProduct_eventually h)
      · exact h₁.contDiff.contDiffAt.congr_of_eventuallyEq (pionProduct_eventually' h)
    · rcases hsep x with h | h
      · rw [(pionProduct_eventually h).eq_of_nhds]
        exact h₂.unit x
      · rw [(pionProduct_eventually' h).eq_of_nhds]
        exact h₁.unit x
  refine ⟨hP, ?_, ?_⟩
  · rw [← integral_add i₁ i₂]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    exact hadd (fun J => matrixSqSum J + matrixSqSum (cofactorMatrix J))
      (by simp [matrixSqSum, cofactorMatrix]) x
  · rw [baryonNumber, baryonNumber, baryonNumber, ← mul_add,
      ← integral_add (hdet _ h₁ i₁) (hdet _ h₂ i₂)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    exact hadd Matrix.det (by simp) x

private theorem skyrmeCurrent_comp_sub (ψ : (Fin 3 → ℝ) → Fin 4 → ℝ) (a x : Fin 3 → ℝ) :
    skyrmeCurrent (fun y => ψ (y - a)) x = skyrmeCurrent ψ (x - a) := by
  simp only [skyrmeCurrent, partialDeriv, fderiv_comp_sub]

/-- **Two localized fields moved far apart**: if `U₁` and `U₂` equal `1` outside of the ball of
radius `R` and `|a| > 2R`, then the product of `U₁` and the translate of `U₂` by `a` has the sum of
the energies and of the baryon numbers. -/
theorem energy_and_baryonNumber_pionProduct_translate (h₁ : IsPionField φ₁)
    (h₂ : IsPionField φ₂) {R : ℝ} (v₁ : ∀ x, R < radius x → φ₁ x = Pi.single 0 1)
    (v₂ : ∀ x, R < radius x → φ₂ x = Pi.single 0 1) {a : Fin 3 → ℝ} (ha : 2 * R < radius a)
    (i₁ : Integrable (skyrmeDensity φ₁)) (i₂ : Integrable (skyrmeDensity φ₂)) :
    let ψ := pionProduct φ₁ fun x => φ₂ (x - a)
    IsPionField ψ
      ∧ ∫ x, skyrmeDensity ψ x = (∫ x, skyrmeDensity φ₁ x) + ∫ x, skyrmeDensity φ₂ x
      ∧ baryonNumber ψ = baryonNumber φ₁ + baryonNumber φ₂ := by
  intro ψ
  have h₂' : IsPionField fun x => φ₂ (x - a) :=
    ⟨h₂.contDiff.comp (contDiff_id.sub contDiff_const), fun _ => h₂.unit _⟩
  have hd : skyrmeDensity (fun x => φ₂ (x - a)) = fun x => skyrmeDensity φ₂ (x - a) := by
    funext x
    simp only [skyrmeDensity, quadraticDensity, quarticDensity, skyrmeCurrent_comp_sub]
  have hb : baryonNumber (fun x => φ₂ (x - a)) = baryonNumber φ₂ := by
    simp only [baryonNumber, skyrmeCurrent_comp_sub]
    rw [integral_sub_right_eq_self (fun x => (skyrmeCurrent φ₂ x).det) a]
  have hsep : ∀ x, (φ₁ =ᶠ[𝓝 x] fun _ => Pi.single 0 1)
      ∨ (fun x => φ₂ (x - a)) =ᶠ[𝓝 x] fun _ => Pi.single 0 1 := by
    intro x
    by_cases hx : R < radius x
    · left
      filter_upwards [(isOpen_lt continuous_const continuous_radius).mem_nhds hx] with y hy
      exact v₁ y hy
    · right
      have h : R < radius (x - a) := by
        have := radius_sub_le_radius_sub a x
        rw [radius_sub_comm a x] at this
        linarith [not_lt.1 hx]
      have hc : Continuous fun y : Fin 3 → ℝ => radius (y - a) :=
        continuous_radius.comp (continuous_sub_right a)
      filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h] with y hy
      exact v₂ _ hy
  obtain ⟨hP, hE, hB⟩ := energy_and_baryonNumber_pionProduct h₁ h₂' hsep i₁
    (hd ▸ i₂.comp_sub_right a)
  refine ⟨hP, hE.trans ?_, hB.trans (by rw [hb])⟩
  rw [hd, integral_sub_right_eq_self (skyrmeDensity φ₂) a]

end PhysicsMath.ParticlePhysics.Skyrmions
