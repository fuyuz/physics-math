module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.Mathematics.PlaneRadialIntegrals

/-!
# Vortices in rotating helium

A vortex line with one quantum of circulation `κ = 2πħ/m` (Onsager, Feynman) has the flow
`v = κ/(2πr)` around the axis. In a cylinder, with a core of radius `a` around the axis of the
vortex and the wall at `R`, it has per length the energy `(ρκ²/4π) ln(R/a)` and the angular
momentum `(ρκ/2)(R² - a²)`. In the frame that turns with `Ω` the energy is `E - ΩL`, so the
vortex lowers it exactly if `Ω > (ħ/m) ln(R/a)/(R² - a²)`. Many vortices can imitate the rotation
of a rigid body: if the circulation around a circle of radius `r` is that of rigid rotation,
`2πr²Ω`, the number of quanta per area is `2Ω/κ = mΩ/(πħ)` (Feynman).

## Physical assumptions (inputs and approximations)
- The density `ρ` of the superfluid is constant outside a core of radius `a` around the axis; the
  energy of the core is neglected. The vortex is on the axis of the cylinder.
- The state of rotating helium minimizes `E - ΩL` (an input).
- Each vortex has the circulation `κ = 2πħ/m` (the quantization is
  `BoseCondensate/GrossPitaevskii/Vortices.lean`), and the mean flow of many vortices is that of a
  rigid body (an input).
No new postulate.

## Main definitions
- `vortexFlow κ`, `vortexAnnulus a R`, `vortexEnergy`, `vortexAngularMomentum`,
  `rigidRotation Ω`, `planeCirculation`

## Main results
- `planeCirculation_vortexFlow`: the circulation is `κ` on every circle around the axis
- `vortexEnergy_eq`, `vortexAngularMomentum_eq`
- `vortex_lowers_energy_iff`: **the first vortex**
- `vortex_density_of_rigid_circulation`: **Feynman's rule** for the density of vortices

## Not covered
The core of the vortex, vortices off the axis, their lattice, and the decay of a flow.

## References
- W. F. Vinen, *The detection of single quanta of circulation in liquid helium II*, Proc. R. Soc.
  Lond. A **260**, 218 (1961), doi 10.1098/rspa.1961.0029
- R. P. Feynman, *Atomic Theory of the Two-Fluid Model of Liquid Helium*, Phys. Rev. **94**, 262
  (1954), doi 10.1103/PhysRev.94.262
-/

@[expose] public section

open MeasureTheory Set Real PhysicsMath.Mathematics
open scoped Matrix

namespace PhysicsMath.CondensedMatter.Superfluidity

/-- The flow of a **vortex line** on the axis with the circulation `κ`, in the plane across it:
`κ/(2πr)` around the axis. -/
noncomputable def vortexFlow (κ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (κ / (2 * π * radius x ^ 2)) • ![-x 1, x 0]

/-- The cross-section of the fluid: outside the core of radius `a`, inside the wall `R`. -/
noncomputable def vortexAnnulus (a R : ℝ) : Set (Fin 2 → ℝ) := radius ⁻¹' Ioo a R

/-- The kinetic **energy per length** `∫ ρ|v|²/2` of a flow in the annulus. -/
noncomputable def vortexEnergy (ρ a R : ℝ) (v : (Fin 2 → ℝ) → Fin 2 → ℝ) : ℝ :=
  ∫ x in vortexAnnulus a R, ρ * (v x ⬝ᵥ v x) / 2

/-- The **angular momentum per length** `∫ ρ (x × v)` of a flow in the annulus. -/
noncomputable def vortexAngularMomentum (ρ a R : ℝ) (v : (Fin 2 → ℝ) → Fin 2 → ℝ) : ℝ :=
  ∫ x in vortexAnnulus a R, ρ * (x 0 * v x 1 - x 1 * v x 0)

/-- The circle of radius `r` around the axis. -/
noncomputable def planeCircle (r θ : ℝ) : Fin 2 → ℝ := ![r * cos θ, r * sin θ]

/-- The **circulation** `∮ v·dl` of a flow around the circle of radius `r`. -/
noncomputable def planeCirculation (v : (Fin 2 → ℝ) → Fin 2 → ℝ) (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * π), v (planeCircle r θ) ⬝ᵥ ![-(r * sin θ), r * cos θ]

/-- The velocity of **rigid rotation** with the angular velocity `Ω`. -/
noncomputable def rigidRotation (Ω : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ := Ω • ![-x 1, x 0]

/-- The tangent vector in `planeCirculation` is the derivative of the circle. -/
theorem hasDerivAt_planeCircle (r θ : ℝ) :
    HasDerivAt (planeCircle r) ![-(r * sin θ), r * cos θ] θ := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · simpa [planeCircle] using (hasDerivAt_cos θ).const_mul r
  · simpa [planeCircle] using (hasDerivAt_sin θ).const_mul r

private theorem radius_fin_two_sq (x : Fin 2 → ℝ) : radius x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [radius_sq, radiusSq, Fin.sum_univ_two]

private theorem radius_planeCircle {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : radius (planeCircle r θ) = r := by
  have h : radius (planeCircle r θ) ^ 2 = r ^ 2 := by
    rw [radius_fin_two_sq]
    simp only [planeCircle, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination r ^ 2 * cos_sq_add_sin_sq θ
  exact (pow_left_inj₀ (radius_nonneg _) hr two_ne_zero).1 h

/-- The circulation of the vortex flow is `κ` on every circle around the axis. -/
theorem planeCirculation_vortexFlow (κ : ℝ) {r : ℝ} (hr : 0 < r) :
    planeCirculation (vortexFlow κ) r = κ := by
  have h : ∀ θ, vortexFlow κ (planeCircle r θ) ⬝ᵥ ![-(r * sin θ), r * cos θ] = κ / (2 * π) := by
    intro θ
    rw [vortexFlow, radius_planeCircle hr.le, smul_dotProduct, smul_eq_mul]
    simp only [planeCircle, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have := pi_pos.ne'
    have := hr.ne'
    field_simp
    linear_combination κ * sin_sq_add_cos_sq θ
  simp only [planeCirculation, h, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

/-- The circulation of rigid rotation is `2πr²Ω`. -/
theorem planeCirculation_rigidRotation (Ω r : ℝ) :
    planeCirculation (rigidRotation Ω) r = 2 * π * r ^ 2 * Ω := by
  have h : ∀ θ, rigidRotation Ω (planeCircle r θ) ⬝ᵥ ![-(r * sin θ), r * cos θ]
      = r ^ 2 * Ω := by
    intro θ
    simp only [rigidRotation, planeCircle, Pi.smul_apply, smul_eq_mul, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination r ^ 2 * Ω * sin_sq_add_cos_sq θ
  simp only [planeCirculation, h, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

private theorem setIntegral_vortexAnnulus {a R : ℝ} (ha : 0 < a) (haR : a ≤ R) (f : ℝ → ℝ) :
    ∫ x in vortexAnnulus a R, f (radius x) = 2 * π * ∫ r in a..R, r * f r := by
  have hm : MeasurableSet (vortexAnnulus a R) := by
    have : Measurable fun x : Fin 2 → ℝ => radius x := by
      unfold radius radiusSq
      fun_prop
    exact this measurableSet_Ioo
  have h : ∀ x, (vortexAnnulus a R).indicator (fun x => f (radius x)) x
      = (Ioo a R).indicator f (radius x) := fun x => rfl
  rw [← integral_indicator hm]
  simp only [h]
  rw [integral_comp_radius_fin_two, smul_eq_mul, intervalIntegral.integral_of_le haR,
    integral_Ioc_eq_integral_Ioo]
  congr 1
  have e : (fun r => r • (Ioo a R).indicator f r) = (Ioo a R).indicator fun r => r * f r := by
    funext r
    by_cases hr : r ∈ Ioo a R
    · simp [hr]
    · simp [hr]
  have hsub : Ioo a R ⊆ Ioi (0 : ℝ) := Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le)
  rw [e, setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 hsub]

/-- **The energy of a vortex** per length is `(ρκ²/4π) ln(R/a)`. -/
theorem vortexEnergy_eq (ρ κ : ℝ) {a R : ℝ} (ha : 0 < a) (haR : a ≤ R) :
    vortexEnergy ρ a R (vortexFlow κ) = ρ * κ ^ 2 / (4 * π) * log (R / a) := by
  have h : ∀ x : Fin 2 → ℝ, ρ * (vortexFlow κ x ⬝ᵥ vortexFlow κ x) / 2
      = (fun r => ρ * κ ^ 2 / (8 * π ^ 2) / r ^ 2) (radius x) := by
    intro x
    have hx : vortexFlow κ x ⬝ᵥ vortexFlow κ x
        = (κ / (2 * π * radius x ^ 2)) ^ 2 * radius x ^ 2 := by
      rw [vortexFlow, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        radius_fin_two_sq]
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    rw [hx]
    rcases eq_or_ne (radius x) 0 with h0 | h0
    · simp [h0]
    have := pi_pos.ne'
    field_simp
    ring
  simp only [vortexEnergy, h]
  rw [setIntegral_vortexAnnulus ha haR (fun r => ρ * κ ^ 2 / (8 * π ^ 2) / r ^ 2)]
  have e : ∫ r in a..R, r * (ρ * κ ^ 2 / (8 * π ^ 2) / r ^ 2)
      = ∫ r in a..R, ρ * κ ^ 2 / (8 * π ^ 2) * r⁻¹ := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le haR] at hr
    have := (ha.trans_le hr.1).ne'
    field_simp
  rw [e, intervalIntegral.integral_const_mul, integral_inv_of_pos ha (ha.trans_le haR)]
  have := pi_pos.ne'
  field_simp
  ring

/-- **The angular momentum of a vortex** per length is `(ρκ/2)(R² - a²)`. -/
theorem vortexAngularMomentum_eq (ρ κ : ℝ) {a R : ℝ} (ha : 0 < a) (haR : a ≤ R) :
    vortexAngularMomentum ρ a R (vortexFlow κ) = ρ * κ / 2 * (R ^ 2 - a ^ 2) := by
  have h : ∀ x ∈ vortexAnnulus a R,
      ρ * (x 0 * vortexFlow κ x 1 - x 1 * vortexFlow κ x 0)
        = (fun _ => ρ * κ / (2 * π)) (radius x) := by
    intro x hx
    have h0 : radius x ≠ 0 := (ha.trans hx.1).ne'
    have e : ρ * (x 0 * vortexFlow κ x 1 - x 1 * vortexFlow κ x 0)
        = ρ * (κ / (2 * π * radius x ^ 2)) * radius x ^ 2 := by
      rw [radius_fin_two_sq]
      simp only [vortexFlow, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, ← radius_fin_two_sq]
      rw [radius_fin_two_sq]
      ring
    rw [e]
    have := pi_pos.ne'
    field_simp
  have hm : MeasurableSet (vortexAnnulus a R) := by
    have : Measurable fun x : Fin 2 → ℝ => radius x := by
      unfold radius radiusSq
      fun_prop
    exact this measurableSet_Ioo
  rw [vortexAngularMomentum, setIntegral_congr_fun hm h,
    setIntegral_vortexAnnulus ha haR (fun _ => ρ * κ / (2 * π)),
    intervalIntegral.integral_mul_const, integral_id]
  have := pi_pos.ne'
  field_simp

/-- **The first vortex**: with one quantum `κ = 2πħ/m` the vortex lowers the energy `E - ΩL` in
the rotating frame below that of the fluid at rest, which is zero, exactly if
`Ω > (ħ/m) ln(R/a)/(R² - a²)`. -/
theorem vortex_lowers_energy_iff {ρ ħ m a R Ω : ℝ} (hρ : 0 < ρ) (hħ : 0 < ħ) (hm : 0 < m)
    (ha : 0 < a) (haR : a < R) :
    vortexEnergy ρ a R (vortexFlow (2 * π * ħ / m))
        - Ω * vortexAngularMomentum ρ a R (vortexFlow (2 * π * ħ / m)) < 0
      ↔ ħ / m * log (R / a) / (R ^ 2 - a ^ 2) < Ω := by
  have hR : 0 < R ^ 2 - a ^ 2 := sub_pos.2 (pow_lt_pow_left₀ haR ha.le two_ne_zero)
  have e : ρ * (2 * π * ħ / m) ^ 2 / (4 * π) * log (R / a)
        - Ω * (ρ * (2 * π * ħ / m) / 2 * (R ^ 2 - a ^ 2))
      = (ρ * π * ħ / m) * (ħ / m * log (R / a) - Ω * (R ^ 2 - a ^ 2)) := by
    have := pi_pos.ne'
    field_simp
    ring
  rw [vortexEnergy_eq ρ _ ha haR.le, vortexAngularMomentum_eq ρ _ ha haR.le, e, div_lt_iff₀ hR,
    ← sub_neg (a := ħ / m * log (R / a))]
  have hpos : 0 < ρ * π * ħ / m := div_pos (mul_pos (mul_pos hρ pi_pos) hħ) hm
  exact ⟨fun h => neg_of_mul_neg_right h hpos.le, mul_neg_of_pos_of_neg hpos⟩

/-- **Feynman's rule**: if `N` vortices of one quantum `κ = 2πħ/m` inside a circle of radius `r`
give it the circulation of rigid rotation with `Ω`, their number per area is `mΩ/(πħ)`. -/
theorem vortex_density_of_rigid_circulation {ħ m Ω r N : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0)
    (hr : r ≠ 0) (h : N * (2 * π * ħ / m) = planeCirculation (rigidRotation Ω) r) :
    N / (π * r ^ 2) = m * Ω / (π * ħ) := by
  rw [planeCirculation_rigidRotation] at h
  have h' : N * ħ = r ^ 2 * Ω * m := by
    have := pi_pos.ne'
    field_simp at h
    linear_combination h
  have := pi_pos.ne'
  rw [div_eq_div_iff (mul_ne_zero pi_pos.ne' (pow_ne_zero 2 hr))
    (mul_ne_zero pi_pos.ne' hħ)]
  linear_combination π * h'

end PhysicsMath.CondensedMatter.Superfluidity
