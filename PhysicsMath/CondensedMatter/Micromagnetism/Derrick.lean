module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import PhysicsMath.CondensedMatter.Micromagnetism.Skyrmion

/-!
# The scaling argument of Derrick and Hobart

The energy of a field `m : ℝ² → ℝ³` with exchange, the interaction of Dzyaloshinskii and Moriya
and a potential `V(m)`,

  `E = ∫ A (|∂₁m|² + |∂₂m|²) - D m · (∇ × m) + V(m)`.

Under `x ↦ x/λ` it becomes `E_ex + λ E_DM + λ² E_V`. A field whose energy is stationary under this
scaling therefore has `E_DM = -2 E_V`: without the interaction of Dzyaloshinskii and Moriya and
with a positive potential energy there is no stationary texture.

## Physical assumptions
The energy is an input that describes the model. The interaction is the one of a bulk crystal,
`D m · (∇ × m)`, for a field that does not depend on the third coordinate.

In Lean the integral of a function that is not integrable is zero, so the statements are
meaningful for fields whose three parts of the energy are finite.

Not covered: terms of fourth order in the derivatives, which also stabilize skyrmions, and the
stray field.

## Main definitions
- `planarCurl m`, `dmDensity D m`, `skyrmionEnergy A D V m`

## Main results
- `skyrmionEnergy_scaled`
- `dmEnergy_eq_of_stationary`, `not_stationary_of_pos_potential`

## References
- G. H. Derrick, *Comments on Nonlinear Wave Equations as Models for Elementary Particles*,
  J. Math. Phys. **5**, 1252 (1964)
- A. Bogdanov, A. Hubert, *Thermodynamically stable magnetic vortex states in magnetic crystals*,
  J. Magn. Magn. Mater. **138**, 255 (1994)
-/

@[expose] public section

open Real Matrix MeasureTheory PhysicsMath.Mathematics

namespace PhysicsMath.CondensedMatter.Micromagnetism

/-- `∇ × m` for a field that does not depend on the third coordinate. -/
noncomputable def planarCurl (m : (Fin 2 → ℝ) → Fin 3 → ℝ) (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![partialDeriv 1 m x 2, -partialDeriv 0 m x 2, partialDeriv 0 m x 1 - partialDeriv 1 m x 0]

/-- The density `-D m · (∇ × m)` of the interaction of Dzyaloshinskii and Moriya. -/
noncomputable def dmDensity (D : ℝ) (m : (Fin 2 → ℝ) → Fin 3 → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  -D * (m x ⬝ᵥ planarCurl m x)

/-- The energy with exchange, interaction of Dzyaloshinskii and Moriya, and potential. -/
noncomputable def skyrmionEnergy (A D : ℝ) (V : (Fin 3 → ℝ) → ℝ)
    (m : (Fin 2 → ℝ) → Fin 3 → ℝ) : ℝ :=
  A * (∫ x, exchangeDensity m x) + (∫ x, dmDensity D m x) + ∫ x, V (m x)

variable {m : (Fin 2 → ℝ) → Fin 3 → ℝ} {A D l : ℝ} {V : (Fin 3 → ℝ) → ℝ}

private theorem partialDeriv_comp_const_smul (c : ℝ) (i : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv i (fun y => m (c • y)) x = c • partialDeriv i m (c • x) := by
  rw [partialDeriv, fderiv_comp_smul, smul_apply, partialDeriv]

private theorem integral_comp_inv_smul_plane (f : (Fin 2 → ℝ) → ℝ) (l : ℝ) :
    ∫ x, f (l⁻¹ • x) = l ^ 2 * ∫ x, f x := by
  rw [Measure.integral_comp_inv_smul, Module.finrank_fin_fun, abs_of_nonneg (sq_nonneg l),
    smul_eq_mul]

/-- **Scaling**: the energy of `x ↦ m(x/λ)` is `E_ex + λ E_DM + λ² E_V`. -/
theorem skyrmionEnergy_scaled (hl : 0 < l) :
    skyrmionEnergy A D V (fun x => m (l⁻¹ • x))
      = A * (∫ x, exchangeDensity m x) + l * (∫ x, dmDensity D m x) + l ^ 2 * ∫ x, V (m x) := by
  have he : ∀ x, exchangeDensity (fun x => m (l⁻¹ • x)) x
      = l⁻¹ ^ 2 * exchangeDensity m (l⁻¹ • x) := fun x => by
    simp only [exchangeDensity, partialDeriv_comp_const_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    ring
  have hd : ∀ x, dmDensity D (fun x => m (l⁻¹ • x)) x = l⁻¹ * dmDensity D m (l⁻¹ • x) := by
    intro x
    simp only [dmDensity, planarCurl, partialDeriv_comp_const_smul, dotProduct,
      Fin.sum_univ_three, cons_val, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [skyrmionEnergy, he, hd, integral_const_mul]
  rw [integral_comp_inv_smul_plane (exchangeDensity m), integral_comp_inv_smul_plane
    (dmDensity D m), integral_comp_inv_smul_plane fun x => V (m x)]
  have := hl.ne'
  field_simp

/-- The derivative of the energy under scaling is `E_DM + 2 E_V`. -/
theorem hasDerivAt_skyrmionEnergy_scaled :
    HasDerivAt (fun l : ℝ => skyrmionEnergy A D V fun x => m (l⁻¹ • x))
      ((∫ x, dmDensity D m x) + 2 * ∫ x, V (m x)) 1 := by
  have h : HasDerivAt (fun l : ℝ => A * (∫ x, exchangeDensity m x) + l * (∫ x, dmDensity D m x)
      + l ^ 2 * ∫ x, V (m x)) ((∫ x, dmDensity D m x) + 2 * ∫ x, V (m x)) 1 := by
    refine ((((hasDerivAt_id (1 : ℝ)).mul_const _).const_add _).add
      ((hasDerivAt_pow 2 (1 : ℝ)).mul_const _)).congr_deriv ?_
    norm_num
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds one_pos] with l hl using skyrmionEnergy_scaled hl

/-- **The relation of Derrick and Hobart**: a field whose energy is stationary under scaling has
`E_DM = -2 E_V`. -/
theorem dmEnergy_eq_of_stationary
    (h : HasDerivAt (fun l : ℝ => skyrmionEnergy A D V fun x => m (l⁻¹ • x)) 0 1) :
    ∫ x, dmDensity D m x = -2 * ∫ x, V (m x) := by
  linarith [h.unique hasDerivAt_skyrmionEnergy_scaled]

/-- **No stationary texture without the interaction of Dzyaloshinskii and Moriya**, if the
potential energy is positive. -/
theorem not_stationary_of_pos_potential (hV : Continuous fun x => V (m x))
    (hi : Integrable fun x => V (m x)) (h0 : ∀ x, 0 ≤ V (m x)) {x₀ : Fin 2 → ℝ}
    (hx : V (m x₀) ≠ 0) :
    ¬HasDerivAt (fun l : ℝ => skyrmionEnergy A 0 V fun x => m (l⁻¹ • x)) 0 1 := fun h => by
  have h1 := dmEnergy_eq_of_stationary h
  simp only [dmDensity, neg_zero, zero_mul, integral_zero] at h1
  have h2 := integral_pos_of_integrable_nonneg_ne_zero hV hi h0 hx
  linarith

end PhysicsMath.CondensedMatter.Micromagnetism
