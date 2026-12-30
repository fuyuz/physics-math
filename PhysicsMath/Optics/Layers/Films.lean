module

public import Mathlib.Analysis.SpecificLimits.Normed
public import PhysicsMath.Optics.Layers.Reflection

/-!
# Thin films: Airy's formula and antireflection coatings

## Physical assumptions
Those of `Reflection.lean`: a stack with one layer, nothing comes in from above. For Airy's
formula the wave in the layer is propagating (`p` real); for the sum over reflections and the
coating, the half spaces carry propagating waves.

## Main results
- `normSq_transmission_single`: **Airy's formula** `|t|² = 1/(1 + F sin² φ)` for a layer between
  equal media (the etalon of Fabry and Perot), with the coefficient of finesse
  `F = (Y/Y₀ - Y₀/Y)²/4`
- `coefficientFinesse_eq`: `F = 4R/(1 - R)²` with the reflectivity `R` of one surface
- `normSq_transmission_eq_one_iff`, `normSq_transmission_eq_half_iff`: transmission peaks and
  their width
- `hasSum_transmission_reflections`: the same amplitude as the sum over the reflections back and
  forth
- `reflection_coating_eq_zero_iff`: **a quarter-wave coating removes the reflection** exactly if
  `Y² = Y₀ Y_s`

## Not covered
Layers in which the wave is evanescent (frustrated total reflection).

## References
- M. Born, E. Wolf, *Principles of Optics*
-/

@[expose] public section

open Complex PhysicsMath.Mathematics PhysicsMath.Optics.Interfaces
open scoped Matrix

namespace PhysicsMath.Optics.Layers

variable {ω q : ℝ}

/-- The coefficient of finesse `F = (x - 1/x)²/4` of a layer whose admittance is `x` times that of
the surrounding medium. -/
noncomputable def coefficientFinesse (x : ℝ) : ℝ :=
  (x - x⁻¹) ^ 2 / 4

/-- The reflectivity `R = ((1 - x)/(1 + x))²` of one surface between admittances in the ratio
`x`. -/
noncomputable def surfaceReflectivity (x : ℝ) : ℝ :=
  ((1 - x) / (1 + x)) ^ 2

/-- `F = 4R/(1 - R)²`. -/
theorem coefficientFinesse_eq {x : ℝ} (hx : 0 < x) :
    coefficientFinesse x
      = 4 * surfaceReflectivity x / (1 - surfaceReflectivity x) ^ 2 := by
  have h1 : (1 + x) ≠ 0 := by linarith
  have h2 : 1 - surfaceReflectivity x = 4 * x / (1 + x) ^ 2 := by
    rw [surfaceReflectivity]
    field_simp
    ring
  rw [h2, coefficientFinesse, surfaceReflectivity]
  field_simp
  ring

theorem stackMatrix_singleton (σ : Polarization) (L : Layer ω q) :
    stackMatrix σ [L] = layerMatrix σ L := by
  simp [stackMatrix]

/-- The transmission amplitude of one layer between equal media. -/
theorem transmissionAmplitude_single (hω : ω ≠ 0) (σ : Polarization) (L : Layer ω q)
    (R : Region ω q) :
    transmissionAmplitude σ [L] R R
      = (cos (L.p * L.d) - I / 2 * (admittance σ R / admittance σ L.toRegion
          + admittance σ L.toRegion / admittance σ R) * sin (L.p * L.d))⁻¹ := by
  have h0 := admittance_ne_zero hω σ R
  have h1 := admittance_ne_zero hω σ L.toRegion
  have hD : denominator σ [L] R R = 2 * admittance σ R * (cos (L.p * L.d)
      - I / 2 * (admittance σ R / admittance σ L.toRegion
        + admittance σ L.toRegion / admittance σ R) * sin (L.p * L.d)) := by
    simp only [denominator, inputU, inputV, stackMatrix_singleton, layerMatrix, transferMatrix,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp
    ring
  have h2 : (2 : ℂ) * admittance σ R ≠ 0 := mul_ne_zero two_ne_zero h0
  rw [transmissionAmplitude, hD, div_mul_cancel_left₀ h2]

/-- **Airy's formula**: a layer with real `p` between two equal media transmits the fraction
`1/(1 + F sin² φ)` of the intensity, `φ = p d`. -/
theorem normSq_transmission_single (hω : 0 < ω) (σ : Polarization) (L : Layer ω q)
    {R : Region ω q} (hL : L.p.im = 0) {x : ℝ}
    (hx : admittance σ L.toRegion = x * admittance σ R) :
    normSq (transmissionAmplitude σ [L] R R)
      = (1 + coefficientFinesse x * Real.sin (L.p.re * L.d) ^ 2)⁻¹ := by
  have h0 := admittance_ne_zero hω.ne' σ R
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact admittance_ne_zero hω.ne' σ L.toRegion (by simp [hx])
  have hp : L.p * L.d = ((L.p.re * L.d : ℝ) : ℂ) := by
    rw [ofReal_mul, show (L.p.re : ℂ) = L.p from Complex.ext rfl (by simp [hL])]
  have h1 : admittance σ R / admittance σ L.toRegion + admittance σ L.toRegion / admittance σ R
      = ((x + x⁻¹ : ℝ) : ℂ) := by
    rw [hx]
    push_cast
    field_simp
    ring
  rw [transmissionAmplitude_single hω.ne' σ L R, normSq_inv, h1, hp, ← ofReal_cos, ← ofReal_sin]
  congr 1
  set c := Real.cos (L.p.re * L.d) with hc
  set s := Real.sin (L.p.re * L.d) with hs
  have e : (c : ℂ) - I / 2 * ((x + x⁻¹ : ℝ) : ℂ) * (s : ℂ)
      = (c : ℂ) + ((-((x + x⁻¹) * s / 2) : ℝ) : ℂ) * I := by
    push_cast
    ring
  have h : c ^ 2 = 1 - s ^ 2 := by rw [hc, hs, Real.cos_sq']
  rw [e, normSq_add_mul_I, coefficientFinesse]
  have h2 : (-((x + x⁻¹) * s / 2)) ^ 2 = ((x - x⁻¹) ^ 2 / 4 + 1) * s ^ 2 := by
    field_simp
    ring
  rw [h2, h]
  ring

/-- **Full transmission** exactly if the reflections cancel: `sin φ = 0` (`φ = πn`), or the layer
has the admittance of the surroundings. -/
theorem normSq_transmission_eq_one_iff (hω : 0 < ω) (σ : Polarization) (L : Layer ω q)
    {R : Region ω q} (hL : L.p.im = 0) {x : ℝ}
    (hx : admittance σ L.toRegion = x * admittance σ R) :
    normSq (transmissionAmplitude σ [L] R R) = 1
      ↔ coefficientFinesse x = 0 ∨ Real.sin (L.p.re * L.d) = 0 := by
  rw [normSq_transmission_single hω σ L hL hx, inv_eq_one]
  constructor
  · intro h
    have : coefficientFinesse x * Real.sin (L.p.re * L.d) ^ 2 = 0 := by linarith
    simpa using this
  · rintro (h | h) <;> simp [h]

/-- **The width of the transmission peaks**: the transmitted intensity is one half exactly if
`|sin φ| = 1/√F`. -/
theorem normSq_transmission_eq_half_iff (hω : 0 < ω) (σ : Polarization) (L : Layer ω q)
    {R : Region ω q} (hL : L.p.im = 0) {x : ℝ}
    (hx : admittance σ L.toRegion = x * admittance σ R) (hF : coefficientFinesse x ≠ 0) :
    normSq (transmissionAmplitude σ [L] R R) = 1 / 2
      ↔ |Real.sin (L.p.re * L.d)| = (√(coefficientFinesse x))⁻¹ := by
  have hF0 : 0 < coefficientFinesse x :=
    lt_of_le_of_ne (div_nonneg (sq_nonneg _) (by norm_num)) (Ne.symm hF)
  rw [normSq_transmission_single hω σ L hL hx, one_div, inv_inj, ← Real.sqrt_inv,
    ← Real.sqrt_sq_eq_abs, Real.sqrt_inj (sq_nonneg _) (inv_nonneg.2 hF0.le)]
  constructor
  · intro h
    exact eq_inv_of_mul_eq_one_right (by linarith)
  · intro h
    rw [h, mul_inv_cancel₀ hF]
    norm_num

/-- **The sum over the reflections**: the wave is transmitted through the lower surface
(`t₁ = 2Y₀/(Y₀+Y)`), crosses the layer (`e^{iφ}`), is transmitted through the upper surface
(`t₂ = 2Y/(Y+Y₀)`), possibly after `2n` reflections with the amplitude `r = (Y-Y₀)/(Y+Y₀)`
and `2n` more crossings. The sum is the amplitude `t` of the boundary conditions. -/
theorem hasSum_transmission_reflections (hω : 0 < ω) (σ : Polarization) (L : Layer ω q)
    {R : Region ω q} (hR : R.Propagating) (hL : L.toRegion.Propagating) :
    HasSum (fun n : ℕ =>
        transmissionRatio (admittance σ R) (admittance σ L.toRegion)
          * transmissionRatio (admittance σ L.toRegion) (admittance σ R)
          * reflectionRatio (admittance σ L.toRegion) (admittance σ R) ^ (2 * n)
          * exp (I * (L.p * L.d)) ^ (2 * n + 1))
      (transmissionAmplitude σ [L] R R) := by
  obtain ⟨y0, hy0, e0⟩ := admittance_propagating hω σ hR
  obtain ⟨y, hy, e1⟩ := admittance_propagating hω σ hL
  set E := exp (I * (L.p * L.d)) with hE
  set r := reflectionRatio (admittance σ L.toRegion) (admittance σ R) with hr
  have hsum : (y0 : ℂ) + y ≠ 0 := by
    rw [← ofReal_add]
    exact ofReal_ne_zero.2 (by linarith)
  have hEn : ‖E‖ = 1 := by
    have : I * (L.p * L.d) = ((L.p.re * L.d : ℝ) : ℂ) * I := by
      conv_lhs => rw [hL.p_eq]
      push_cast
      ring
    rw [hE, this, norm_exp_ofReal_mul_I]
  have hrn : ‖r‖ < 1 := by
    have : r = (((y - y0) / (y + y0) : ℝ) : ℂ) := by
      rw [hr, reflectionRatio, e0, e1]
      push_cast
      ring
    rw [this, norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (a := y + y0) (by linarith),
      div_lt_one (by linarith), abs_lt]
    constructor <;> linarith
  have hq : ‖(r * E) ^ 2‖ < 1 := by
    rw [norm_pow, norm_mul, hEn, mul_one]
    exact pow_lt_one₀ (norm_nonneg _) hrn two_ne_zero
  have h := (hasSum_geometric_of_norm_lt_one hq).mul_left
    (transmissionRatio (admittance σ R) (admittance σ L.toRegion)
      * transmissionRatio (admittance σ L.toRegion) (admittance σ R) * E)
  have e : transmissionRatio (admittance σ R) (admittance σ L.toRegion)
      * transmissionRatio (admittance σ L.toRegion) (admittance σ R) * E * (1 - (r * E) ^ 2)⁻¹
      = transmissionAmplitude σ [L] R R := by
    have h1 : 1 - (r * E) ^ 2 ≠ 0 := by
      intro h0
      rw [← sub_eq_zero.1 h0, norm_one] at hq
      exact lt_irrefl _ hq
    have hy0' : (y0 : ℂ) ≠ 0 := ofReal_ne_zero.2 hy0.ne'
    have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
    have hsum' : (y : ℂ) + y0 ≠ 0 := by rwa [add_comm]
    have hE0 : E ≠ 0 := exp_ne_zero _
    have hcos : cos (L.p * L.d) = (E + E⁻¹) / 2 := by
      rw [hE, ← exp_neg, mul_comm I, ← neg_mul, ← two_cos, mul_div_cancel_left₀ _ two_ne_zero]
    have hsin : sin (L.p * L.d) = (E⁻¹ - E) * I / 2 := by
      rw [hE, ← exp_neg, mul_comm I, ← neg_mul, ← two_sin, mul_div_cancel_left₀ _ two_ne_zero]
    have hT : cos (L.p * L.d) - I / 2 * (y0 / y + y / y0) * sin (L.p * L.d)
        = (1 - (r * E) ^ 2) * ((y0 + y) ^ 2 / (4 * y0 * y)) / E := by
      have hr' : r = (y - y0) / (y + y0) := by rw [hr, reflectionRatio, e0, e1]
      have hI : I / 2 * (y0 / y + y / y0) * ((E⁻¹ - E) * I / 2)
          = -((y0 / y + y / y0) * (E⁻¹ - E) / 4) := by
        linear_combination ((y0 : ℂ) / y + y / y0) * (E⁻¹ - E) / 4 * I_sq
      rw [hcos, hsin, hI, hr']
      field_simp
      ring
    rw [transmissionAmplitude_single hω.ne' σ L R, e0, e1, hT, transmissionRatio,
      transmissionRatio]
    field_simp
    ring
  rw [e] at h
  refine h.congr_fun fun n => ?_
  rw [← pow_mul, mul_pow, pow_succ]
  ring

/-- **The antireflection coating**: a layer with `p d = π/2` (a quarter of a wavelength) removes
the reflection exactly if `Y² = Y₀ Y_s`. -/
theorem reflection_coating_eq_zero_iff (hω : 0 < ω) (σ : Polarization) (L : Layer ω q)
    {R S : Region ω q} (hR : R.Propagating) (hS : S.Propagating)
    (hd : L.p * L.d = (Real.pi / 2 : ℝ)) :
    reflectionAmplitude σ [L] R S = 0
      ↔ admittance σ L.toRegion ^ 2 = admittance σ R * admittance σ S := by
  have h1 := admittance_ne_zero hω.ne' σ L.toRegion
  have hD := denominator_ne_zero hω σ [L] hR hS
  have hc : cos (L.p * L.d) = 0 := by rw [hd, ← ofReal_cos, Real.cos_pi_div_two, ofReal_zero]
  have hs : sin (L.p * L.d) = 1 := by rw [hd, ← ofReal_sin, Real.sin_pi_div_two, ofReal_one]
  have hN : admittance σ R * inputU (stackMatrix σ [L]) (admittance σ S)
      - inputV (stackMatrix σ [L]) (admittance σ S)
      = I / admittance σ L.toRegion
        * (admittance σ L.toRegion ^ 2 - admittance σ R * admittance σ S) := by
    simp only [inputU, inputV, stackMatrix_singleton, layerMatrix, transferMatrix,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hc, hs]
    field_simp
    ring
  rw [reflectionAmplitude, div_eq_zero_iff, or_iff_left hD, hN, mul_eq_zero,
    or_iff_right (div_ne_zero I_ne_zero h1), sub_eq_zero]

end PhysicsMath.Optics.Layers
