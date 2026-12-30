module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import PhysicsMath.Electromagnetism.Matter.Response

/-!
# An ionic crystal with one polar mode: the equations of Huang

The relative displacement `u` of the two kinds of ions (in suitable units) and the electric field
obey `u'' = -ω_T² u + g E`, and the polarization is `P = g u + (ε_∞ - 1) E`. In a steady
oscillation of frequency `ω` the permittivity is `ε(ω) = ε_∞ + g²/(ω_T² - ω²)`. Its zero `ω_L`
satisfies the relation of Lyddane, Sachs and Teller, `ω_L²/ω_T² = ε_s/ε_∞`.

## Physical assumptions
Huang's two equations are an input that describes the material, not a law of nature. They are an
approximation: one polar mode, linear response, no damping, and long waves (no spatial
dispersion). The electronic response is the constant `ε_∞`. Heaviside–Lorentz units with `c = 1`.

## Main definitions
- `IonicCrystal`, `IonicCrystal.permittivity`, `IonicCrystal.staticPermittivity`,
  `IonicCrystal.longitudinalFrequency`

## Main results
- `IonicCrystal.huang_steady_iff`, `IonicCrystal.polarization_eq`
- `IonicCrystal.permittivity_eq`, `IonicCrystal.permittivity_eq_zero_iff`
- `IonicCrystal.lyddane_sachs_teller`

## Not covered
Damping and the calculation of `ω_T`, `g` and `ε_∞` from the forces between the ions.

## References
- R. H. Lyddane, R. G. Sachs, E. Teller, *On the Polar Vibrations of Alkali Halides*,
  Phys. Rev. **59**, 673 (1941), doi 10.1103/PhysRev.59.673
- K. Huang, *Lattice Vibrations and Optical Waves in Ionic Crystals*, Nature **167**, 779
  (1951), doi 10.1038/167779b0
-/

@[expose] public section

open Complex PhysicsMath.Electromagnetism.Matter

namespace PhysicsMath.CondensedMatter.Ferroelectrics

/-- An **ionic crystal** with one polar mode. -/
structure IonicCrystal where
  /-- The frequency `ω_T` of the lattice vibration in the absence of an electric field. -/
  ωT : ℝ
  /-- The coupling `g` of the ions to the field. -/
  g : ℝ
  /-- The permittivity `ε_∞` at frequencies far above the lattice vibration. -/
  εInf : ℝ
  ωT_pos : 0 < ωT
  g_ne_zero : g ≠ 0
  εInf_pos : 0 < εInf

/-- An example of an ionic crystal: all constants equal to `1`. -/
def IonicCrystal.unit : IonicCrystal := ⟨1, 1, 1, one_pos, one_ne_zero, one_pos⟩

namespace IonicCrystal

variable (C : IonicCrystal)

/-- The **permittivity** `ε(ω) = ε_∞ + g²/(ω_T² - ω²)`. It has a pole at `ω = ω_T`. -/
noncomputable def permittivity (ω : ℝ) : ℝ := C.εInf + C.g ^ 2 / (C.ωT ^ 2 - ω ^ 2)

/-- The static permittivity `ε_s = ε(0)`. -/
noncomputable def staticPermittivity : ℝ := C.permittivity 0

/-- The frequency `ω_L = √(ω_T² + g²/ε_∞)` of longitudinal vibrations. -/
noncomputable def longitudinalFrequency : ℝ := √(C.ωT ^ 2 + C.g ^ 2 / C.εInf)

theorem staticPermittivity_eq : C.staticPermittivity = C.εInf + C.g ^ 2 / C.ωT ^ 2 := by
  rw [staticPermittivity, permittivity, zero_pow two_ne_zero, sub_zero]

theorem sq_coupling_pos : 0 < C.g ^ 2 := sq_pos_of_ne_zero C.g_ne_zero

theorem εInf_lt_staticPermittivity : C.εInf < C.staticPermittivity := by
  rw [staticPermittivity_eq]
  exact lt_add_of_pos_right _ (div_pos C.sq_coupling_pos (pow_pos C.ωT_pos 2))

theorem staticPermittivity_pos : 0 < C.staticPermittivity :=
  C.εInf_pos.trans C.εInf_lt_staticPermittivity

theorem longitudinalFrequency_sq :
    C.longitudinalFrequency ^ 2 = C.ωT ^ 2 + C.g ^ 2 / C.εInf :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) C.εInf_pos.le))

theorem longitudinalFrequency_pos : 0 < C.longitudinalFrequency :=
  Real.sqrt_pos.mpr (add_pos (pow_pos C.ωT_pos 2) (div_pos C.sq_coupling_pos C.εInf_pos))

theorem ωT_sq_lt_longitudinalFrequency_sq : C.ωT ^ 2 < C.longitudinalFrequency ^ 2 := by
  rw [longitudinalFrequency_sq]
  exact lt_add_of_pos_right _ (div_pos C.sq_coupling_pos C.εInf_pos)

theorem ωT_lt_longitudinalFrequency : C.ωT < C.longitudinalFrequency :=
  lt_of_pow_lt_pow_left₀ 2 C.longitudinalFrequency_pos.le C.ωT_sq_lt_longitudinalFrequency_sq

/-- The permittivity in terms of `ε_∞`, `ε_s` and `ω_T`. -/
theorem permittivity_eq (ω : ℝ) :
    C.permittivity ω
      = C.εInf + (C.staticPermittivity - C.εInf) * C.ωT ^ 2 / (C.ωT ^ 2 - ω ^ 2) := by
  rw [staticPermittivity_eq, add_sub_cancel_left,
    div_mul_cancel₀ _ (pow_pos C.ωT_pos 2).ne', permittivity]

/-- The permittivity written with the longitudinal frequency,
`ε(ω) = ε_∞ (ω_L² - ω²)/(ω_T² - ω²)`. -/
theorem permittivity_eq_ratio {ω : ℝ} (hω : ω ^ 2 ≠ C.ωT ^ 2) :
    C.permittivity ω
      = C.εInf * (C.longitudinalFrequency ^ 2 - ω ^ 2) / (C.ωT ^ 2 - ω ^ 2) := by
  have h : C.ωT ^ 2 - ω ^ 2 ≠ 0 := sub_ne_zero.mpr hω.symm
  have hε := C.εInf_pos.ne'
  rw [permittivity, longitudinalFrequency_sq]
  field_simp
  ring

/-- **The permittivity vanishes exactly at the longitudinal frequency.** -/
theorem permittivity_eq_zero_iff {ω : ℝ} (hω : ω ^ 2 ≠ C.ωT ^ 2) :
    C.permittivity ω = 0 ↔ ω ^ 2 = C.longitudinalFrequency ^ 2 := by
  have h : C.ωT ^ 2 - ω ^ 2 ≠ 0 := sub_ne_zero.mpr hω.symm
  rw [C.permittivity_eq_ratio hω, div_eq_zero_iff, or_iff_left h, mul_eq_zero,
    or_iff_right C.εInf_pos.ne', sub_eq_zero, eq_comm]

/-- **The permittivity is negative exactly between `ω_T` and `ω_L`.** -/
theorem permittivity_neg_iff {ω : ℝ} (hω : ω ^ 2 ≠ C.ωT ^ 2) :
    C.permittivity ω < 0 ↔
      C.ωT ^ 2 < ω ^ 2 ∧ ω ^ 2 < C.longitudinalFrequency ^ 2 := by
  have hL := C.ωT_sq_lt_longitudinalFrequency_sq
  rw [C.permittivity_eq_ratio hω, mul_div_assoc, mul_neg_iff,
    or_iff_left fun h => absurd h.1 C.εInf_pos.not_gt, and_iff_right C.εInf_pos, div_neg_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨by linarith, by linarith⟩
    · exact absurd hL (by linarith)
  · rintro ⟨h1, h2⟩
    exact Or.inl ⟨by linarith, by linarith⟩

/-- **The relation of Lyddane, Sachs and Teller**: `ω_L²/ω_T² = ε_s/ε_∞`. -/
theorem lyddane_sachs_teller :
    C.longitudinalFrequency ^ 2 / C.ωT ^ 2 = C.staticPermittivity / C.εInf := by
  have h := (pow_pos C.ωT_pos 2).ne'
  have hε := C.εInf_pos.ne'
  rw [longitudinalFrequency_sq, staticPermittivity_eq, add_div' _ _ _ h, add_div' _ _ _ hε,
    div_div, div_div, mul_comm (C.ωT ^ 2)]

/-- **Huang's equation of motion** `u'' = -ω_T² u + g E` in an oscillating field: the steady
amplitudes satisfy `(ω_T² - ω²) u₀ = g E₀`. -/
theorem huang_steady_iff {ω : ℝ} (u₀ E₀ : ℂ) :
    (∀ t, deriv (deriv (oscillation ω u₀)) t
        = -(C.ωT : ℂ) ^ 2 * oscillation ω u₀ t + C.g * oscillation ω E₀ t)
      ↔ ((C.ωT : ℂ) ^ 2 - ω ^ 2) * u₀ = C.g * E₀ := by
  have h : ∀ t, deriv (deriv (oscillation ω u₀)) t = oscillation ω (-(ω : ℂ) ^ 2 * u₀) t := by
    intro t
    rw [deriv_oscillation, deriv_oscillation]
    simp only [oscillation]
    linear_combination (ω : ℂ) ^ 2 * u₀ * exp (-(I * ω * t)) * I_sq
  have h' : ∀ t, -(C.ωT : ℂ) ^ 2 * oscillation ω u₀ t + C.g * oscillation ω E₀ t
      = oscillation ω (-(C.ωT : ℂ) ^ 2 * u₀ + C.g * E₀) t := by
    intro t
    simp only [oscillation]
    ring
  simp only [h, h']
  rw [forall_mul_oscillation_iff]
  constructor <;> intro e <;> linear_combination e

/-- **The response**: in a steady oscillation away from the resonance, the polarization is
`P = (ε(ω) - 1) E`, so `D = E + P = ε(ω) E`. -/
theorem polarization_eq {ω : ℝ} (hω : ω ^ 2 ≠ C.ωT ^ 2) {u₀ E₀ : ℂ}
    (h : ((C.ωT : ℂ) ^ 2 - ω ^ 2) * u₀ = C.g * E₀) :
    C.g * u₀ + (C.εInf - 1) * E₀ = (C.permittivity ω - 1) * E₀ := by
  have hd : (C.ωT : ℂ) ^ 2 - ω ^ 2 ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hω.symm
  have hu : u₀ = C.g * E₀ / ((C.ωT : ℂ) ^ 2 - ω ^ 2) := by
    rw [eq_div_iff hd, mul_comm, h]
  rw [permittivity, hu]
  push_cast
  ring

end IonicCrystal

end PhysicsMath.CondensedMatter.Ferroelectrics
