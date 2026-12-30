module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.CondensedMatter.OrbitalMagnetism.Orbits
public import PhysicsMath.CondensedMatter.QuantumHall.Basic
public import PhysicsMath.Mathematics.EllipseAngleIntegral

/-!
# Onsager's quantization rule and elliptic orbits

For the band `ε = ħ²k_x²/2m₁ + ħ²k_y²/2m₂` the orbits are ellipses of area
`A(E) = 2π√(m₁m₂) E/ħ²`, so the **cyclotron mass** `(ħ²/2π) dA/dE` is `√(m₁m₂)` and the period is
`2π√(m₁m₂)/(eB)`.

**Onsager's rule** selects the orbits with `A(E_n) = (2πeB/ħ)(n + ½)`. For a parabolic band it
gives exactly Landau's levels `ħω(n + ½)`; for any band the levels pass a fixed energy, where the
orbit has the area `A`, at equal steps `2πe/(ħA)` of `1/B`.

## Physical assumptions
Those of `Orbits.lean`. The quantization rule is an **input**, the semiclassical approximation of
the quantum problem; it is not derived here, but it agrees with Landau's levels
(`QuantumHall/Spectrum.lean`) for a parabolic band.

## Main results
- `isStarShapedBand_ellipse`, `orbitArea_ellipse`, `cyclotron_mass_ellipse`
- `isOnsagerLevel_parabolic_iff`
- `isOnsagerLevel_iff_inv_field`

## References
- L. Onsager, *Interpretation of the de Haas-van Alphen effect*, Philos. Mag. **43**, 1006 (1952)
- L. Landau, *Diamagnetismus der Metalle*, Z. Phys. **64**, 629 (1930)
-/

@[expose] public section

open MeasureTheory Set Real
open PhysicsMath.Mathematics PhysicsMath.CondensedMatter.QuantumHall

namespace PhysicsMath.CondensedMatter.OrbitalMagnetism

/-- The band `ħ²k_x²/2m₁ + ħ²k_y²/2m₂`. -/
noncomputable def ellipseBand (ħ m₁ m₂ : ℝ) (k : ℝ × ℝ) : ℝ :=
  ħ ^ 2 * k.1 ^ 2 / (2 * m₁) + ħ ^ 2 * k.2 ^ 2 / (2 * m₂)

/-- The radius of the ellipse of energy `E` at the angle `θ`. -/
noncomputable def ellipseRadius (ħ m₁ m₂ θ E : ℝ) : ℝ :=
  √(2 * E / (ħ ^ 2 * (cos θ ^ 2 / m₁ + sin θ ^ 2 / m₂)))

variable {ħ m₁ m₂ : ℝ}

private theorem weight_pos (h1 : 0 < m₁) (h2 : 0 < m₂) (θ : ℝ) :
    0 < cos θ ^ 2 / m₁ + sin θ ^ 2 / m₂ := by
  rcases eq_or_ne (cos θ) 0 with h | h
  · have s : sin θ ^ 2 = 1 := by
      rw [sin_sq, h]
      ring
    rw [h, s]
    simpa using h2
  · exact add_pos_of_pos_of_nonneg (div_pos (pow_two_pos_of_ne_zero h) h1)
      (div_nonneg (sq_nonneg _) h2.le)

/-- The orbits of the ellipse band are star-shaped. -/
theorem isStarShapedBand_ellipse (hħ : 0 < ħ) (h1 : 0 < m₁) (h2 : 0 < m₂) :
    IsStarShapedBand (ellipseBand ħ m₁ m₂) (ellipseRadius ħ m₁ m₂) (Ioi 0) := by
  have den : ∀ θ, 0 < ħ ^ 2 * (cos θ ^ 2 / m₁ + sin θ ^ 2 / m₂) := fun θ =>
    mul_pos (pow_pos hħ 2) (weight_pos h1 h2 θ)
  have inside : ∀ θ E : ℝ, 0 < E → 0 < 2 * E / (ħ ^ 2 * (cos θ ^ 2 / m₁ + sin θ ^ 2 / m₂)) :=
    fun θ E hE => div_pos (by positivity) (den θ)
  refine ⟨isOpen_Ioi, ?_, fun θ E hE => sqrt_pos.2 (inside θ E hE), fun E _ θ => ?_,
    fun θ E _ => ?_, fun θ E (hE : 0 < E) => ?_, fun θ E (hE : 0 < E) => ?_⟩
  · refine ContDiffOn.sqrt (ContDiffOn.div (by fun_prop) (by fun_prop)
      fun p _ => (den p.1).ne') fun p hp => (inside p.1 p.2 hp.2).ne'
  · simp only [ellipseRadius, cos_add_two_pi, sin_add_two_pi]
  · unfold ellipseBand
    fun_prop
  · have sq : ellipseRadius ħ m₁ m₂ θ E ^ 2
        = 2 * E / (ħ ^ 2 * (cos θ ^ 2 / m₁ + sin θ ^ 2 / m₂)) := sq_sqrt (inside θ E hE).le
    have e : ellipseBand ħ m₁ m₂
          (ellipseRadius ħ m₁ m₂ θ E * cos θ, ellipseRadius ħ m₁ m₂ θ E * sin θ)
        = ħ ^ 2 * (cos θ ^ 2 / m₁ + sin θ ^ 2 / m₂) * ellipseRadius ħ m₁ m₂ θ E ^ 2 / 2 := by
      unfold ellipseBand
      dsimp only
      ring
    rw [e, sq, mul_div_cancel₀ _ (den θ).ne']
    ring
  · have d : HasDerivAt (ellipseRadius ħ m₁ m₂ θ)
        (2 / (ħ ^ 2 * (cos θ ^ 2 / m₁ + sin θ ^ 2 / m₂))
          / (2 * ellipseRadius ħ m₁ m₂ θ E)) E := by
      have h := (((hasDerivAt_id E).const_mul 2).div_const
        (ħ ^ 2 * (cos θ ^ 2 / m₁ + sin θ ^ 2 / m₂))).sqrt (inside θ E hE).ne'
      rw [mul_one] at h
      exact h
    rw [d.deriv]
    exact div_pos (div_pos two_pos (den θ)) (mul_pos two_pos (sqrt_pos.2 (inside θ E hE)))

/-- **The area of the elliptic orbit** is `2π√(m₁m₂) E/ħ²`. -/
theorem orbitArea_ellipse (hħ : ħ ≠ 0) (h1 : 0 < m₁) (h2 : 0 < m₂) {E : ℝ} (hE : 0 ≤ E) :
    orbitArea (ellipseRadius ħ m₁ m₂) E = 2 * π * √(m₁ * m₂) * E / ħ ^ 2 := by
  have sq : ∀ θ, ellipseRadius ħ m₁ m₂ θ E ^ 2
      = 2 * E / ħ ^ 2 * (m₁⁻¹ * cos θ ^ 2 + m₂⁻¹ * sin θ ^ 2)⁻¹ := by
    intro θ
    have w := weight_pos h1 h2 θ
    rw [ellipseRadius, sq_sqrt (div_nonneg (by positivity)
      (mul_nonneg (sq_nonneg _) w.le)), inv_mul_eq_div m₁, inv_mul_eq_div m₂]
    have := w.ne'
    field_simp
  have root : √(m₁⁻¹ * m₂⁻¹) = (√(m₁ * m₂))⁻¹ := by
    rw [← mul_inv, sqrt_inv]
  rw [orbitArea]
  simp only [sq]
  rw [intervalIntegral.integral_const_mul,
    integral_inv_add_mul_cos_sin_sq (inv_pos.2 h1) (inv_pos.2 h2), root, div_inv_eq_mul]
  ring

/-- **The cyclotron mass** `(ħ²/2π) dA/dE` of the ellipse is `√(m₁m₂)`, so the period is
`2π√(m₁m₂)/(eB)` (`orbit_period`). -/
theorem cyclotron_mass_ellipse (hħ : ħ ≠ 0) (h1 : 0 < m₁) (h2 : 0 < m₂) {E : ℝ} (hE : 0 < E) :
    ħ ^ 2 / (2 * π) * deriv (orbitArea (ellipseRadius ħ m₁ m₂)) E = √(m₁ * m₂) := by
  have d : HasDerivAt (orbitArea (ellipseRadius ħ m₁ m₂)) (2 * π * √(m₁ * m₂) / ħ ^ 2) E := by
    have h : HasDerivAt (fun F => 2 * π * √(m₁ * m₂) * F / ħ ^ 2)
        (2 * π * √(m₁ * m₂) / ħ ^ 2) E := by
      have := ((hasDerivAt_id E).const_mul (2 * π * √(m₁ * m₂))).div_const (ħ ^ 2)
      rwa [mul_one] at this
    exact h.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hE) fun F hF =>
      orbitArea_ellipse hħ h1 h2 (le_of_lt hF))
  rw [d.deriv]
  field_simp

/-! ### Onsager's rule -/

/-- **Onsager's rule**: `E` is the `n`-th level in the field `B` if the orbit of energy `E`
encloses the area `(2πeB/ħ)(n + ½)`. -/
def IsOnsagerLevel (area : ℝ → ℝ) (ħ e B : ℝ) (n : ℕ) (E : ℝ) : Prop :=
  area E = 2 * π * e * B / ħ * (n + 1 / 2)

/-- For a parabolic band the rule gives **Landau's levels** `ħω_c (n + ½)` of a particle of
charge `q = e`. -/
theorem isOnsagerLevel_parabolic_iff (p : ChargedParticle) (n : ℕ) {E : ℝ} (hE : 0 ≤ E) :
    IsOnsagerLevel (orbitArea (ellipseRadius p.hbar p.mass p.mass)) p.hbar p.charge p.field n E
      ↔ E = p.hbar * p.cyclotronFreq * (n + 1 / 2) := by
  have m0 := p.mass_pos
  have h0 := p.hbar_pos.ne'
  rw [IsOnsagerLevel, orbitArea_ellipse h0 m0 m0 hE, sqrt_mul_self m0.le,
    ChargedParticle.cyclotronFreq]
  have := m0.ne'
  have := pi_ne_zero
  field_simp

/-- **Equal steps in `1/B`**: the `n`-th level passes the energy at which the orbit has the area
`A` in the field with `1/B = (2πe/(ħA)) (n + ½)`. -/
theorem isOnsagerLevel_iff_inv_field {area : ℝ → ℝ} {ħ e B E : ℝ} (hħ : ħ ≠ 0) (hB : B ≠ 0)
    (hA : area E ≠ 0) (n : ℕ) :
    IsOnsagerLevel area ħ e B n E ↔ B⁻¹ = 2 * π * e / (ħ * area E) * (n + 1 / 2) := by
  rw [IsOnsagerLevel]
  have h : B⁻¹ = 2 * π * e / (ħ * area E) * (n + 1 / 2)
      ↔ ħ * area E = 2 * π * e * (n + 1 / 2) * B := by
    rw [inv_eq_one_div, div_mul_eq_mul_div, div_eq_div_iff hB (mul_ne_zero hħ hA), one_mul]
  rw [h, div_mul_eq_mul_div, eq_div_iff hħ]
  constructor <;> intro h <;> linear_combination h

end PhysicsMath.CondensedMatter.OrbitalMagnetism
