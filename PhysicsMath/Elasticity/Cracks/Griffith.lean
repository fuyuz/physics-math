module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.Elasticity.Cracks.Rice

/-!
# Griffith's criterion

A crack of half length `a` costs the energy `4Γa` per length along its front (two faces of length
`2a`), with `Γ` the energy per area of surface. Opening it releases elastic energy, which equals
half the work of the load on the opening, `πτ²a²/(2 mu)`. The total has a single maximum, at
`a_c = 4Γ mu / (πτ²)`: shorter cracks cannot grow, longer ones run through the body. The strength
falls with the length of the worst scratch as `1/√a`.

## Physical assumptions
- **Griffith's energy** (an input that describes the system): surfaces cost the energy `Γ` per
  area, and a crack changes its length if this lowers the total energy.
- The elastic energy released is `½ τ ∫ (opening)`, Clapeyron's theorem for a linear body under a
  fixed load.
- The crack in antiplane shear of `Antiplane.lean`.

## Main definitions
- `crackWork mu τ a`, `crackEnergy Γ mu τ a`
- `criticalLength Γ mu τ`, `criticalStress Γ mu a`

## Main results
- `crackWork_eq`: `πτ²a²/(2 mu)`
- `hasDerivAt_crackWork`: the energy released per length of advance of the two tips is `2J`
- `strictMonoOn_crackEnergy`, `strictAntiOn_crackEnergy`, `tendsto_crackEnergy_atTop`
- `lt_criticalLength_iff`: `a < a_c` iff `τ < τ_c = √(4Γ mu/(πa))`
- `criticalStress_lt_idealStrength_iff`: a crack longer than `16 π Γ d²/(mu b²)` makes the body
  weaker than its ideal strength `mu b/(2πd)`

## Not covered
Dynamic fracture and plasticity.

## References
- A. A. Griffith, *The Phenomena of Rupture and Flow in Solids*,
  Philos. Trans. R. Soc. Lond. A **221**, 163 (1921)
- J. Frenkel, *Zur Theorie der Elastizitätsgrenze und der Festigkeit kristallinischer Körper*,
  Z. Phys. **37**, 572 (1926)
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Real

namespace PhysicsMath.Elasticity.Cracks

variable {Γ mu τ a b d : ℝ}

/-- The elastic energy released by a crack, half the work `∫ τ · (opening) dx` of the load, with
the opening `(2τ/mu) √(a² - x²)` of `tendsto_crackDisp_above` and `tendsto_crackDisp_below`. -/
noncomputable def crackWork (mu τ a : ℝ) : ℝ :=
  τ / 2 * ∫ x in (-a)..a, 2 * τ / mu * √(a ^ 2 - x ^ 2)

private theorem integral_sqrt_sq_sub_sq (ha : 0 ≤ a) :
    ∫ x in (-a)..a, √(a ^ 2 - x ^ 2) = π * a ^ 2 / 2 := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  have h : ∀ x, √(a ^ 2 - (a * x) ^ 2) = a * √(1 - x ^ 2) := by
    intro x
    rw [show a ^ 2 - (a * x) ^ 2 = a ^ 2 * (1 - x ^ 2) by ring, Real.sqrt_mul (sq_nonneg a),
      Real.sqrt_sq ha.le]
  have h1 := intervalIntegral.integral_comp_mul_left (a := -1) (b := 1)
    (fun x => √(a ^ 2 - x ^ 2)) ha.ne'
  simp only [h, intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq, mul_neg, mul_one,
    smul_eq_mul] at h1
  field_simp at h1
  linear_combination -(1 / 2 : ℝ) * h1

/-- The work released by the crack is `π τ² a²/(2 mu)`. -/
theorem crackWork_eq (mu τ : ℝ) (ha : 0 ≤ a) : crackWork mu τ a = π * τ ^ 2 * a ^ 2 / (2 * mu) := by
  rw [crackWork, intervalIntegral.integral_const_mul, integral_sqrt_sq_sub_sq ha]
  ring

/-- **Energy release**: lengthening the crack releases, per length of advance, twice Rice's
integral around one tip. -/
theorem hasDerivAt_crackWork (mu τ : ℝ) {r : ℝ} (ha : 0 < a) (hr : 0 < r) (hra : r < 2 * a) :
    HasDerivAt (crackWork mu τ) (2 * riceIntegral mu (crackStress τ a) a r) a := by
  have h : HasDerivAt (fun y => π * τ ^ 2 * y ^ 2 / (2 * mu)) (π * τ ^ 2 * a / mu) a := by
    refine (((hasDerivAt_pow 2 a).const_mul (π * τ ^ 2)).div_const (2 * mu)).congr_deriv ?_
    push_cast
    ring
  rw [riceIntegral_crackTip mu τ ha hr hra, mul_pow, Real.sq_sqrt (by positivity)]
  refine (h.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards [Ioi_mem_nhds ha] with y hy
  exact crackWork_eq mu τ (le_of_lt hy)

/-- **Griffith's energy** of a crack of half length `a`: surface energy minus the released elastic
energy. -/
noncomputable def crackEnergy (Γ mu τ a : ℝ) : ℝ := 4 * Γ * a - crackWork mu τ a

/-- The critical half length `a_c = 4Γ mu/(πτ²)`. -/
noncomputable def criticalLength (Γ mu τ : ℝ) : ℝ := 4 * Γ * mu / (π * τ ^ 2)

/-- The strength `τ_c = √(4Γ mu/(πa))` of a body with a crack of half length `a`. -/
noncomputable def criticalStress (Γ mu a : ℝ) : ℝ := √(4 * Γ * mu / (π * a))

/-- The energy is a downward parabola with its vertex at `a_c`. -/
theorem crackEnergy_eq (hΓ : 0 ≤ Γ) (hmu : 0 < mu) (hτ : τ ≠ 0) (ha : 0 ≤ a) :
    crackEnergy Γ mu τ a = crackEnergy Γ mu τ (criticalLength Γ mu τ)
      - π * τ ^ 2 / (2 * mu) * (a - criticalLength Γ mu τ) ^ 2 := by
  have h : ∀ y, 0 ≤ y → crackEnergy Γ mu τ y
      = π * τ ^ 2 / (2 * mu) * (2 * criticalLength Γ mu τ * y - y ^ 2) := by
    intro y hy
    have hmu' := hmu.ne'
    rw [crackEnergy, crackWork_eq mu τ hy, criticalLength]
    field_simp
  have hc : 0 ≤ criticalLength Γ mu τ := by unfold criticalLength; positivity
  rw [h a ha, h _ hc]
  ring

/-- Cracks shorter than `a_c` gain energy by closing: they do not grow. -/
theorem strictMonoOn_crackEnergy (hΓ : 0 ≤ Γ) (hmu : 0 < mu) (hτ : τ ≠ 0) :
    StrictMonoOn (crackEnergy Γ mu τ) (Icc 0 (criticalLength Γ mu τ)) := by
  intro x hx y hy hxy
  rw [crackEnergy_eq hΓ hmu hτ hx.1, crackEnergy_eq hΓ hmu hτ hy.1]
  have hk : 0 < π * τ ^ 2 / (2 * mu) := by positivity
  have h : (y - criticalLength Γ mu τ) ^ 2 < (x - criticalLength Γ mu τ) ^ 2 := by
    rw [sq_lt_sq, abs_of_nonpos (sub_nonpos.2 hy.2), abs_of_nonpos (sub_nonpos.2 hx.2)]
    linarith
  linarith [mul_lt_mul_of_pos_left h hk]

/-- Cracks longer than `a_c` lower the energy by growing, without limit. -/
theorem strictAntiOn_crackEnergy (hΓ : 0 ≤ Γ) (hmu : 0 < mu) (hτ : τ ≠ 0) :
    StrictAntiOn (crackEnergy Γ mu τ) (Ici (criticalLength Γ mu τ)) := by
  have hc : 0 ≤ criticalLength Γ mu τ := by unfold criticalLength; positivity
  intro x hx y hy hxy
  rw [crackEnergy_eq hΓ hmu hτ (hc.trans hx), crackEnergy_eq hΓ hmu hτ (hc.trans hy)]
  have hk : 0 < π * τ ^ 2 / (2 * mu) := by positivity
  have h : (x - criticalLength Γ mu τ) ^ 2 < (y - criticalLength Γ mu τ) ^ 2 :=
    pow_lt_pow_left₀ (sub_lt_sub_right hxy _) (sub_nonneg.2 hx) two_ne_zero
  linarith [mul_lt_mul_of_pos_left h hk]

/-- The energy of a long crack falls without bound: the body breaks. -/
theorem tendsto_crackEnergy_atTop (hΓ : 0 ≤ Γ) (hmu : 0 < mu) (hτ : τ ≠ 0) :
    Tendsto (crackEnergy Γ mu τ) atTop atBot := by
  have hk : 0 < π * τ ^ 2 / (2 * mu) := by positivity
  have h : Tendsto (fun y => crackEnergy Γ mu τ (criticalLength Γ mu τ)
      - π * τ ^ 2 / (2 * mu) * (y - criticalLength Γ mu τ) ^ 2) atTop atBot := by
    refine tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp ?_)
    refine Tendsto.const_mul_atTop hk ((tendsto_pow_atTop two_ne_zero).comp ?_)
    exact tendsto_atTop_add_const_right _ _ tendsto_id
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
  exact (crackEnergy_eq hΓ hmu hτ hy).symm

/-- A crack of half length `a` is stable under the load `τ` iff the load is below the strength
`τ_c(a) = √(4Γ mu/(πa))`. -/
theorem lt_criticalLength_iff (ha : 0 < a) (hτ : 0 < τ) :
    a < criticalLength Γ mu τ ↔ τ < criticalStress Γ mu a := by
  rw [criticalLength, criticalStress, Real.lt_sqrt hτ.le, lt_div_iff₀ (by positivity),
    lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linear_combination h

/-- **Glass is weak because of its scratches**: the strength with a crack of half length `a` is
below the ideal strength `mu b/(2πd)` of a perfect crystal iff `a > 16 π Γ d²/(mu b²)`. -/
theorem criticalStress_lt_idealStrength_iff (ha : 0 < a) (hmu : 0 < mu) (hb : 0 < b)
    (hd : 0 < d) :
    criticalStress Γ mu a < mu * b / (2 * π * d) ↔ 16 * π * Γ * d ^ 2 / (mu * b ^ 2) < a := by
  have h0 : 0 < mu * b / (2 * π * d) := by positivity
  have h1 : (mu * b / (2 * π * d)) ^ 2 - 4 * Γ * mu / (π * a)
      = mu / (4 * π ^ 2 * d ^ 2 * a) * (mu * b ^ 2)
        * (a - 16 * π * Γ * d ^ 2 / (mu * b ^ 2)) := by
    field_simp
    ring
  rw [criticalStress, Real.sqrt_lt' h0, ← sub_pos, h1, ← sub_pos (a := a),
    mul_pos_iff_of_pos_left (by positivity)]

end PhysicsMath.Elasticity.Cracks
