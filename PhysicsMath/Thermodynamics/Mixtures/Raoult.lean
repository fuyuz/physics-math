module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
# Raoult's law and the diagram of boiling

Above an ideal solution of two substances with vapour pressures `p₁`, `p₂` in the pure state, the
partial pressures are `x p₁` and `(1 - x) p₂`. So the pressure at which the liquid boils is linear
in the mole fraction `x`, and the vapour has the mole fraction `y = x p₁/p`, richer in the more
volatile substance.

## Physical assumptions
- **Ideal solution**: the chemical potential of a substance in the liquid is `μ* + T ln x`, with
  `μ*` that of the pure liquid, taken independent of the pressure. An input that describes the
  system and an approximation.
- **Ideal vapour**: in the vapour it is `μ⁰ + T ln p` with the partial pressure `p`; the total
  pressure is the sum of the partial pressures.
- Equilibrium: each substance has the same chemical potential in liquid and vapour
  (`PhaseRule/PhaseEquilibrium.lean`).

## Main results
- `partialPressure_eq`: **Raoult's law**
- `vapourFraction_odds`: `y/(1-y) = α x/(1-x)` with `α = p₁/p₂`
- `lt_vapourFraction`: the vapour is richer in the more volatile substance
- `existsUnique_dew`, `dewPressure_le_bubblePressure`: the line of dew lies below that of boiling
- `lever_rule`

## Not covered
The temperature-composition diagram and vapours that are not ideal.

## References
- J. H. Hildebrand, *Solubility. XII. Regular Solutions*, J. Am. Chem. Soc. **51**, 66 (1929)
-/

@[expose] public section

open Real Set

namespace PhysicsMath.Thermodynamics.Mixtures

/-- **Raoult's law**: if the pure liquid is in equilibrium with its vapour at the pressure `p'`,
and the substance in the solution with the mole fraction `x` with its vapour of the partial
pressure `p`, then `p = x p'`. Here `μl` and `μv` are the constants of the chemical potentials in
the liquid and in the vapour. -/
theorem partialPressure_eq {T μl μv p p' x : ℝ} (hT : T ≠ 0) (hx : 0 < x) (hp : 0 < p)
    (hp' : 0 < p') (hpure : μv + T * log p' = μl) (hmix : μv + T * log p = μl + T * log x) :
    p = x * p' := by
  have h : log p = log (x * p') := by
    refine mul_left_cancel₀ hT ?_
    rw [log_mul hx.ne' hp'.ne']
    linear_combination hmix - hpure
  exact log_injOn_pos hp (mul_pos hx hp') h

/-- The pressure `x p₁ + (1 - x) p₂` of the vapour of an ideal solution: the line of boiling. -/
def bubblePressure (p₁ p₂ x : ℝ) : ℝ := x * p₁ + (1 - x) * p₂

/-- The mole fraction `y = x p₁ / p` of the first substance in the vapour of a solution with the
mole fraction `x`. -/
noncomputable def vapourFraction (p₁ p₂ x : ℝ) : ℝ := x * p₁ / bubblePressure p₁ p₂ x

/-- The pressure `1/(y/p₁ + (1-y)/p₂)` at which a vapour of the mole fraction `y` begins to
condense: the line of dew. -/
noncomputable def dewPressure (p₁ p₂ y : ℝ) : ℝ := (y / p₁ + (1 - y) / p₂)⁻¹

variable {p₁ p₂ x y : ℝ}

theorem bubblePressure_pos (h₁ : 0 < p₁) (h₂ : 0 < p₂) (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < bubblePressure p₁ p₂ x := by
  rw [bubblePressure]
  rcases hx.1.eq_or_lt with h | h
  · simpa [← h] using h₂
  exact add_pos_of_pos_of_nonneg (mul_pos h h₁) (mul_nonneg (sub_nonneg.2 hx.2) h₂.le)

theorem vapourFraction_mem_Ioo (h₁ : 0 < p₁) (h₂ : 0 < p₂) (hx : x ∈ Ioo (0 : ℝ) 1) :
    vapourFraction p₁ p₂ x ∈ Ioo (0 : ℝ) 1 := by
  have h := bubblePressure_pos h₁ h₂ (Ioo_subset_Icc_self hx)
  refine ⟨div_pos (mul_pos hx.1 h₁) h, (div_lt_one h).2 ?_⟩
  exact lt_add_of_pos_right _ (mul_pos (sub_pos.2 hx.2) h₂)

/-- **The composition of the vapour**: `y/(1-y) = α x/(1-x)` with the relative volatility
`α = p₁/p₂`. -/
theorem vapourFraction_odds (h₁ : 0 < p₁) (h₂ : 0 < p₂) (hx : x ∈ Ico (0 : ℝ) 1) :
    vapourFraction p₁ p₂ x / (1 - vapourFraction p₁ p₂ x) = p₁ / p₂ * (x / (1 - x)) := by
  have h := (bubblePressure_pos h₁ h₂ (Ico_subset_Icc_self hx)).ne'
  have h1 : (1 : ℝ) - x ≠ 0 := (sub_pos.2 hx.2).ne'
  have hsub : 1 - vapourFraction p₁ p₂ x = (1 - x) * p₂ / bubblePressure p₁ p₂ x := by
    rw [vapourFraction, one_sub_div h, bubblePressure, add_sub_cancel_left]
  rw [hsub, vapourFraction]
  have h2 := h₂.ne'
  field_simp

/-- **The vapour is richer in the more volatile substance.** -/
theorem lt_vapourFraction (h₂ : 0 < p₂) (h : p₂ < p₁) (hx : x ∈ Ioo (0 : ℝ) 1) :
    x < vapourFraction p₁ p₂ x := by
  have hp := bubblePressure_pos (h₂.trans h) h₂ (Ioo_subset_Icc_self hx)
  rw [vapourFraction, lt_div_iff₀ hp, bubblePressure]
  have := mul_pos (mul_pos hx.1 (sub_pos.2 hx.2)) (sub_pos.2 h)
  linarith

/-- **The line of dew**: a vapour with the mole fraction `y` is that of exactly one solution, and
that solution boils at the pressure `dewPressure p₁ p₂ y`. -/
theorem existsUnique_dew (h₁ : 0 < p₁) (h₂ : 0 < p₂) (hy : y ∈ Icc (0 : ℝ) 1) :
    (∃! x, x ∈ Icc (0 : ℝ) 1 ∧ vapourFraction p₁ p₂ x = y)
      ∧ ∀ x ∈ Icc (0 : ℝ) 1, vapourFraction p₁ p₂ x = y →
        bubblePressure p₁ p₂ x = dewPressure p₁ p₂ y := by
  have hden : 0 < y * p₂ + (1 - y) * p₁ := bubblePressure_pos h₂ h₁ hy
  have hiff : ∀ x ∈ Icc (0 : ℝ) 1, (vapourFraction p₁ p₂ x = y
      ↔ x = y * p₂ / (y * p₂ + (1 - y) * p₁)) := by
    intro x hx
    rw [vapourFraction, div_eq_iff (bubblePressure_pos h₁ h₂ hx).ne', eq_div_iff hden.ne',
      bubblePressure]
    constructor <;> intro h <;> linear_combination h
  have hmem : y * p₂ / (y * p₂ + (1 - y) * p₁) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (mul_nonneg hy.1 h₂.le) hden.le, (div_le_one hden).2
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hy.2) h₁.le))⟩
  refine ⟨⟨_, ⟨hmem, (hiff _ hmem).2 rfl⟩, fun x hx => (hiff x hx.1).1 hx.2⟩,
    fun x hx h => ?_⟩
  have h1 := h₁.ne'
  have h2 := h₂.ne'
  have hd := hden.ne'
  rw [(hiff x hx).1 h, bubblePressure, dewPressure]
  have e : y / p₁ + (1 - y) / p₂ = (y * p₂ + (1 - y) * p₁) / (p₁ * p₂) := by field_simp
  rw [e, inv_div]
  field_simp
  ring

/-- **In the diagram of pressure and composition the line of dew lies below the line of
boiling.** -/
theorem dewPressure_le_bubblePressure (h₁ : 0 < p₁) (h₂ : 0 < p₂) (hy : y ∈ Icc (0 : ℝ) 1) :
    dewPressure p₁ p₂ y ≤ bubblePressure p₁ p₂ y := by
  have h1 := h₁.ne'
  have h2 := h₂.ne'
  have hden : 0 < y * p₂ + (1 - y) * p₁ := bubblePressure_pos h₂ h₁ hy
  have e : y / p₁ + (1 - y) / p₂ = (y * p₂ + (1 - y) * p₁) / (p₁ * p₂) := by field_simp
  rw [dewPressure, e, inv_div, div_le_iff₀ hden, bubblePressure]
  have := mul_nonneg (mul_nonneg hy.1 (sub_nonneg.2 hy.2)) (sq_nonneg (p₁ - p₂))
  linear_combination this

/-- Strictly below, if the two substances differ in volatility and both are present. -/
theorem dewPressure_lt_bubblePressure (h₁ : 0 < p₁) (h₂ : 0 < p₂) (h : p₁ ≠ p₂)
    (hy : y ∈ Ioo (0 : ℝ) 1) : dewPressure p₁ p₂ y < bubblePressure p₁ p₂ y := by
  have h1 := h₁.ne'
  have h2 := h₂.ne'
  have hden : 0 < y * p₂ + (1 - y) * p₁ :=
    bubblePressure_pos h₂ h₁ (Ioo_subset_Icc_self hy)
  have e : y / p₁ + (1 - y) / p₂ = (y * p₂ + (1 - y) * p₁) / (p₁ * p₂) := by field_simp
  rw [dewPressure, e, inv_div, div_lt_iff₀ hden, bubblePressure]
  have := mul_pos (mul_pos hy.1 (sub_pos.2 hy.2)) (sq_pos_of_ne_zero (sub_ne_zero.2 h))
  linear_combination this

/-- **The lever rule**: `n` molecules with the overall mole fraction `z` divide into `nl` of liquid
with `x` and `ng` of vapour with `y`, in inverse proportion to the distances from `z`. -/
theorem lever_rule {n nl ng z : ℝ} (hn : nl + ng = n) (h : nl * x + ng * y = n * z) :
    ng * (y - x) = n * (z - x) ∧ nl * (y - x) = n * (y - z) :=
  ⟨by linear_combination h - x * hn, by linear_combination y * hn - h⟩

end PhysicsMath.Thermodynamics.Mixtures
