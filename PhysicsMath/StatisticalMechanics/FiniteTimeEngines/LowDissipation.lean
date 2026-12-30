module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Engines with low dissipation

A Carnot cycle that runs for the times `t₁` on the hot and `t₂` on the cold isotherm takes and
gives, to first order in `1/t`, the heats

`Q_h = T_h (S - a/t₁)`, `Q_c = T_c (S + b/t₂)`,

with the entropy `S` of the reversible cycle and the dissipation constants `a, b > 0`. Its power
`(Q_h - Q_c)/(t₁ + t₂)` has a greatest value, `(T_h - T_c)² S²/(4 (√(T_h a) + √(T_c b))²)`, at a
unique pair of times, and the efficiency there is `η_C/(2 - γ η_C)` with
`γ = √(T_h a)/(√(T_h a) + √(T_c b))`. Hence

`η_C/2 < η < η_C/(2 - η_C)`,

and `η = 1 - √(T_c/T_h)` for `a = b` (Esposito, Kawai, Lindenberg, Van den Broeck).

## Physical assumptions
The heats of a cycle with low dissipation (an input that describes the model). The time of the
adiabatic steps is neglected.

Not covered: the derivation of these heats from a dynamics.

## Main definitions
- `lowDissipationPower`, `lowDissipationEfficiency`

## Main results
- `isGreatest_lowDissipationPower`, `eq_of_lowDissipationPower_eq`
- `lowDissipationEfficiency_bounds`, `lowDissipationEfficiency_symmetric`

## References
- M. Esposito, R. Kawai, K. Lindenberg, C. Van den Broeck, *Efficiency at Maximum Power of
  Low-Dissipation Carnot Engines*, Phys. Rev. Lett. **105**, 150603 (2010)
-/

@[expose] public section

open Real

namespace PhysicsMath.StatisticalMechanics.FiniteTimeEngines

/-- The **power** `(Q_h - Q_c)/(t₁ + t₂)` with `Q_h = T_h (S - a/t₁)` and
`Q_c = T_c (S + b/t₂)`. -/
noncomputable def lowDissipationPower (Th Tc S a b t₁ t₂ : ℝ) : ℝ :=
  (Th * (S - a / t₁) - Tc * (S + b / t₂)) / (t₁ + t₂)

/-- The **efficiency** `(Q_h - Q_c)/Q_h`. -/
noncomputable def lowDissipationEfficiency (Th Tc S a b t₁ t₂ : ℝ) : ℝ :=
  (Th * (S - a / t₁) - Tc * (S + b / t₂)) / (Th * (S - a / t₁))

/-- The time of the hot isotherm at the greatest power,
`2 α (α + β)/((T_h - T_c) S)` with `α = √(T_h a)`, `β = √(T_c b)`. -/
noncomputable def optimalHotTime (Th Tc S a b : ℝ) : ℝ :=
  2 * √(Th * a) * (√(Th * a) + √(Tc * b)) / ((Th - Tc) * S)

/-- The time of the cold isotherm at the greatest power. -/
noncomputable def optimalColdTime (Th Tc S a b : ℝ) : ℝ :=
  2 * √(Tc * b) * (√(Th * a) + √(Tc * b)) / ((Th - Tc) * S)

variable {Th Tc S a b t₁ t₂ : ℝ}

/-- The distance of the power from its bound as a sum of two squares. -/
private theorem powerBound_sub_eq {α β W : ℝ} (hα : α ^ 2 = Th * a) (hβ : β ^ 2 = Tc * b)
    (hW : W = (Th - Tc) * S) (h0 : α + β ≠ 0) (h1 : 0 < t₁) (h2 : 0 < t₂) :
    W ^ 2 / (4 * (α + β) ^ 2) - lowDissipationPower Th Tc S a b t₁ t₂
      = (W * (t₁ + t₂) - 2 * (α + β) ^ 2) ^ 2 / (4 * (α + β) ^ 2 * (t₁ + t₂) ^ 2)
        + (α * t₂ - β * t₁) ^ 2 / (t₁ * t₂ * (t₁ + t₂) ^ 2) := by
  have e : lowDissipationPower Th Tc S a b t₁ t₂ = (W - α ^ 2 / t₁ - β ^ 2 / t₂) / (t₁ + t₂) := by
    rw [lowDissipationPower, hW, hα, hβ]
    ring
  have h3 := (add_pos h1 h2).ne'
  have h4 := h1.ne'
  have h5 := h2.ne'
  rw [e]
  field_simp
  ring

variable (hTc : 0 < Tc) (hT : Tc < Th) (hS : 0 < S) (ha : 0 < a) (hb : 0 < b)
include hTc hT hS ha hb

private theorem facts :
    0 < √(Th * a) ∧ 0 < √(Tc * b) ∧ 0 < (Th - Tc) * S
      ∧ √(Th * a) ^ 2 = Th * a ∧ √(Tc * b) ^ 2 = Tc * b := by
  have h1 : 0 < Th * a := mul_pos (hTc.trans hT) ha
  have h2 : 0 < Tc * b := mul_pos hTc hb
  exact ⟨sqrt_pos.2 h1, sqrt_pos.2 h2, mul_pos (sub_pos.2 hT) hS, sq_sqrt h1.le, sq_sqrt h2.le⟩

theorem optimalHotTime_pos : 0 < optimalHotTime Th Tc S a b := by
  obtain ⟨α0, β0, W0, -, -⟩ := facts hTc hT hS ha hb
  exact div_pos (mul_pos (mul_pos two_pos α0) (add_pos α0 β0)) W0

theorem optimalColdTime_pos : 0 < optimalColdTime Th Tc S a b := by
  obtain ⟨α0, β0, W0, -, -⟩ := facts hTc hT hS ha hb
  exact div_pos (mul_pos (mul_pos two_pos β0) (add_pos α0 β0)) W0

/-- At the optimal times the power is `(T_h - T_c)² S²/(4 (α + β)²)`. -/
private theorem lowDissipationPower_optimal :
    lowDissipationPower Th Tc S a b (optimalHotTime Th Tc S a b) (optimalColdTime Th Tc S a b)
      = ((Th - Tc) * S) ^ 2 / (4 * (√(Th * a) + √(Tc * b)) ^ 2) := by
  obtain ⟨α0, β0, W0, hα, hβ⟩ := facts hTc hT hS ha hb
  have s0 := (add_pos α0 β0).ne'
  have h := powerBound_sub_eq (S := S) hα hβ rfl s0 (optimalHotTime_pos hTc hT hS ha hb)
    (optimalColdTime_pos hTc hT hS ha hb)
  have z1 : (Th - Tc) * S * (optimalHotTime Th Tc S a b + optimalColdTime Th Tc S a b)
      - 2 * (√(Th * a) + √(Tc * b)) ^ 2 = 0 := by
    rw [optimalHotTime, optimalColdTime, ← add_div, mul_div_cancel₀ _ W0.ne']
    ring
  have z2 : √(Th * a) * optimalColdTime Th Tc S a b
      - √(Tc * b) * optimalHotTime Th Tc S a b = 0 := by
    rw [optimalHotTime, optimalColdTime]
    ring
  rw [z1, z2, zero_pow two_ne_zero, zero_div, zero_div, add_zero, sub_eq_zero] at h
  exact h.symm

/-- **The greatest power** of an engine with low dissipation,
`(T_h - T_c)² S²/(4 (√(T_h a) + √(T_c b))²)`, attained at the optimal times. -/
theorem isGreatest_lowDissipationPower :
    IsGreatest {P | ∃ t₁ t₂, 0 < t₁ ∧ 0 < t₂ ∧ P = lowDissipationPower Th Tc S a b t₁ t₂}
      (lowDissipationPower Th Tc S a b (optimalHotTime Th Tc S a b)
        (optimalColdTime Th Tc S a b)) := by
  refine ⟨⟨_, _, optimalHotTime_pos hTc hT hS ha hb, optimalColdTime_pos hTc hT hS ha hb, rfl⟩,
    ?_⟩
  rintro _ ⟨t₁, t₂, h1, h2, rfl⟩
  obtain ⟨α0, β0, -, hα, hβ⟩ := facts hTc hT hS ha hb
  rw [lowDissipationPower_optimal hTc hT hS ha hb, ← sub_nonneg,
    powerBound_sub_eq (S := S) hα hβ rfl (add_pos α0 β0).ne' h1 h2]
  have := add_pos h1 h2
  positivity

/-- The greatest power is reached at the optimal times only. -/
theorem eq_of_lowDissipationPower_eq (h1 : 0 < t₁) (h2 : 0 < t₂)
    (h : lowDissipationPower Th Tc S a b t₁ t₂
      = lowDissipationPower Th Tc S a b (optimalHotTime Th Tc S a b)
        (optimalColdTime Th Tc S a b)) :
    t₁ = optimalHotTime Th Tc S a b ∧ t₂ = optimalColdTime Th Tc S a b := by
  obtain ⟨α0, β0, W0, hα, hβ⟩ := facts hTc hT hS ha hb
  have s0 := add_pos α0 β0
  have t0 := add_pos h1 h2
  have d := powerBound_sub_eq (S := S) hα hβ rfl s0.ne' h1 h2
  rw [h, lowDissipationPower_optimal hTc hT hS ha hb, sub_self, eq_comm,
    add_eq_zero_iff_of_nonneg (by positivity) (by positivity), div_eq_zero_iff,
    or_iff_left (by positivity), pow_eq_zero_iff two_ne_zero, div_eq_zero_iff,
    or_iff_left (by positivity), pow_eq_zero_iff two_ne_zero, sub_eq_zero, sub_eq_zero] at d
  obtain ⟨sum, ratio⟩ := d
  have e1 : t₁ * ((Th - Tc) * S) = 2 * √(Th * a) * (√(Th * a) + √(Tc * b)) := by
    refine mul_right_cancel₀ s0.ne' ?_
    linear_combination √(Th * a) * sum - (Th - Tc) * S * ratio
  have e2 : t₂ * ((Th - Tc) * S) = 2 * √(Tc * b) * (√(Th * a) + √(Tc * b)) := by
    refine mul_right_cancel₀ s0.ne' ?_
    linear_combination √(Tc * b) * sum + (Th - Tc) * S * ratio
  exact ⟨(eq_div_iff W0.ne').2 e1, (eq_div_iff W0.ne').2 e2⟩

/-- The efficiency at the greatest power is `η_C/(2 - γ η_C)`. -/
theorem lowDissipationEfficiency_optimal :
    lowDissipationEfficiency Th Tc S a b (optimalHotTime Th Tc S a b)
        (optimalColdTime Th Tc S a b)
      = (1 - Tc / Th)
        / (2 - √(Th * a) / (√(Th * a) + √(Tc * b)) * (1 - Tc / Th)) := by
  obtain ⟨α0, β0, W0, hα, hβ⟩ := facts hTc hT hS ha hb
  have Th0 := hTc.trans hT
  have s0 := add_pos α0 β0
  set α := √(Th * a) with hαd
  set β := √(Tc * b) with hβd
  have hot : Th * (S - a / optimalHotTime Th Tc S a b)
      = Th * S - α * ((Th - Tc) * S) / (2 * (α + β)) := by
    rw [mul_sub, mul_div_assoc', ← hα, optimalHotTime, ← hαd, ← hβd]
    have h1 := α0.ne'
    have h2 := s0.ne'
    have h3 := (sub_pos.2 hT).ne'
    have h4 := hS.ne'
    field_simp
  have cold : Tc * (S + b / optimalColdTime Th Tc S a b)
      = Tc * S + β * ((Th - Tc) * S) / (2 * (α + β)) := by
    rw [mul_add, mul_div_assoc', ← hβ, optimalColdTime, ← hαd, ← hβd]
    have h1 := β0.ne'
    have h2 := s0.ne'
    have h3 := (sub_pos.2 hT).ne'
    have h4 := hS.ne'
    field_simp
  have work : Th * S - α * ((Th - Tc) * S) / (2 * (α + β))
      - (Tc * S + β * ((Th - Tc) * S) / (2 * (α + β))) = (Th - Tc) * S / 2 := by
    have h2 := s0.ne'
    field_simp
    ring
  have heat : Th * S - α * ((Th - Tc) * S) / (2 * (α + β))
      = S * Th / 2 * (2 - α / (α + β) * (1 - Tc / Th)) := by
    have h2 := s0.ne'
    have h5 := Th0.ne'
    field_simp
  have num : (Th - Tc) * S / 2 = S * Th / 2 * (1 - Tc / Th) := by
    have h5 := Th0.ne'
    field_simp
  rw [lowDissipationEfficiency, hot, cold, work, heat, num,
    mul_div_mul_left _ _ (div_pos (mul_pos hS Th0) two_pos).ne']

/-- **The bounds of Esposito et al.**: at the greatest power `η_C/2 < η < η_C/(2 - η_C)`. -/
theorem lowDissipationEfficiency_bounds :
    let η := lowDissipationEfficiency Th Tc S a b (optimalHotTime Th Tc S a b)
      (optimalColdTime Th Tc S a b)
    (1 - Tc / Th) / 2 < η ∧ η < (1 - Tc / Th) / (2 - (1 - Tc / Th)) := by
  intro η
  obtain ⟨α0, β0, -, -, -⟩ := facts hTc hT hS ha hb
  have Th0 := hTc.trans hT
  set ηC := 1 - Tc / Th with hηC
  set γ := √(Th * a) / (√(Th * a) + √(Tc * b)) with hγ
  have η0 : 0 < ηC := sub_pos.2 ((div_lt_one Th0).2 hT)
  have η1 : ηC < 1 := sub_lt_self _ (div_pos hTc Th0)
  have γ0 : 0 < γ := div_pos α0 (add_pos α0 β0)
  have γ1 : γ < 1 := (div_lt_one (add_pos α0 β0)).2 (lt_add_of_pos_right _ β0)
  have e : η = ηC / (2 - γ * ηC) := lowDissipationEfficiency_optimal hTc hT hS ha hb
  have h1 : γ * ηC < ηC := mul_lt_of_lt_one_left η0 γ1
  have h2 : 0 < γ * ηC := mul_pos γ0 η0
  rw [e]
  exact ⟨div_lt_div_of_pos_left η0 (by linarith) (by linarith),
    div_lt_div_of_pos_left η0 (by linarith) (by linarith)⟩

/-- For equal dissipation constants, `a = b`, the efficiency at the greatest power is
`1 - √(T_c/T_h)`, that of Curzon and Ahlborn. -/
theorem lowDissipationEfficiency_symmetric (hab : a = b) :
    lowDissipationEfficiency Th Tc S a b (optimalHotTime Th Tc S a b)
        (optimalColdTime Th Tc S a b) = 1 - √(Tc / Th) := by
  have Th0 := hTc.trans hT
  rw [lowDissipationEfficiency_optimal hTc hT hS ha hb, ← hab, sqrt_mul Th0.le, sqrt_mul hTc.le,
    ← add_mul, mul_div_mul_right _ _ (sqrt_pos.2 ha).ne', sqrt_div hTc.le]
  set s := √Th with hs
  set t := √Tc with ht
  have s0 : 0 < s := sqrt_pos.2 Th0
  have t0 : 0 < t := sqrt_pos.2 hTc
  have h1 : Th = s ^ 2 := (sq_sqrt Th0.le).symm
  have h2 : Tc = t ^ 2 := (sq_sqrt hTc.le).symm
  have e : 2 - s / (s + t) * (1 - t ^ 2 / s ^ 2) = (s + t) / s := by
    have h3 := s0.ne'
    have h4 := (add_pos s0 t0).ne'
    field_simp
    ring
  rw [h1, h2, e]
  have h3 := s0.ne'
  have h4 := (add_pos s0 t0).ne'
  field_simp
  ring

end PhysicsMath.StatisticalMechanics.FiniteTimeEngines
