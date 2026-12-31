module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import PhysicsMath.Mathematics.ConstantOfDerivZero
public import PhysicsMath.Thermodynamics.Mixtures.Raoult

/-!
# Distillation

In a column at total reflux every equilibrium stage multiplies `x/(1-x)` by the relative
volatility `α`, so `n` stages multiply it by `αⁿ` (Fenske), and any purity below `1` is reached.
In simple distillation, where the vapour is removed as it forms, the amounts in the residue obey
`dn₁/dn₂ = α n₁/n₂` (Rayleigh), so `n₁/n₂^α` stays constant and the residue becomes pure in the
less volatile substance.

## Physical assumptions
- Ideal solution and ideal vapour with vapour pressures `p₁`, `p₂` (`Raoult.lean`), taken constant
  over the column or the distillation (approximation: constant relative volatility).
- **Equilibrium stages**: the vapour that leaves a stage is in equilibrium with its liquid, and at
  total reflux it has the composition of the liquid on the next stage.
- **Simple distillation**: the vapour removed is that in equilibrium with the whole residue.

## Main results
- `fenske`, `exists_lt_iterate_vapourFraction`
- `rayleigh_invariant`, `hasDerivAt_rayleigh_solution`, `tendsto_residue_fraction`

## Not covered
Columns with finite reflux, energy balances and stages out of equilibrium.

## References
- M. R. Fenske, *Fractionation of Straight-Run Pennsylvania Gasoline*, Ind. Eng. Chem. **24**, 482
  (1932)
- Lord Rayleigh, *On the distillation of binary mixtures*, Phil. Mag. **4**, 521 (1902)
-/

@[expose] public section

open Real Set Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.Thermodynamics.Mixtures

variable {p₁ p₂ x : ℝ}

/-- The mole fraction stays in `[0, 1)` from stage to stage. -/
theorem iterate_vapourFraction_mem (h₁ : 0 < p₁) (h₂ : 0 < p₂) (hx : x ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    (vapourFraction p₁ p₂)^[n] x ∈ Ico (0 : ℝ) 1 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    set y := (vapourFraction p₁ p₂)^[n] x
    have h := bubblePressure_pos h₁ h₂ (Ico_subset_Icc_self ih)
    refine ⟨div_nonneg (mul_nonneg ih.1 h₁.le) h.le, (div_lt_one h).2 ?_⟩
    exact lt_add_of_pos_right _ (mul_pos (sub_pos.2 ih.2) h₂)

/-- **Fenske's equation**: `n` equilibrium stages at total reflux multiply `x/(1-x)` by `αⁿ`. -/
theorem fenske (h₁ : 0 < p₁) (h₂ : 0 < p₂) (hx : x ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    (vapourFraction p₁ p₂)^[n] x / (1 - (vapourFraction p₁ p₂)^[n] x)
      = (p₁ / p₂) ^ n * (x / (1 - x)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',
      vapourFraction_odds h₁ h₂ (iterate_vapourFraction_mem h₁ h₂ hx n), ih, pow_succ']
    ring

/-- **Any purity below one is reached** with enough stages, if `p₁ > p₂`. -/
theorem exists_lt_iterate_vapourFraction (h₂ : 0 < p₂) (h : p₂ < p₁) (hx : x ∈ Ioo (0 : ℝ) 1)
    {q : ℝ} (hq : q < 1) : ∃ n : ℕ, q < (vapourFraction p₁ p₂)^[n] x := by
  have hx' : x ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hx
  have hα : 1 < p₁ / p₂ := (one_lt_div h₂).2 h
  have hodds : 0 < x / (1 - x) := div_pos hx.1 (sub_pos.2 hx.2)
  have hlim := (tendsto_pow_atTop_atTop_of_one_lt hα).atTop_mul_const hodds
  obtain ⟨n, hn⟩ := (hlim.eventually_gt_atTop (q / (1 - q))).exists
  refine ⟨n, ?_⟩
  have hm := iterate_vapourFraction_mem (h₂.trans h) h₂ hx' n
  rw [← fenske (h₂.trans h) h₂ hx' n, div_lt_div_iff₀ (sub_pos.2 hq) (sub_pos.2 hm.2)] at hn
  linear_combination hn

/-- The vapour over a residue with the amounts `n₁`, `n₂` carries the substances in the ratio
`α n₁/n₂`. -/
theorem vapourFraction_odds_amounts {n₁ n₂ : ℝ} (h₁ : 0 < p₁) (h₂ : 0 < p₂) (hn₁ : 0 ≤ n₁)
    (hn₂ : 0 < n₂) :
    vapourFraction p₁ p₂ (n₁ / (n₁ + n₂)) / (1 - vapourFraction p₁ p₂ (n₁ / (n₁ + n₂)))
      = p₁ / p₂ * (n₁ / n₂) := by
  have h : 0 < n₁ + n₂ := add_pos_of_nonneg_of_pos hn₁ hn₂
  have hx : n₁ / (n₁ + n₂) ∈ Ico (0 : ℝ) 1 :=
    ⟨div_nonneg hn₁ h.le, (div_lt_one h).2 (lt_add_of_pos_right _ hn₂)⟩
  rw [vapourFraction_odds h₁ h₂ hx, one_sub_div h.ne', add_sub_cancel_left,
    div_div_div_cancel_right₀ h.ne']

/-- **Rayleigh's equation**: let `n₁ m` be the amount of the first substance in the residue when
`m` of the second is left, with `dn₁/dm = y/(1-y)`, the composition of the vapour that leaves.
Then `n₁ / m^α` is constant. -/
theorem rayleigh_invariant {n₁ : ℝ → ℝ} {M a b : ℝ} (h₁ : 0 < p₁) (h₂ : 0 < p₂)
    (hpos : ∀ m ∈ Ioo 0 M, 0 ≤ n₁ m)
    (hd : ∀ m ∈ Ioo 0 M, HasDerivAt n₁ (vapourFraction p₁ p₂ (n₁ m / (n₁ m + m))
      / (1 - vapourFraction p₁ p₂ (n₁ m / (n₁ m + m)))) m)
    (ha : a ∈ Ioo 0 M) (hb : b ∈ Ioo 0 M) : n₁ a / a ^ (p₁ / p₂) = n₁ b / b ^ (p₁ / p₂) := by
  have h : ∀ m ∈ Ioo 0 M, HasDerivAt (fun m => n₁ m / m ^ (p₁ / p₂)) 0 m := by
    intro m hm
    have hm0 : m ≠ 0 := hm.1.ne'
    have hp : m ^ (p₁ / p₂) ≠ 0 := (rpow_pos_of_pos hm.1 _).ne'
    have h := hd m hm
    rw [vapourFraction_odds_amounts h₁ h₂ (hpos m hm) hm.1] at h
    refine (h.div (hasDerivAt_rpow_const (Or.inl hm0)) hp).congr_deriv ?_
    rw [rpow_sub_one hm0]
    field_simp
    ring
  exact eq_of_hasDerivAt_zero isOpen_Ioo isPreconnected_Ioo h ha hb

/-- Rayleigh's equation has the solutions `n₁ = C m^α`, with any `C ≥ 0`. -/
theorem hasDerivAt_rayleigh_solution {C m : ℝ} (h₁ : 0 < p₁) (h₂ : 0 < p₂) (hC : 0 ≤ C)
    (hm : 0 < m) :
    HasDerivAt (fun m => C * m ^ (p₁ / p₂))
      (vapourFraction p₁ p₂ (C * m ^ (p₁ / p₂) / (C * m ^ (p₁ / p₂) + m))
        / (1 - vapourFraction p₁ p₂ (C * m ^ (p₁ / p₂) / (C * m ^ (p₁ / p₂) + m)))) m := by
  rw [vapourFraction_odds_amounts h₁ h₂ (mul_nonneg hC (rpow_pos_of_pos hm _).le) hm]
  refine ((hasDerivAt_rpow_const (Or.inl hm.ne')).const_mul C).congr_deriv ?_
  rw [rpow_sub_one hm.ne']
  ring

/-- **The residue becomes pure** in the less volatile substance: the mole fraction of the more
volatile one tends to zero as the residue is used up. -/
theorem tendsto_residue_fraction {n₁ : ℝ → ℝ} {M : ℝ} (h₂ : 0 < p₂) (h : p₂ < p₁) (hM : 0 < M)
    (hpos : ∀ m ∈ Ioo 0 M, 0 ≤ n₁ m)
    (hd : ∀ m ∈ Ioo 0 M, HasDerivAt n₁ (vapourFraction p₁ p₂ (n₁ m / (n₁ m + m))
      / (1 - vapourFraction p₁ p₂ (n₁ m / (n₁ m + m)))) m) :
    Tendsto (fun m => n₁ m / (n₁ m + m)) (𝓝[>] 0) (𝓝 0) := by
  have hα : 0 < p₁ / p₂ - 1 := sub_pos.2 ((one_lt_div h₂).2 h)
  have hb : M / 2 ∈ Ioo 0 M := ⟨half_pos hM, half_lt_self hM⟩
  set C := n₁ (M / 2) / (M / 2) ^ (p₁ / p₂) with hC
  have hu : Tendsto (fun m : ℝ => C * m ^ (p₁ / p₂ - 1)) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuousAt_rpow_const 0 (p₁ / p₂ - 1) (Or.inr hα.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).const_mul C
    rwa [zero_rpow hα.ne', mul_zero] at this
  have hlim := hu.div (hu.add_const 1) (by norm_num)
  rw [zero_add, zero_div] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hM] with m hm
  have hm0 : m ≠ 0 := hm.1.ne'
  have hp : m ^ (p₁ / p₂) ≠ 0 := (rpow_pos_of_pos hm.1 _).ne'
  have e : n₁ m = C * m ^ (p₁ / p₂ - 1) * m := by
    have := rayleigh_invariant (h₂.trans h) h₂ hpos hd hm hb
    rw [← hC, div_eq_iff hp] at this
    rw [this, rpow_sub_one hm0]
    field_simp
  have e' : n₁ m + m = (C * m ^ (p₁ / p₂ - 1) + 1) * m := by rw [e]; ring
  simp only [Pi.div_apply]
  rw [e', e, mul_div_mul_right _ _ hm0]

end PhysicsMath.Thermodynamics.Mixtures
