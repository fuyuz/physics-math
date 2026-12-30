module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Janssen's silo

Grain in a cylindrical silo of diameter `D` presses against the wall, and the friction at the wall
carries part of the weight. The vertical stress `σ` at the depth `z` obeys
`σ' = ρ g - σ / λ` with `λ = D / (4 μ K)`, hence `σ(z) = ρ g λ (1 - e^{-z/λ})`: the pressure at
the bottom does not grow beyond `ρ g λ`, however high the silo is filled.

## Physical assumptions
Inputs that describe the system: the stresses are the same over a cross section; the horizontal
stress is `K` times the vertical one; the friction at the wall is everywhere at its limit `μ`
times the horizontal stress and carries weight; the density `ρ` is constant; the top is free.

## Main definitions
- `IsJanssenStress ρ g D μ K σ`: the balance of forces on a slice

## Main results
- `IsJanssenStress.eq`: the stress
- `IsJanssenStress.lt_saturation`, `IsJanssenStress.tendsto`, `IsJanssenStress.le_hydrostatic`
- `isJanssenStress_janssen`: such a stress exists

## References
- H. A. Janssen, *Versuche über Getreidedruck in Silozellen*, Z. Ver. Dtsch. Ing. **39**, 1045
  (1895)
-/

@[expose] public section

open Set Filter Real
open scoped Topology

namespace PhysicsMath.SoftMatter.Granular

/-- The balance of forces on a slice of the grain: the stress on its two faces, its weight and the
friction `μ K σ` on the wall add up to zero. The top `z = 0` is free. -/
structure IsJanssenStress (ρ g D μ K : ℝ) (σ : ℝ → ℝ) : Prop where
  /-- There is no stress at the free surface. -/
  top : σ 0 = 0
  /-- The balance `(π D²/4) σ' = (π D²/4) ρ g - π D μ K σ` of a slice. -/
  balance : ∀ z, 0 ≤ z → ∃ σ', HasDerivAt σ σ' z ∧
    π * D ^ 2 / 4 * σ' = π * D ^ 2 / 4 * (ρ * g) - π * D * (μ * (K * σ z))

/-- The **screening length** `λ = D / (4 μ K)`. -/
noncomputable def screeningLength (D μ K : ℝ) : ℝ := D / (4 * μ * K)

/-- Janssen's stress `ρ g λ (1 - e^{-z/λ})`. -/
noncomputable def janssen (ρ g D μ K z : ℝ) : ℝ :=
  ρ * g * screeningLength D μ K * (1 - exp (-z / screeningLength D μ K))

variable {ρ g D μ K : ℝ} {σ : ℝ → ℝ}

private theorem screeningLength_pos (hD : 0 < D) (hμ : 0 < μ) (hK : 0 < K) :
    0 < screeningLength D μ K := div_pos hD (by positivity)

private theorem hasDerivAt_janssen (hD : 0 < D) (hμ : 0 < μ) (hK : 0 < K) (z : ℝ) :
    HasDerivAt (janssen ρ g D μ K)
      (ρ * g - janssen ρ g D μ K z / screeningLength D μ K) z := by
  have hl := (screeningLength_pos hD hμ hK).ne'
  have h := ((((hasDerivAt_id z).neg.div_const (screeningLength D μ K)).exp.const_sub 1).const_mul
    (ρ * g * screeningLength D μ K))
  refine h.congr_deriv ?_
  simp only [janssen, Pi.neg_apply, id]
  field_simp
  ring

private theorem balance_iff (hD : 0 < D) (σ' s : ℝ) :
    π * D ^ 2 / 4 * σ' = π * D ^ 2 / 4 * (ρ * g) - π * D * (μ * (K * s)) ↔
      σ' = ρ * g - s / screeningLength D μ K := by
  have h : π * D ^ 2 / 4 * (ρ * g - s / screeningLength D μ K)
      = π * D ^ 2 / 4 * (ρ * g) - π * D * (μ * (K * s)) := by
    rw [screeningLength, div_div_eq_mul_div]
    field_simp
  have h0 : π * D ^ 2 / 4 ≠ 0 := by positivity
  rw [← h]
  exact ⟨fun e => mul_left_cancel₀ h0 e, fun e => by rw [e]⟩

/-- There is such a stress. -/
theorem isJanssenStress_janssen (hD : 0 < D) (hμ : 0 < μ) (hK : 0 < K) :
    IsJanssenStress ρ g D μ K (janssen ρ g D μ K) :=
  ⟨by simp [janssen], fun z _ =>
    ⟨_, hasDerivAt_janssen hD hμ hK z, (balance_iff hD _ _).2 rfl⟩⟩

namespace IsJanssenStress

/-- **Janssen's law**: the balance of the slices determines the stress. -/
theorem eq (h : IsJanssenStress ρ g D μ K σ) (hD : 0 < D) (hμ : 0 < μ) (hK : 0 < K) {z : ℝ}
    (hz : 0 ≤ z) : σ z = janssen ρ g D μ K z := by
  set l := screeningLength D μ K with hl
  have hl0 := (screeningLength_pos hD hμ hK).ne'
  rw [← hl] at hl0
  set f : ℝ → ℝ := fun s => (σ s - janssen ρ g D μ K s) * exp (s / l) with hf
  have d : ∀ s, 0 ≤ s → HasDerivAt f 0 s := fun s hs => by
    obtain ⟨σ', hσ, hb⟩ := h.balance s hs
    rw [balance_iff hD] at hb
    have h1 := (hσ.fun_sub (hasDerivAt_janssen (ρ := ρ) (g := g) hD hμ hK s)).fun_mul
      ((hasDerivAt_id s).div_const l).exp
    refine h1.congr_deriv ?_
    rw [hb, ← hl]
    simp only [id]
    field_simp
    ring
  have const : f z = f 0 := constant_of_has_deriv_right_zero (a := 0) (b := z)
    (fun s hs => (d s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (d s hs.1).hasDerivWithinAt) z (right_mem_Icc.2 hz)
  have f0 : f 0 = 0 := by simp [hf, h.top, janssen]
  rw [f0] at const
  exact sub_eq_zero.1 ((mul_eq_zero.1 const).resolve_right (exp_ne_zero _))

/-- **The pressure does not grow beyond `ρ g λ`.** -/
theorem lt_saturation (h : IsJanssenStress ρ g D μ K σ) (hD : 0 < D) (hμ : 0 < μ) (hK : 0 < K)
    (hρ : 0 < ρ * g) {z : ℝ} (hz : 0 ≤ z) : σ z < ρ * g * screeningLength D μ K := by
  rw [h.eq hD hμ hK hz, janssen]
  exact mul_lt_of_lt_one_right (mul_pos hρ (screeningLength_pos hD hμ hK))
    (sub_lt_self _ (exp_pos _))

/-- The pressure tends to `ρ g λ` for a high silo. -/
theorem tendsto (h : IsJanssenStress ρ g D μ K σ) (hD : 0 < D) (hμ : 0 < μ) (hK : 0 < K) :
    Tendsto σ atTop (𝓝 (ρ * g * screeningLength D μ K)) := by
  have h1 : Tendsto (fun z => exp (-z / screeningLength D μ K)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.atBot_div_const (screeningLength_pos hD hμ hK))
  have h2 := (h1.const_sub 1).const_mul (ρ * g * screeningLength D μ K)
  rw [sub_zero, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with z hz
  exact (h.eq hD hμ hK hz).symm

/-- The pressure is at most the hydrostatic pressure `ρ g z`. -/
theorem le_hydrostatic (h : IsJanssenStress ρ g D μ K σ) (hD : 0 < D) (hμ : 0 < μ) (hK : 0 < K)
    (hρ : 0 ≤ ρ * g) {z : ℝ} (hz : 0 ≤ z) : σ z ≤ ρ * g * z := by
  rw [h.eq hD hμ hK hz, janssen]
  have hl := screeningLength_pos hD hμ hK
  have h1 := add_one_le_exp (-z / screeningLength D μ K)
  have h2 : screeningLength D μ K * (1 - exp (-z / screeningLength D μ K)) ≤ z := by
    have h3 : 1 - exp (-z / screeningLength D μ K) ≤ z / screeningLength D μ K := by
      rw [neg_div] at h1 ⊢
      linarith
    rw [mul_comm]
    exact (le_div_iff₀ hl).1 h3
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 hρ

end IsJanssenStress

end PhysicsMath.SoftMatter.Granular
