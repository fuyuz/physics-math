module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PhysicsMath.StatisticalMechanics.FiniteTimeEngines.TradeoffCycle

/-!
# An engine with two states and two baths

Two states with a transition that either bath can cause. A jump up takes the heat `ε_h` from the
hot bath or `ε_c` from the cold one; the difference is work. The rates are `1` downwards and
`e^{-β ε}` upwards. For `ε_c < ε_h` and `β_h ε_h < β_c ε_c` the engine goes up with the hot bath
and down with the cold one more often than the other way round: it has a positive power, the
efficiency `1 - ε_c/ε_h` below Carnot's, and satisfies all hypotheses of `Tradeoff` and
`TradeoffCycle`.

## Physical assumptions
Those of `Tradeoff`; the two states and the rates are inputs that describe the engine.

Not covered: the mechanism that takes up the work.

## Main results
- `isBath_twoStateRates`, `isStationaryDistribution_twoState`
- `twoState_engine`: positive power and efficiency
- `isEngineCycle_twoState`
-/

@[expose] public section

open Real Finset Set

namespace PhysicsMath.StatisticalMechanics.FiniteTimeEngines

open StochasticThermodynamics

/-- The rates of a bath of inverse temperature `β` between two states: `e^{-β ε}` upwards and `1`
downwards. -/
noncomputable def twoStateRates (β ε : ℝ) : Fin 2 → Fin 2 → ℝ :=
  fun i j => if i = 0 ∧ j = 1 then exp (-(β * ε)) else if i = 1 ∧ j = 0 then 1 else 0

/-- The heat taken from the bath: `ε` in a jump up, `-ε` in a jump down. -/
def twoStateHeat (ε : ℝ) : Fin 2 → Fin 2 → ℝ :=
  fun i j => if i = 0 ∧ j = 1 then ε else if i = 1 ∧ j = 0 then -ε else 0

/-- The stationary distribution of the two baths together. -/
noncomputable def twoStateDistribution (βh εh βc εc : ℝ) : Fin 2 → ℝ :=
  ![2 / (2 + exp (-(βh * εh)) + exp (-(βc * εc))),
    (exp (-(βh * εh)) + exp (-(βc * εc))) / (2 + exp (-(βh * εh)) + exp (-(βc * εc)))]

theorem isBath_twoStateRates (β ε : ℝ) : IsBath β (twoStateHeat ε) (twoStateRates β ε) := by
  refine ⟨fun i j _ => ?_, fun i j hij => ?_, fun i j => ?_, fun i j hij _ => ?_⟩
  · unfold twoStateRates
    split_ifs
    exacts [(exp_pos _).le, zero_le_one, le_rfl]
  · fin_cases i <;> fin_cases j <;> simp [twoStateRates, exp_pos] at hij ⊢
  · fin_cases i <;> fin_cases j <;> simp [twoStateHeat]
  · fin_cases i <;> fin_cases j <;> simp [twoStateRates, twoStateHeat, log_exp] at hij ⊢

theorem twoStateDistribution_pos (βh εh βc εc : ℝ) (i : Fin 2) :
    0 < twoStateDistribution βh εh βc εc i := by
  unfold twoStateDistribution
  fin_cases i <;> simp <;> positivity

theorem isStationaryDistribution_twoState (βh εh βc εc : ℝ) :
    IsStationaryDistribution (twoStateRates βh εh + twoStateRates βc εc)
      (twoStateDistribution βh εh βc εc) := by
  intro i
  have h : 2 + exp (-(βh * εh)) + exp (-(βc * εc)) ≠ 0 := by positivity
  fin_cases i <;> simp [masterRHS, flux, Fin.sum_univ_two, twoStateRates,
    twoStateDistribution] <;> field_simp <;> ring

private theorem bathHeat_twoState (β ε βh εh βc εc : ℝ) :
    bathHeat (twoStateHeat ε) (twoStateRates β ε) (twoStateDistribution βh εh βc εc)
      = ε * (2 * exp (-(β * ε)) - (exp (-(βh * εh)) + exp (-(βc * εc))))
        / (2 + exp (-(βh * εh)) + exp (-(βc * εc))) := by
  have h : 2 + exp (-(βh * εh)) + exp (-(βc * εc)) ≠ 0 := by positivity
  simp [bathHeat, current, flux, Fin.sum_univ_two, twoStateRates, twoStateHeat,
    twoStateDistribution]
  field_simp
  ring

/-- **The engine works**: it takes heat from the hot bath, delivers positive power and has the
efficiency `1 - ε_c/ε_h`, smaller than Carnot's `1 - β_h/β_c`. -/
theorem twoState_engine {βh εh βc εc : ℝ} (hβ : 0 < βc) (hc : 0 < εc) (hε : εc < εh)
    (h : βh * εh < βc * εc) :
    let p := twoStateDistribution βh εh βc εc
    let Jh := bathHeat (twoStateHeat εh) (twoStateRates βh εh) p
    let Jc := bathHeat (twoStateHeat εc) (twoStateRates βc εc) p
    0 < Jh ∧ 0 < Jh + Jc ∧ (Jh + Jc) / Jh = 1 - εc / εh ∧ 1 - εc / εh < 1 - βh / βc := by
  intro p Jh Jc
  set a := exp (-(βh * εh)) with ha
  set b := exp (-(βc * εc)) with hb
  have ab : b < a := exp_lt_exp.2 (neg_lt_neg h)
  have Z : 0 < 2 + a + b := by positivity
  have hh : Jh = εh * (a - b) / (2 + a + b) := by
    simp only [Jh, p, bathHeat_twoState, ← ha, ← hb]
    ring
  have hc' : Jc = -(εc * (a - b)) / (2 + a + b) := by
    simp only [Jc, p, bathHeat_twoState, ← ha, ← hb]
    ring
  have εh0 : 0 < εh := hc.trans hε
  have J0 : 0 < Jh := hh ▸ div_pos (mul_pos εh0 (sub_pos.2 ab)) Z
  have P : Jh + Jc = (εh - εc) * (a - b) / (2 + a + b) := by
    rw [hh, hc']
    ring
  refine ⟨J0, P ▸ div_pos (mul_pos (sub_pos.2 hε) (sub_pos.2 ab)) Z, ?_, ?_⟩
  · have h1 := (sub_pos.2 ab).ne'
    have h2 := εh0.ne'
    have h3 := Z.ne'
    rw [P, hh]
    field_simp
  · refine sub_lt_sub_left ?_ 1
    rw [div_lt_div_iff₀ hβ εh0]
    linear_combination h

/-- The stationary engine is a cycle of every period. -/
theorem isEngineCycle_twoState (βh εh βc εc : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsEngineCycle βh βc τ (fun _ => twoStateHeat εh) (fun _ => twoStateRates βh εh)
      (fun _ => twoStateHeat εc) (fun _ => twoStateRates βc εc)
      (fun _ => twoStateDistribution βh εh βc εc) where
  period := hτ
  hot _ _ := isBath_twoStateRates βh εh
  cold _ _ := isBath_twoStateRates βc εc
  continuous _ _ := ⟨continuousOn_const, continuousOn_const, continuousOn_const,
    continuousOn_const⟩
  master t _ i := (hasDerivWithinAt_const t _ _).congr_deriv
    (isStationaryDistribution_twoState βh εh βc εc i).symm
  positive _ _ := twoStateDistribution_pos βh εh βc εc
  periodic := rfl

end PhysicsMath.StatisticalMechanics.FiniteTimeEngines
