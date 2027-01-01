module

public import Mathlib.Data.Fin.VecNotation
public import PhysicsMath.Mathematics.Tanhc
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SharpCurrentForm
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.Winding

/-!
# The sharp price of a clock needs its condition

The sharp form `λ_R ≥ 2N sin² (π/N) · J coth (A / 2N)` of `SharpCurrentForm.lean` has the condition
`λ_R ≤ λ_I`, or a weaker one that can hold only for more than four states. For three states the form
holds without it (`RateMeans.lean`). For four states it does not, not even for the slowest mode: the
ring with the rates

  `a = (36, 26, 32, 144)` forward and `b = (21, 28, 70, 70)` backward

has the exponents `0`, `-72 ± 2i` and `-283`, the current `J = 276/283` and the affinity
`A = log (89856/60025) ≈ 0.403`. The sharp form would give `λ_R ≥ 77.4`, but `λ_R = 72`. The ring is
weakly driven, and its slowest mode decays long before it has turned once.

The sector of Kolchinsky, Ohga and Ito and the inequality for two points (`TwoPointBound.lean`) hold
for this mode as for every mode; they do not exclude a slow decay if `λ_R` is much larger than
`λ_I`. What remains for every mode is the smallest of the numbers `2k sin² (π/k) J coth (A / 2k)`
with `3 ≤ k ≤ N` (`SharpBoundEveryRing.lean`), here `λ_R ≥ 65.4` from `k = 3`. For `N ≥ 5` and
strong driving the sharp form does hold for every mode (`SharpFormEveryMode.lean`). The example was
found by a numerical search and is verified here with exact numbers.

Not covered: examples with more than four states.

## Physical assumptions
The system is a Markov jump process on a ring of four states, in its stationary state.

## Main results
- `SingleCycle.stationary_fourStates`, `SingleCycle.current_fourStates`: the stationary state
- `SingleCycle.isSlowestMode_fourStates`: the slowest mode has the exponent `-72 + 2i`
- `SingleCycle.exists_slowestMode_lt_sharp_form`: **the sharp form fails for this mode**

## References
- A. Kolchinsky, N. Ohga, S. Ito, *Cycle affinity and winding localize eigenvalues of Markov
  generators*, arXiv:2605.15884 (2026)
-/

@[expose] public section

open Finset

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle

open Mathematics

/-- A weakly driven ring of four states with very different rates. -/
def fourStates : SingleCycle 4 where
  a := ![36, 26, 32, 144]
  b := ![21, 28, 70, 70]
  three_le := by norm_num
  a_pos i := by fin_cases i <;> simp
  b_pos i := by fin_cases i <;> simp

private theorem forall_four {P : ZMod 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (i : ZMod 4) : P i := by
  fin_cases i
  exacts [h0, h1, h2, h3]

private theorem a_four : fourStates.a 0 = 36 ∧ fourStates.a 1 = 26 ∧ fourStates.a 2 = 32
    ∧ fourStates.a 3 = 144 := ⟨rfl, rfl, rfl, rfl⟩

private theorem b_four : fourStates.b 0 = 21 ∧ fourStates.b 1 = 28 ∧ fourStates.b 2 = 70
    ∧ fourStates.b 3 = 70 := ⟨rfl, rfl, rfl, rfl⟩

private theorem succ_four : (0 : ZMod 4) + 1 = 1 ∧ (1 : ZMod 4) + 1 = 2 ∧ (2 : ZMod 4) + 1 = 3
    ∧ (3 : ZMod 4) + 1 = 0 ∧ (0 : ZMod 4) - 1 = 3 ∧ (1 : ZMod 4) - 1 = 0 ∧ (2 : ZMod 4) - 1 = 1
    ∧ (3 : ZMod 4) - 1 = 2 := by decide

private theorem masterRHS_four (p : ZMod 4 → ℝ) :
    masterRHS fourStates.rates p 0 = 144 * p 3 - 106 * p 0 + 21 * p 1
      ∧ masterRHS fourStates.rates p 1 = 36 * p 0 - 47 * p 1 + 28 * p 2
      ∧ masterRHS fourStates.rates p 2 = 26 * p 1 - 60 * p 2 + 70 * p 3
      ∧ masterRHS fourStates.rates p 3 = 32 * p 2 - 214 * p 3 + 70 * p 0 := by
  obtain ⟨a0, a1, a2, a3⟩ := a_four
  obtain ⟨b0, b1, b2, b3⟩ := b_four
  obtain ⟨s0, s1, s2, s3, t0, t1, t2, t3⟩ := succ_four
  simp only [masterRHS_rates, a0, a1, a2, a3, b0, b1, b2, b3, s0, s1, s2, s3, t0, t1, t2, t3]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The stationary distribution of `fourStates`. -/
noncomputable def fourDistribution : ZMod 4 → ℝ := ![66 / 283, 100 / 283, 83 / 283, 34 / 283]

private theorem distribution_four : fourDistribution 0 = 66 / 283 ∧ fourDistribution 1 = 100 / 283
    ∧ fourDistribution 2 = 83 / 283 ∧ fourDistribution 3 = 34 / 283 := ⟨rfl, rfl, rfl, rfl⟩

/-- The stationary distribution is `(66, 100, 83, 34) / 283`. -/
theorem stationary_fourStates : fourStates.stationary = fourDistribution := by
  obtain ⟨v0, v1, v2, v3⟩ := distribution_four
  obtain ⟨h0, h1, h2, h3⟩ := masterRHS_four fourDistribution
  have hsum : ∀ f : ZMod 4 → ℝ, ∑ i, f i = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four
  refine (eq_stationaryDistribution fourStates.isRateMatrix fourStates.isIrreducible
    ⟨forall_four ?_ ?_ ?_ ?_, ?_⟩ (forall_four (h0.trans ?_) (h1.trans ?_) (h2.trans ?_)
      (h3.trans ?_))).symm <;>
  norm_num [hsum, v0, v1, v2, v3]

/-- The stationary current is `276/283`. -/
theorem current_fourStates : fourStates.current = 276 / 283 := by
  rw [← fourStates.stationary_mul_sub 0, stationary_fourStates, succ_four.1, a_four.1, b_four.1,
    distribution_four.1, distribution_four.2.1]
  norm_num

/-- The affinity is smaller than `0.428`. -/
theorem affinity_fourStates_lt : 0 < fourStates.affinity ∧ fourStates.affinity < 428 / 1000 := by
  refine ⟨fourStates.current_pos_iff.1 (by rw [current_fourStates]; norm_num), ?_⟩
  have h1 : (∏ i, fourStates.a i) / ∏ i, fourStates.b i < (1107 / 1000) ^ 4 := by
    have h2 : ∀ f : ZMod 4 → ℝ, ∏ i, f i = f 0 * f 1 * f 2 * f 3 := Fin.prod_univ_four
    rw [h2, h2]
    obtain ⟨a0, a1, a2, a3⟩ := a_four
    obtain ⟨b0, b1, b2, b3⟩ := b_four
    rw [a0, a1, a2, a3, b0, b1, b2, b3]
    norm_num
  rw [fourStates.affinity_eq_log]
  refine (Real.log_lt_log (div_pos (prod_pos fun i _ => fourStates.a_pos i)
    (prod_pos fun i _ => fourStates.b_pos i)) h1).trans_le ?_
  rw [Real.log_pow]
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1107 / 1000 by norm_num)
  push_cast
  linarith

/-- The exponents of the modes are `0`, `-283` and `-72 ± 2i`. -/
theorem exponent_fourStates {mu : ℂ} {x : ZMod 4 → ℂ}
    (h : IsRelaxationMode fourStates.rates mu x) :
    mu = 0 ∨ mu = -283 ∨ mu = -72 + 2 * Complex.I ∨ mu = -72 - 2 * Complex.I := by
  have e1 := fourStates.mode_eq h 0
  have e2 := fourStates.mode_eq h 1
  have e3 := fourStates.mode_eq h 2
  have e0 := fourStates.mode_eq h 3
  obtain ⟨a0, a1, a2, a3⟩ := a_four
  obtain ⟨b0, b1, b2, b3⟩ := b_four
  obtain ⟨s0, s1, s2, s3, -⟩ := succ_four
  simp only [a0, a1, a2, a3, b0, b1, b2, b3, s0, s1, s2, s3] at e0 e1 e2 e3
  push_cast at e0 e1 e2 e3
  -- the characteristic polynomial, from the adjugate matrix
  have hdet : ∀ i, mu * (mu + 283) * ((mu + 72) ^ 2 + 4) * x i = 0 := by
    refine forall_four ?_ ?_ ?_ ?_
    · linear_combination (-mu ^ 3 - 321 * mu ^ 2 - 22750 * mu - 342408) * e0
        + (-21 * mu ^ 2 - 5754 * mu - 342408) * e1 + (-5196 * mu - 342408) * e2
        + (-144 * mu ^ 2 - 15408 * mu - 342408) * e3
    · linear_combination (-36 * mu ^ 2 - 9864 * mu - 518800) * e0
        + (-mu ^ 3 - 380 * mu ^ 2 - 29564 * mu - 518800) * e1
        + (-28 * mu ^ 2 - 8960 * mu - 518800) * e2 + (-7144 * mu - 518800) * e3
    · linear_combination (-5836 * mu - 430604) * e0
        + (-26 * mu ^ 2 - 8320 * mu - 430604) * e1
        + (-mu ^ 3 - 367 * mu ^ 2 - 26888 * mu - 430604) * e2
        + (-70 * mu ^ 2 - 10710 * mu - 430604) * e3
    · linear_combination (-70 * mu ^ 2 - 7490 * mu - 176392) * e0 + (-2302 * mu - 176392) * e1
        + (-32 * mu ^ 2 - 4896 * mu - 176392) * e2
        + (-mu ^ 3 - 213 * mu ^ 2 - 12678 * mu - 176392) * e3
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h.ne_zero
  have h1 := (mul_eq_zero.1 (hdet i)).resolve_right hi
  have h2 : mu * (mu + 283)
      * ((mu - (-72 + 2 * Complex.I)) * (mu - (-72 - 2 * Complex.I))) = 0 := by
    linear_combination h1 - 4 * mu * (mu + 283) * Complex.I_sq
  rcases mul_eq_zero.1 h2 with h3 | h3
  · rcases mul_eq_zero.1 h3 with h4 | h4
    exacts [.inl h4, .inr (.inl (eq_neg_of_add_eq_zero_left h4))]
  · rcases mul_eq_zero.1 h3 with h4 | h4
    exacts [.inr (.inr (.inl (sub_eq_zero.1 h4))), .inr (.inr (.inr (sub_eq_zero.1 h4)))]

/-- The mode with the exponent `-72 + 2i`. -/
def fourMode : ZMod 4 → ℂ := ![⟨-111, 33⟩, ⟨64, 36⟩, ⟨83, -70⟩, ⟨-36, 1⟩]

private theorem mode_four : fourMode 0 = ⟨-111, 33⟩ ∧ fourMode 1 = ⟨64, 36⟩
    ∧ fourMode 2 = ⟨83, -70⟩ ∧ fourMode 3 = ⟨-36, 1⟩ := ⟨rfl, rfl, rfl, rfl⟩

/-- **The slowest mode** of the ring has the exponent `-72 + 2i`. -/
theorem isSlowestMode_fourStates : IsSlowestMode fourStates.rates ⟨-72, 2⟩ fourMode where
  ne_zero h := by
    have := congrArg Complex.im (congrFun h 0)
    rw [mode_four.1] at this
    norm_num at this
  masterRHS_re := by
    obtain ⟨h0, h1, h2, h3⟩ := masterRHS_four fun k => (fourMode k).re
    obtain ⟨v0, v1, v2, v3⟩ := mode_four
    refine forall_four (h0.trans ?_) (h1.trans ?_) (h2.trans ?_) (h3.trans ?_) <;>
    · simp only [v0, v1, v2, v3, Complex.mul_re]
      norm_num
  masterRHS_im := by
    obtain ⟨h0, h1, h2, h3⟩ := masterRHS_four fun k => (fourMode k).im
    obtain ⟨v0, v1, v2, v3⟩ := mode_four
    refine forall_four (h0.trans ?_) (h1.trans ?_) (h2.trans ?_) (h3.trans ?_) <;>
    · simp only [v0, v1, v2, v3, Complex.mul_im]
      norm_num
  exponent_ne_zero h := by
    have := congrArg Complex.im h
    simp at this
  re_le mu x hmu h := by
    rcases exponent_fourStates h with h1 | h1 | h1 | h1
    · exact absurd h1 hmu
    all_goals
      rw [h1]
      norm_num

/-- **The sharp form needs a condition on the mode.** There is a ring of four states whose slowest
mode oscillates, turns once, and decays more slowly than the sharp form
`2N sin² (π/N) J coth (A/2N)` of `SharpCurrentForm.lean` allows for `λ_R ≤ λ_I`. -/
theorem exists_slowestMode_lt_sharp_form : ∃ (S : SingleCycle 4) (lam : ℂ) (v : ZMod 4 → ℂ),
    IsSlowestMode S.rates lam v ∧ lam.im ≠ 0 ∧ |windingNumber v| = 1 ∧
      -lam.re < 2 * 4 * Real.sin (Real.pi / 4) ^ 2
        * (S.current / Real.tanh (S.affinity / (2 * 4))) := by
  have him : (0 : ℝ) < 2 := two_pos
  refine ⟨fourStates, _, _, isSlowestMode_fourStates, him.ne',
    fourStates.abs_windingNumber_eq_one isSlowestMode_fourStates him, ?_⟩
  obtain ⟨h0, h1⟩ := affinity_fourStates_lt
  have h2 : 0 < Real.tanh (fourStates.affinity / (2 * 4)) := by
    rw [← Real.tanh_zero]
    exact strictMono_tanh' (by positivity)
  have h3 : Real.tanh (fourStates.affinity / (2 * 4)) ≤ fourStates.affinity / (2 * 4) :=
    tanh_le_self (by positivity)
  have h4 : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]
    norm_num
  rw [h4, ← mul_div_assoc, lt_div_iff₀ h2, current_fourStates]
  linarith

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle
