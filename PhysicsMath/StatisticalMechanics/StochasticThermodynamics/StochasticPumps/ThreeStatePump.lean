module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.StochasticPumps.NoPumping

/-!
# A pump with three states

Energies and barriers are switched between two sets of values, and the machine carries a mean net
current around its three states. So the no-pumping theorem of `NoPumping.lean` needs both of its
alternative hypotheses: it fails if energies and barriers change.

The states are `0, 1, 2` and all prefactors are `1`.

| stage | duration | energies | barriers `01, 02, 12` |
|---|---|---|---|
| 1 | `log 2 / 4` | `log 2, 0, log 2` | `0, log 2, 0` |
| 2 | `log 2 / 6` | `0, 0, 0` | `-log 2, -log 2, -log 5` |

The rates are constant in each stage and switch at once, so a solution consists of one solution of
the master equation in each stage, joined continuously. In every periodic state the integrated
current from each state to the next one over one period is `1/126`.

## Physical assumptions
Those of `NoPumping.lean`. The protocol is an input.

## Main definitions
- `pumpRatesOne`, `pumpRatesTwo`

## Main results
- `exists_pump_periodic`: the periodic state exists
- `integral_current_pump`: **`1/126` of the probability passes each link in one period**

## References
- S. Rahav, J. Horowitz, C. Jarzynski, *Directed flow in nonadiabatic stochastic pumps*,
  Phys. Rev. Lett. **101**, 140602 (2008)
-/

@[expose] public section

open Set Real

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics

/-- The prefactors of the pump: every pair of different states is linked. -/
def pumpPrefactor : Fin 3 → Fin 3 → ℝ := ![![0, 1, 1], ![1, 0, 1], ![1, 1, 0]]

/-- The rates in the first stage of the pump. -/
noncomputable def pumpRatesOne : Fin 3 → Fin 3 → ℝ :=
  trapBarrierRates pumpPrefactor ![log 2, 0, log 2]
    ![![0, 0, log 2], ![0, 0, 0], ![log 2, 0, 0]]

/-- The rates in the second stage of the pump. -/
noncomputable def pumpRatesTwo : Fin 3 → Fin 3 → ℝ :=
  trapBarrierRates pumpPrefactor ![0, 0, 0]
    ![![0, -log 2, -log 2], ![-log 2, 0, -log 5], ![-log 2, -log 5, 0]]

/-- The rates of the first stage as numbers. -/
theorem pumpRatesOne_eq : pumpRatesOne = ![![0, 2, 1], ![1, 0, 1], ![1, 2, 0]] := by
  have h : exp (log 2) = 2 := exp_log two_pos
  funext i j
  fin_cases i <;> fin_cases j <;> simp [pumpRatesOne, trapBarrierRates, pumpPrefactor, h]

/-- The rates of the second stage as numbers. -/
theorem pumpRatesTwo_eq : pumpRatesTwo = ![![0, 2, 2], ![2, 0, 5], ![2, 5, 0]] := by
  have h : exp (log 2) = 2 := exp_log two_pos
  have h5 : exp (log 5) = 5 := exp_log (by norm_num)
  funext i j
  fin_cases i <;> fin_cases j <;> simp [pumpRatesTwo, trapBarrierRates, pumpPrefactor, h, h5]

/-- The solution of the first stage with the initial distribution `a`. -/
private noncomputable def solOne (a : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  ![1 / 4 + exp (-(4 * t)) * (a 0 - 1 / 4), 1 / 2 + exp (-(4 * t)) * (a 1 - 1 / 2),
    1 / 4 + exp (-(4 * t)) * (a 2 - 1 / 4)]

/-- The solution of the second stage with the initial distribution `b`. -/
private noncomputable def solTwo (b : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  ![1 / 3 + exp (-(6 * t)) * (b 0 - 1 / 3),
    1 / 3 - exp (-(6 * t)) * ((b 0 - 1 / 3) / 2) + exp (-(12 * t)) * ((b 1 - b 2) / 2),
    1 / 3 - exp (-(6 * t)) * ((b 0 - 1 / 3) / 2) - exp (-(12 * t)) * ((b 1 - b 2) / 2)]

private theorem hasDerivAt_decay (l t : ℝ) :
    HasDerivAt (fun u => exp (-(l * u))) (exp (-(l * t)) * -l) t := by
  simpa using ((hasDerivAt_id t).const_mul l).neg.exp

private theorem solves_solOne {a : Fin 3 → ℝ} (ha : ∑ i, a i = 1) (s : Set ℝ) :
    SolvesMasterEquation (fun _ => pumpRatesOne) (solOne a) s := by
  rw [Fin.sum_univ_three] at ha
  have ha2 : a 2 = 1 - a 0 - a 1 := by linarith
  intro t _ i
  refine HasDerivAt.hasDerivWithinAt ?_
  have h := hasDerivAt_decay 4 t
  fin_cases i <;>
  · simp only [solOne, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ((h.mul_const _).const_add _).congr_deriv ?_
    simp [masterRHS, flux, pumpRatesOne_eq, Fin.sum_univ_three, ha2]
    ring

private theorem solves_solTwo {b : Fin 3 → ℝ} (s : Set ℝ) :
    SolvesMasterEquation (fun _ => pumpRatesTwo) (solTwo b) s := by
  intro t _ i
  refine HasDerivAt.hasDerivWithinAt ?_
  have h6 := hasDerivAt_decay 6 t
  have h12 := hasDerivAt_decay 12 t
  fin_cases i <;>
    simp only [solTwo, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · refine ((h6.mul_const _).const_add _).congr_deriv ?_
    simp [masterRHS, flux, pumpRatesTwo_eq, Fin.sum_univ_three]
    ring
  · refine (((h6.mul_const _).const_sub _).add (h12.mul_const _)).congr_deriv ?_
    simp [masterRHS, flux, pumpRatesTwo_eq, Fin.sum_univ_three]
    ring
  · refine (((h6.mul_const _).const_sub _).sub (h12.mul_const _)).congr_deriv ?_
    simp [masterRHS, flux, pumpRatesTwo_eq, Fin.sum_univ_three]
    ring

private theorem solOne_zero (a : Fin 3 → ℝ) : solOne a 0 = a := by
  funext i
  fin_cases i <;> simp [solOne]

private theorem solTwo_zero {b : Fin 3 → ℝ} (hb : ∑ i, b i = 1) : solTwo b 0 = b := by
  rw [Fin.sum_univ_three] at hb
  have hb2 : b 2 = 1 - b 0 - b 1 := by linarith
  funext i
  fin_cases i <;> simp [solTwo, hb2] <;> ring

private theorem exp_one : exp (-(4 * (log 2 / 4))) = 1 / 2 := by
  rw [mul_div_cancel₀ _ four_ne_zero, exp_neg, exp_log two_pos, one_div]

private theorem exp_six : exp (-(6 * (log 2 / 6))) = 1 / 2 := by
  rw [mul_div_cancel₀ _ (by norm_num : (6 : ℝ) ≠ 0), exp_neg, exp_log two_pos, one_div]

private theorem exp_twelve : exp (-(12 * (log 2 / 6))) = 1 / 4 := by
  rw [show (12 : ℝ) * (log 2 / 6) = log 2 + log 2 by ring, exp_neg, exp_add, exp_log two_pos]
  norm_num

/-- The periodic state at the beginning of the first stage. -/
private noncomputable def startOne : Fin 3 → ℝ := ![11 / 36, 23 / 63, 83 / 252]

/-- The periodic state at the beginning of the second stage. -/
private noncomputable def startTwo : Fin 3 → ℝ := ![5 / 18, 109 / 252, 73 / 252]

private theorem solOne_startOne : solOne startOne (log 2 / 4) = startTwo := by
  funext i
  fin_cases i <;> simp [solOne, startOne, startTwo, exp_one] <;> norm_num

private theorem solTwo_startTwo : solTwo startTwo (log 2 / 6) = startOne := by
  funext i
  fin_cases i <;> simp [solTwo, startOne, startTwo, exp_six, exp_twelve] <;> norm_num

private theorem sum_startOne : ∑ i, startOne i = 1 := by
  norm_num [startOne, Fin.sum_univ_three]

private theorem sum_startTwo : ∑ i, startTwo i = 1 := by
  norm_num [startTwo, Fin.sum_univ_three]

/-- **The pump has a periodic state.** -/
theorem exists_pump_periodic :
    ∃ p q : ℝ → Fin 3 → ℝ,
      SolvesMasterEquation (fun _ => pumpRatesOne) p (Icc 0 (log 2 / 4)) ∧
      SolvesMasterEquation (fun _ => pumpRatesTwo) q (Icc 0 (log 2 / 6)) ∧
      q 0 = p (log 2 / 4) ∧ q (log 2 / 6) = p 0 ∧ ∑ i, p 0 i = 1 :=
  ⟨solOne startOne, solTwo startTwo, solves_solOne sum_startOne _, solves_solTwo _,
    by rw [solTwo_zero sum_startTwo, solOne_startOne],
    by rw [solTwo_startTwo, solOne_zero], by rw [solOne_zero, sum_startOne]⟩

private theorem integral_decay {l : ℝ} (hl : l ≠ 0) (T : ℝ) :
    ∫ t in 0..T, exp (-(l * t)) = (1 - exp (-(l * T))) / l := by
  simp only [← neg_mul]
  rw [intervalIntegral.integral_comp_mul_left (f := exp) (neg_ne_zero.2 hl), integral_exp,
    mul_zero, exp_zero, smul_eq_mul]
  field_simp
  ring

/-- **The pump carries a current**: in every periodic state, the probability that passes from each
state to the next one during one period is `1/126`. The mean current is this divided by the period
`log 2 / 4 + log 2 / 6`. -/
theorem integral_current_pump {p q : ℝ → Fin 3 → ℝ}
    (hp : SolvesMasterEquation (fun _ => pumpRatesOne) p (Icc 0 (log 2 / 4)))
    (hq : SolvesMasterEquation (fun _ => pumpRatesTwo) q (Icc 0 (log 2 / 6)))
    (hpq : q 0 = p (log 2 / 4)) (hqp : q (log 2 / 6) = p 0) (h1 : ∑ i, p 0 i = 1) (i : Fin 3) :
    (∫ t in 0..log 2 / 4, current pumpRatesOne (p t) i (i + 1))
      + (∫ t in 0..log 2 / 6, current pumpRatesTwo (q t) i (i + 1)) = 1 / 126 := by
  have hl : (0 : ℝ) ≤ log 2 := log_nonneg one_le_two
  have hτ : (0 : ℝ) ≤ log 2 / 4 := by positivity
  have hσ : (0 : ℝ) ≤ log 2 / 6 := by positivity
  have hP : ∀ t ∈ Icc 0 (log 2 / 4), p t = solOne (p 0) t :=
    eq_of_solves (r := fun _ => pumpRatesOne) (fun _ _ => continuousOn_const) hp
      (solves_solOne h1 _) (solOne_zero _).symm
  have hq1 : ∑ i, q 0 i = 1 := by
    rw [hpq]
    exact (sum_eq_of_solves hp _ (right_mem_Icc.2 hτ)).trans h1
  have hQ : ∀ t ∈ Icc 0 (log 2 / 6), q t = solTwo (q 0) t :=
    eq_of_solves (r := fun _ => pumpRatesTwo) (fun _ _ => continuousOn_const) hq
      (solves_solTwo _) (solTwo_zero hq1).symm
  -- Periodicity fixes the initial state.
  have hb : q 0 = solOne (p 0) (log 2 / 4) := hpq.trans (hP _ (right_mem_Icc.2 hτ))
  have ha : p 0 = solTwo (q 0) (log 2 / 6) := hqp.symm.trans (hQ _ (right_mem_Icc.2 hσ))
  have hb0 := congrFun hb 0
  have hb1 := congrFun hb 1
  have hb2 := congrFun hb 2
  have ha0 := congrFun ha 0
  have ha1 := congrFun ha 1
  have ha2 := congrFun ha 2
  simp only [solOne, solTwo, exp_one, exp_six, exp_twelve, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at hb0 hb1 hb2 ha0 ha1 ha2
  have hp0 : p 0 = startOne := by
    funext j
    fin_cases j <;>
    · simp only [startOne, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith
  have hq0 : q 0 = startTwo := by rw [hb, hp0, solOne_startOne]
  have hI : ∫ t in 0..log 2 / 4, current pumpRatesOne (p t) i (i + 1)
      = ∫ t in 0..log 2 / 4, exp (-(4 * t)) * ![31 / 126, -37 / 126, 3 / 126] i := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hτ] at ht
    simp only [hP t ht, hp0]
    fin_cases i <;>
    · simp [current, flux, pumpRatesOne_eq, solOne, startOne]
      ring
  have hII : ∫ t in 0..log 2 / 6, current pumpRatesTwo (q t) i (i + 1)
      = ∫ t in 0..log 2 / 6, (exp (-(6 * t)) * ![-1 / 6, 0, 1 / 6] i
        + exp (-(12 * t)) * ![-1 / 7, 5 / 7, -1 / 7] i) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hσ] at ht
    simp only [hQ t ht, hq0]
    fin_cases i <;>
    · simp [current, flux, pumpRatesTwo_eq, solTwo, startTwo]
      ring
  have hc : ∀ l c : ℝ, IntervalIntegrable (fun t => exp (-(l * t)) * c) MeasureTheory.volume 0
      (log 2 / 6) := fun l c => (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [hI, hII, intervalIntegral.integral_add (hc _ _) (hc _ _)]
  simp only [intervalIntegral.integral_mul_const, integral_decay four_ne_zero,
    integral_decay (by norm_num : (6 : ℝ) ≠ 0), integral_decay (by norm_num : (12 : ℝ) ≠ 0),
    exp_one, exp_six, exp_twelve]
  fin_cases i <;> simp <;> norm_num

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics
