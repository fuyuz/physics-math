module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.StatisticalMechanics.FiniteTimeEngines.Tradeoff

/-!
# The trade-off between power and efficiency for cycles

The rates and heats of the engine of `Tradeoff` depend on the time, and the distribution returns to
itself after the period `τ`, `p 0 = p τ`. The bath temperatures are constant. With the heats
`Q_h`, `Q_c` of a period, the work `W = Q_h + Q_c`, the efficiency `η = W/Q_h` and
`B = ∫₀^τ Θ(t) dt`,

`W ≤ β_c B η (η_C - η)`,

so the mean power `W/τ` is at most `β_c (B/τ) η (η_C - η)`.

## Physical assumptions
Those of `Tradeoff`; rates and heats that are continuous in time. A bath that does not act at
some time has the rates zero there.

Not covered: rates that jump in time, so a bath cannot be switched on suddenly; the existence of a
periodic solution.

## Main results
- `integral_entropyProduction_eq_heats`: `∫σ = -β_h Q_h - β_c Q_c`
- `work_le_tradeoff_cycle`

## References
- N. Shiraishi, K. Saito, H. Tasaki, *Universal Trade-Off Relation between Power and Efficiency
  for Heat Engines*, Phys. Rev. Lett. **117**, 190601 (2016)
-/

@[expose] public section

open Real Finset MeasureTheory Set intervalIntegral

namespace PhysicsMath.StatisticalMechanics.FiniteTimeEngines

open StochasticThermodynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {rh rc qh qc : ℝ → ι → ι → ℝ} {p : ℝ → ι → ℝ} {βh βc τ : ℝ}

/-- The data of a **cycle** of an engine with two baths: baths at all times, continuous rates and
heats, and a positive solution of the master equation that returns to its start. -/
structure IsEngineCycle (βh βc τ : ℝ) (qh rh qc rc : ℝ → ι → ι → ℝ) (p : ℝ → ι → ℝ) : Prop where
  /-- The period is not negative. -/
  period : 0 ≤ τ
  /-- The hot bath. -/
  hot : ∀ t ∈ Icc 0 τ, IsBath βh (qh t) (rh t)
  /-- The cold bath. -/
  cold : ∀ t ∈ Icc 0 τ, IsBath βc (qc t) (rc t)
  /-- The rates and heats are continuous in time. -/
  continuous : ∀ i j, ContinuousOn (fun t => rh t i j) (Icc 0 τ)
    ∧ ContinuousOn (fun t => rc t i j) (Icc 0 τ)
    ∧ ContinuousOn (fun t => qh t i j) (Icc 0 τ) ∧ ContinuousOn (fun t => qc t i j) (Icc 0 τ)
  /-- The distribution solves the master equation of the total rates. -/
  master : SolvesMasterEquation (fun t => rh t + rc t) p (Icc 0 τ)
  /-- The distribution is positive. -/
  positive : ∀ t ∈ Icc 0 τ, ∀ i, 0 < p t i
  /-- The distribution returns to its start. -/
  periodic : p τ = p 0

variable (h : IsEngineCycle βh βc τ qh rh qc rc p)
include h

private theorem continuousOn_p (i : ι) : ContinuousOn (fun t => p t i) (Icc 0 τ) := fun t ht =>
  (h.master t ht i).continuousWithinAt

private theorem continuousOn_flux {r : ℝ → ι → ι → ℝ}
    (hr : ∀ i j, ContinuousOn (fun t => r t i j) (Icc 0 τ)) (i j : ι) :
    ContinuousOn (fun t => flux (r t) (p t) i j) (Icc 0 τ) := by
  unfold flux
  split_ifs
  exacts [continuousOn_const, (continuousOn_p h i).mul (hr i j)]

private theorem continuousOn_bathHeat {q r : ℝ → ι → ι → ℝ}
    (hr : ∀ i j, ContinuousOn (fun t => r t i j) (Icc 0 τ))
    (hq : ∀ i j, ContinuousOn (fun t => q t i j) (Icc 0 τ)) :
    ContinuousOn (fun t => bathHeat (q t) (r t) (p t)) (Icc 0 τ) :=
  (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    ((continuousOn_flux h hr i j).sub (continuousOn_flux h hr j i)).mul (hq i j)).div_const 2

private theorem continuousOn_tradeoffCoefficient {q r : ℝ → ι → ι → ℝ}
    (hr : ∀ i j, ContinuousOn (fun t => r t i j) (Icc 0 τ))
    (hq : ∀ i j, ContinuousOn (fun t => q t i j) (Icc 0 τ)) :
    ContinuousOn (fun t => tradeoffCoefficient (q t) (r t) (p t)) (Icc 0 τ) :=
  (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    ((hq i j).pow 2).mul
      ((continuousOn_flux h hr i j).add (continuousOn_flux h hr j i))).div_const 4

/-- The rate of change of the entropy of the system, `-∑ ṗ log p`. -/
private noncomputable def entropyRate (rh rc : ℝ → ι → ι → ℝ) (p : ℝ → ι → ℝ) (t : ℝ) : ℝ :=
  -∑ i, masterRHS (rh t + rc t) (p t) i * log (p t i)

private theorem continuousOn_entropyRate : ContinuousOn (entropyRate rh rc p) (Icc 0 τ) := by
  refine (continuousOn_finsetSum _ fun i _ => ContinuousOn.mul ?_
    ((continuousOn_p h i).log fun t ht => (h.positive t ht i).ne')).neg
  have hr : ∀ i j, ContinuousOn (fun t => (rh t + rc t) i j) (Icc 0 τ) := fun i j =>
    (h.continuous i j).1.add (h.continuous i j).2.1
  exact continuousOn_finsetSum _ fun j _ =>
    (continuousOn_flux h hr j i).sub (continuousOn_flux h hr i j)

/-- The entropy of the system does not change over a period. -/
private theorem integral_entropyRate : ∫ t in (0 : ℝ)..τ, entropyRate rh rc p t = 0 := by
  set S : ℝ → ℝ := fun t => ∑ i, negMulLog (p t i) with hS
  have deriv : ∀ t ∈ Ioo 0 τ, HasDerivAt S (entropyRate rh rc p t) t := by
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have d := HasDerivAt.fun_sum (u := univ) fun i _ =>
      (hasDerivAt_negMulLog (h.positive t ht' i).ne').comp t
        ((h.master t ht' i).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    refine d.congr_deriv ?_
    have total : ∑ i, masterRHS (rh t + rc t) (p t) i = 0 := by
      simp only [masterRHS, sum_sub_distrib]
      rw [sum_comm, sub_self]
    simp only [entropyRate, sub_mul, neg_mul, sum_sub_distrib, sum_neg_distrib, one_mul, total,
      sub_zero]
    exact congrArg Neg.neg (sum_congr rfl fun i _ => mul_comm _ _)
  have cont : ContinuousOn S (Icc 0 τ) :=
    continuousOn_finsetSum _ fun i _ => continuous_negMulLog.comp_continuousOn
      (continuousOn_p h i)
  have int : IntervalIntegrable (entropyRate rh rc p) volume 0 τ :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le h.period]
      exact continuousOn_entropyRate h)
  rw [integral_eq_sub_of_hasDerivAt_of_le h.period cont deriv int]
  simp only [hS, h.periodic, sub_self]

private theorem entropyProduction_eq_rate {t : ℝ} (ht : t ∈ Icc 0 τ) :
    entropyProductionRate (rh t) (p t) + entropyProductionRate (rc t) (p t)
      = entropyRate rh rc p t - βh * bathHeat (qh t) (rh t) (p t)
        - βc * bathHeat (qc t) (rc t) (p t) := by
  have e : entropyRate rh rc p t = -∑ i, masterRHS (rh t) (p t) i * log (p t i)
      + -∑ i, masterRHS (rc t) (p t) i * log (p t i) := by
    simp only [entropyRate, masterRHS_add, add_mul, sum_add_distrib, neg_add]
  rw [entropyProductionRate_bath (h.hot t ht) (h.positive t ht),
    entropyProductionRate_bath (h.cold t ht) (h.positive t ht), e]
  ring

private theorem intervalIntegrable_of_cycle {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 τ)) :
    IntervalIntegrable f volume 0 τ :=
  ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le h.period])

/-- **The entropy produced in a period** is minus the entropy that the baths lose,
`∫σ = -β_h Q_h - β_c Q_c`. -/
theorem integral_entropyProduction_eq_heats :
    ∫ t in (0 : ℝ)..τ, (entropyProductionRate (rh t) (p t) + entropyProductionRate (rc t) (p t))
      = -(βh * ∫ t in (0 : ℝ)..τ, bathHeat (qh t) (rh t) (p t))
        - βc * ∫ t in (0 : ℝ)..τ, bathHeat (qc t) (rc t) (p t) := by
  have i0 := intervalIntegrable_of_cycle h (continuousOn_entropyRate h)
  have ih := (intervalIntegrable_of_cycle h (continuousOn_bathHeat h
    (fun i j => (h.continuous i j).1) fun i j => (h.continuous i j).2.2.1)).const_mul βh
  have ic := (intervalIntegrable_of_cycle h (continuousOn_bathHeat h
    (fun i j => (h.continuous i j).2.1) fun i j => (h.continuous i j).2.2.2)).const_mul βc
  rw [integral_congr (g := fun t => entropyRate rh rc p t - βh * bathHeat (qh t) (rh t) (p t)
      - βc * bathHeat (qc t) (rc t) (p t)) fun t ht => ?_,
    intervalIntegral.integral_sub (i0.sub ih) ic, intervalIntegral.integral_sub i0 ih,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_entropyRate h, zero_sub]
  rw [uIcc_of_le h.period] at ht
  exact entropyProduction_eq_rate h ht

/-- **The trade-off for a cycle**: the work of a period is at most `β_c B η (η_C - η)` with
`η = W/Q_h` and `B = ∫Θ`, the coefficient of the hot bath integrated over the period. -/
theorem work_le_tradeoff_cycle (hβ : 0 < βc) {Qh Qc : ℝ}
    (hQh : Qh = ∫ t in (0 : ℝ)..τ, bathHeat (qh t) (rh t) (p t))
    (hQc : Qc = ∫ t in (0 : ℝ)..τ, bathHeat (qc t) (rc t) (p t)) (hQ : 0 < Qh)
    (hW : 0 ≤ Qh + Qc) :
    Qh + Qc ≤ βc * (∫ t in (0 : ℝ)..τ, tradeoffCoefficient (qh t) (rh t) (p t))
      * ((Qh + Qc) / Qh) * (1 - βh / βc - (Qh + Qc) / Qh) := by
  set B := ∫ t in (0 : ℝ)..τ, tradeoffCoefficient (qh t) (rh t) (p t) with hB
  set S := ∫ t in (0 : ℝ)..τ,
    (entropyProductionRate (rh t) (p t) + entropyProductionRate (rc t) (p t)) with hS
  set η := (Qh + Qc) / Qh with hη
  have cJ := continuousOn_bathHeat h (fun i j => (h.continuous i j).1)
    fun i j => (h.continuous i j).2.2.1
  have cΘ := continuousOn_tradeoffCoefficient h (fun i j => (h.continuous i j).1)
    fun i j => (h.continuous i j).2.2.1
  have iJ := intervalIntegrable_of_cycle h cJ
  have iΘ := intervalIntegrable_of_cycle h cΘ
  have iσ : IntervalIntegrable (fun t => entropyProductionRate (rh t) (p t)
      + entropyProductionRate (rc t) (p t)) volume 0 τ := by
    have i0 := intervalIntegrable_of_cycle h (continuousOn_entropyRate h)
    have ih := iJ.const_mul βh
    have ic := (intervalIntegrable_of_cycle h (continuousOn_bathHeat h
      (fun i j => (h.continuous i j).2.1) fun i j => (h.continuous i j).2.2.2)).const_mul βc
    refine ((i0.sub ih).sub ic).congr fun t ht => ?_
    rw [uIoc_of_le h.period] at ht
    exact (entropyProduction_eq_rate h (Ioc_subset_Icc_self ht)).symm
  have nn : ∀ t ∈ Icc 0 τ, 0 ≤ tradeoffCoefficient (qh t) (rh t) (p t) := fun t ht =>
    tradeoffCoefficient_nonneg (h.hot t ht).rates fun i => (h.positive t ht i).le
  -- Cauchy and Schwarz: the quadratic form `l² Σ - 2 l Q_h + B` is not negative
  have quad : ∀ l : ℝ, 0 ≤ S * (l * l) + (-2 * Qh) * l + B := by
    intro l
    have i1 := iσ.mul_const (l * l)
    have i2 := iJ.const_mul (-2 * l)
    have e : S * (l * l) + (-2 * Qh) * l + B = ∫ t in (0 : ℝ)..τ,
        ((entropyProductionRate (rh t) (p t) + entropyProductionRate (rc t) (p t)) * (l * l)
          + -2 * l * bathHeat (qh t) (rh t) (p t)
          + tradeoffCoefficient (qh t) (rh t) (p t)) := by
      rw [intervalIntegral.integral_add (i1.add i2) iΘ, intervalIntegral.integral_add i1 i2,
        intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, ← hS, ← hQh,
        ← hB]
      ring
    rw [e]
    refine integral_nonneg h.period fun t ht => ?_
    set J := bathHeat (qh t) (rh t) (p t) with hJ
    set Θ := tradeoffCoefficient (qh t) (rh t) (p t) with hΘ
    set s := entropyProductionRate (rh t) (p t) + entropyProductionRate (rc t) (p t) with hs
    have sh := entropyProductionRate_nonneg (h.hot t ht).rates (h.hot t ht).reversible
      (h.positive t ht)
    have sc := entropyProductionRate_nonneg (h.cold t ht).rates (h.cold t ht).reversible
      (h.positive t ht)
    have Θ0 : 0 ≤ Θ := nn t ht
    have s0 : 0 ≤ s := add_nonneg sh sc
    have le : J ^ 2 ≤ Θ * s :=
      (sq_bathHeat_le (h.hot t ht).rates (h.hot t ht).reversible (h.positive t ht) _).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right sc) Θ0)
    have am : |2 * l * J| ≤ s * (l * l) + Θ := by
      refine abs_le_of_sq_le_sq ?_ (add_nonneg (mul_nonneg s0 (mul_self_nonneg l)) Θ0)
      nlinarith [sq_nonneg (s * (l * l) - Θ), mul_le_mul_of_nonneg_left le (mul_self_nonneg l)]
    linarith [le_abs_self (2 * l * J)]
  have cs : Qh ^ 2 ≤ S * B := by
    have d := discrim_le_zero quad
    rw [discrim] at d
    linear_combination d / 4
  have σ : S = βc * Qh * (1 - βh / βc - η) := by
    rw [hS, integral_entropyProduction_eq_heats h, ← hQh, ← hQc, hη]
    have h1 := hβ.ne'
    have h2 := hQ.ne'
    field_simp
    ring
  rw [σ] at cs
  have h2 : Qh ≤ βc * B * (1 - βh / βc - η) := by
    refine le_of_mul_le_mul_right ?_ hQ
    linear_combination cs
  have h3 := mul_le_mul_of_nonneg_left h2 (div_nonneg hW hQ.le)
  rw [← hη, show η * Qh = Qh + Qc from div_mul_cancel₀ _ hQ.ne'] at h3
  linear_combination h3

end PhysicsMath.StatisticalMechanics.FiniteTimeEngines
