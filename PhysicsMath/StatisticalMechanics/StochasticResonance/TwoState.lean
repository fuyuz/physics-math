module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import PhysicsMath.Mathematics.SignSums
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.MasterEquation

/-!
# Two states with noise and a weak periodic signal

A system switches at random between two states `x = ±1`, for instance a particle that noise drives
between the two wells of a potential. A weak periodic signal favours the two states in turn
(McNamara and Wiesenfeld). The mean of `x` follows the signal with a delay: it is the response of a
linear system with the relaxation rate `α₀`, the sum of the two rates without the signal.

## Physical assumptions
Those of `StochasticThermodynamics.Postulates`: a Markov jump process with rates that depend on
time. The rates `½ (α₀ ∓ ε cos ωt)` of leaving the states `±1` are inputs that describe the system.
They are the rates to first order in the signal (for Kramers' rates, an expansion of the
exponential in the signal divided by the noise), an approximation; they are rates if `|ε| ≤ α₀`.

## Main definitions
- `signalRates α₀ ε ω`: the rates
- `periodicMean α₀ ε ω`: the periodic mean; `periodicDistribution α₀ ε ω`

## Main results
- `hasDerivWithinAt_meanSignal`: `m' = -α₀ m + ε cos ωt`
- `periodicMean_eq_cos`: the periodic mean is `ε cos (ωt - φ) / √(α₀² + ω²)`, `tan φ = ω / α₀`
- `meanSignal_sub_periodicMean`, `tendsto_meanSignal_sub_periodicMean`: every solution tends to it
- `solvesMasterEquation_periodicDistribution`, `isDistribution_periodicDistribution`: a periodic
  state exists

## References
- B. McNamara, K. Wiesenfeld, *Theory of stochastic resonance*, Phys. Rev. A **39**, 4854 (1989),
  doi 10.1103/PhysRevA.39.4854
- R. Benzi, G. Parisi, A. Sutera, A. Vulpiani, *Stochastic resonance in climatic change*, Tellus
  **34**, 10 (1982), doi 10.3402/tellusa.v34i1.10782
-/

@[expose] public section

open Real Finset Filter Set
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.StochasticResonance

open Mathematics Canonical StochasticThermodynamics

/-- The rates `½ (α₀ - x ε cos ωt)` of leaving the state `x = ±1`. -/
noncomputable def signalRates (α ε ω : ℝ) (t : ℝ) (x _y : ℤˣ) : ℝ :=
  (α - signValue x * (ε * cos (ω * t))) / 2

/-- The mean of `x` in a state with the probabilities `p`. -/
def meanSignal (p : ℤˣ → ℝ) : ℝ := ∑ x, p x * signValue x

/-- The periodic mean `ε (α₀ cos ωt + ω sin ωt) / (α₀² + ω²)`. -/
noncomputable def periodicMean (α ε ω t : ℝ) : ℝ :=
  ε * (α * cos (ω * t) + ω * sin (ω * t)) / (α ^ 2 + ω ^ 2)

/-- The probabilities `(1 ± m(t)) / 2` of the periodic state. -/
noncomputable def periodicDistribution (α ε ω t : ℝ) (x : ℤˣ) : ℝ :=
  (1 + signValue x * periodicMean α ε ω t) / 2

variable {α ε ω : ℝ}

theorem meanSignal_eq (p : ℤˣ → ℝ) : meanSignal p = p 1 - p (-1) := by
  rw [meanSignal, sum_units_int, signValue_one, signValue_neg_one]
  ring

/-- The rates are nonnegative if the signal is weak enough. -/
theorem isRateMatrix_signalRates (h : |ε| ≤ α) (ω t : ℝ) :
    IsRateMatrix (signalRates α ε ω t) := fun x y _ => by
  have h1 : |signValue x * (ε * cos (ω * t))| ≤ α := by
    rw [abs_mul, abs_signValue, one_mul, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans h
  have h2 := (abs_le.1 h1).2
  unfold signalRates
  linarith

private theorem masterRHS_signalRates (p : ℤˣ → ℝ) (t : ℝ) (x : ℤˣ) :
    masterRHS (signalRates α ε ω t) p x
      = signValue x * (-(α * meanSignal p) + ε * cos (ω * t) * (p 1 + p (-1))) / 2 := by
  have h : (-1 : ℤˣ) ≠ 1 := by decide
  rcases Int.units_eq_one_or x with rfl | rfl <;>
    simp only [masterRHS, flux, signalRates, sum_units_int, meanSignal_eq, h, h.symm, ite_true,
      ite_false, signValue_one, signValue_neg_one] <;> ring

/-- **The equation of the mean**, for a solution that starts at any time `t₀` with total
probability `1`: `m' = -α₀ m + ε cos ωt`. -/
theorem hasDerivWithinAt_meanSignal {p : ℝ → ℤˣ → ℝ} {t₀ t : ℝ}
    (hp : SolvesMasterEquation (signalRates α ε ω) p (Ici t₀)) (h1 : ∑ x, p t₀ x = 1)
    (ht : t₀ ≤ t) :
    HasDerivWithinAt (fun u => meanSignal (p u))
      (-(α * meanSignal (p t)) + ε * cos (ω * t)) (Ici t₀) t := by
  have htot : p t 1 + p t (-1) = 1 := by
    have hd : ∀ s ∈ Ici t₀, HasDerivWithinAt (fun u => p u 1 + p u (-1)) 0 (Ici t₀) s :=
      fun s hs => by
        refine ((hp s hs 1).add (hp s hs (-1))).congr_deriv ?_
        rw [masterRHS_signalRates, masterRHS_signalRates, signValue_one, signValue_neg_one]
        ring
    have h := constant_of_has_deriv_right_zero (a := t₀) (b := t)
      (f := fun u => p u 1 + p u (-1))
      (fun s hs => ((hd s hs.1).continuousWithinAt).mono Icc_subset_Ici_self)
      (fun s hs => (hd s hs.1).mono (Ici_subset_Ici.2 hs.1)) t ⟨ht, le_rfl⟩
    rw [h, ← sum_units_int (p t₀), h1]
  have h := (hp t ht 1).sub (hp t ht (-1))
  simp only [meanSignal_eq]
  refine h.congr_deriv ?_
  rw [masterRHS_signalRates, masterRHS_signalRates, htot, signValue_one, signValue_neg_one,
    meanSignal_eq]
  ring

/-- The periodic mean solves the equation of the mean. -/
theorem hasDerivAt_periodicMean (h : α ^ 2 + ω ^ 2 ≠ 0) (t : ℝ) :
    HasDerivAt (periodicMean α ε ω)
      (-(α * periodicMean α ε ω t) + ε * cos (ω * t)) t := by
  have hl : HasDerivAt (fun t => ω * t) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  refine (((hl.cos.const_mul α).add (hl.sin.const_mul ω)).const_mul ε
    |>.div_const (α ^ 2 + ω ^ 2)).congr_deriv ?_
  unfold periodicMean
  field_simp
  ring

/-- **The periodic mean** is the signal, reduced by `1 / √(α₀² + ω²)` and delayed by the phase `φ`
with `tan φ = ω / α₀`. -/
theorem periodicMean_eq_cos (hα : 0 < α) (ε ω t : ℝ) :
    periodicMean α ε ω t = ε * cos (ω * t - arctan (ω / α)) / √(α ^ 2 + ω ^ 2) := by
  have hpos : 0 < α ^ 2 + ω ^ 2 := by positivity
  have hsq : √(1 + (ω / α) ^ 2) = √(α ^ 2 + ω ^ 2) / α := by
    rw [show 1 + (ω / α) ^ 2 = (α ^ 2 + ω ^ 2) / α ^ 2 by field_simp,
      sqrt_div' _ (sq_nonneg α), sqrt_sq hα.le]
  have h0 : √(α ^ 2 + ω ^ 2) ≠ 0 := (sqrt_pos.2 hpos).ne'
  have hc : cos (arctan (ω / α)) = α / √(α ^ 2 + ω ^ 2) := by
    rw [cos_arctan, hsq, one_div, inv_div]
  have hs : sin (arctan (ω / α)) = ω / √(α ^ 2 + ω ^ 2) := by
    rw [sin_arctan, hsq]
    field_simp
  have h2 := sq_sqrt hpos.le
  rw [periodicMean, cos_sub, hc, hs]
  field_simp
  rw [h2]

/-- **Every solution approaches the periodic mean exponentially**. -/
theorem meanSignal_sub_periodicMean (hα : α ^ 2 + ω ^ 2 ≠ 0) {p : ℝ → ℤˣ → ℝ} {t₀ t : ℝ}
    (hp : SolvesMasterEquation (signalRates α ε ω) p (Ici t₀)) (h1 : ∑ x, p t₀ x = 1)
    (ht : t₀ ≤ t) :
    meanSignal (p t) - periodicMean α ε ω t
      = (meanSignal (p t₀) - periodicMean α ε ω t₀) * exp (-(α * (t - t₀))) := by
  set g : ℝ → ℝ := fun s => (meanSignal (p s) - periodicMean α ε ω s) * exp (α * (s - t₀))
    with hg
  have hgd : ∀ s ∈ Ici t₀, HasDerivWithinAt g 0 (Ici t₀) s := fun s hs => by
    have he : HasDerivAt (fun s => exp (α * (s - t₀))) (exp (α * (s - t₀)) * α) s := by
      simpa using (((hasDerivAt_id s).sub_const t₀).const_mul α).exp
    refine (((hasDerivWithinAt_meanSignal hp h1 hs).sub
      (hasDerivAt_periodicMean hα s).hasDerivWithinAt).mul he.hasDerivWithinAt).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  have h := constant_of_has_deriv_right_zero (a := t₀) (b := t) (f := g)
    (fun s hs => ((hgd s hs.1).continuousWithinAt).mono Icc_subset_Ici_self)
    (fun s hs => (hgd s hs.1).mono (Ici_subset_Ici.2 hs.1)) t ⟨ht, le_rfl⟩
  simp only [hg, sub_self, mul_zero, exp_zero, mul_one] at h
  rw [← h, exp_neg, mul_assoc, mul_inv_cancel₀ (exp_pos _).ne', mul_one]

theorem tendsto_meanSignal_sub_periodicMean (hα : 0 < α) {p : ℝ → ℤˣ → ℝ}
    (hp : SolvesMasterEquation (signalRates α ε ω) p (Ici 0)) (h1 : ∑ x, p 0 x = 1) :
    Tendsto (fun t => meanSignal (p t) - periodicMean α ε ω t) atTop (𝓝 0) := by
  have h : Tendsto (fun t => (meanSignal (p 0) - periodicMean α ε ω 0) * exp (-(α * t))) atTop
      (𝓝 ((meanSignal (p 0) - periodicMean α ε ω 0) * 0)) :=
    (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hα)).const_mul _
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [meanSignal_sub_periodicMean (by positivity) hp h1 ht, sub_zero]

theorem sum_periodicDistribution (α ε ω t : ℝ) : ∑ x, periodicDistribution α ε ω t x = 1 := by
  rw [sum_units_int, periodicDistribution, periodicDistribution, signValue_one,
    signValue_neg_one]
  ring

theorem meanSignal_periodicDistribution (α ε ω t : ℝ) :
    meanSignal (periodicDistribution α ε ω t) = periodicMean α ε ω t := by
  rw [meanSignal_eq, periodicDistribution, periodicDistribution, signValue_one,
    signValue_neg_one]
  ring

/-- The periodic mean is at most `1` in absolute value if `|ε| ≤ α₀`. -/
theorem abs_periodicMean_le_one (h : |ε| ≤ α) (ω t : ℝ) :
    |periodicMean α ε ω t| ≤ 1 := by
  rcases ((abs_nonneg ε).trans h).eq_or_lt with hα | hα
  · have hε : ε = 0 := abs_nonpos_iff.1 (h.trans_eq hα.symm)
    simp [periodicMean, hε]
  have hle : α ≤ √(α ^ 2 + ω ^ 2) := by
    conv_lhs => rw [← sqrt_sq hα.le]
    exact sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ω))
  have hpos : 0 < √(α ^ 2 + ω ^ 2) := hα.trans_le hle
  rw [periodicMean_eq_cos hα, abs_div, abs_mul, abs_of_pos hpos, div_le_one hpos]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (h.trans hle)

theorem isDistribution_periodicDistribution (h : |ε| ≤ α) (ω t : ℝ) :
    IsDistribution (periodicDistribution α ε ω t) := by
  refine ⟨fun x => ?_, sum_periodicDistribution α ε ω t⟩
  have h1 : |signValue x * periodicMean α ε ω t| ≤ 1 := by
    rw [abs_mul, abs_signValue, one_mul]
    exact abs_periodicMean_le_one h ω t
  have h2 := (abs_le.1 h1).1
  unfold periodicDistribution
  linarith

/-- **The periodic state** solves the master equation. -/
theorem solvesMasterEquation_periodicDistribution (h : α ^ 2 + ω ^ 2 ≠ 0) (s : Set ℝ) :
    SolvesMasterEquation (signalRates α ε ω) (periodicDistribution α ε ω) s := by
  intro t _ x
  have hd := (((hasDerivAt_periodicMean (ε := ε) h t).const_mul (signValue x)).const_add 1
    ).div_const 2
  refine hd.hasDerivWithinAt.congr_deriv ?_
  have htot : periodicDistribution α ε ω t 1 + periodicDistribution α ε ω t (-1) = 1 := by
    rw [← sum_units_int]
    exact sum_periodicDistribution α ε ω t
  rw [masterRHS_signalRates, htot, meanSignal_periodicDistribution, mul_one]

end PhysicsMath.StatisticalMechanics.StochasticResonance
