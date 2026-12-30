module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import PhysicsMath.StatisticalMechanics.StochasticResonance.TwoState

/-!
# The correlation and the spectrum of the two-state model with a signal

In the periodic state, `⟨x(t) x(t + τ)⟩` follows from the Markov property: the mean at `t + τ`,
given `x(t)`, obeys the equation of the mean. Averaged over the phase `t` of the signal it is a
decaying exponential plus an oscillation. Its Fourier transform `S(Ω) = ∫ e^{-iΩτ} C(τ) dτ` is a
Lorentzian background and two lines at `Ω = ±ω`.

## Physical assumptions
Those of `StochasticResonance/TwoState.lean`.

## Main definitions
- `transitionDistribution α₀ ε ω t a s`: the probabilities at the time `s`, given `x(t) = a`
- `averagedCorrelation α₀ ε ω τ`
- `backgroundSpectrum α₀ ε ω Ω`, `lineWeight α₀ ε ω`: with `S(Ω) = ∫ e^{-iΩτ} C(τ) dτ`, the
  spectrum is `backgroundSpectrum Ω + lineWeight (δ(Ω - ω) + δ(Ω + ω))`

## Main results
- `eq_correlation`: `⟨x(t) x(t + τ)⟩ = (1 - m(t)²) e^{-α₀τ} + m(t) m(t + τ)`
- `integral_period_correlation`: its mean over a period of `t`
- `integral_background_eq_backgroundSpectrum`: the background is the transform of the decaying part
- `tendsto_integral_averagedCorrelation_mul_cos`: the strength of the line
- `lineWeight_div_backgroundSpectrum`: line to background,
  `(π ε² / (4 α₀)) / (1 - ε² / (2 (α₀² + ω²)))`

## Not covered
The `δ` functions themselves as distributions.

## References
- B. McNamara, K. Wiesenfeld, *Theory of stochastic resonance*, Phys. Rev. A **39**, 4854 (1989),
  doi 10.1103/PhysRevA.39.4854
-/

@[expose] public section

open Real Finset Filter Set MeasureTheory intervalIntegral
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.StochasticResonance

open Mathematics StochasticThermodynamics

variable {α ε ω : ℝ}

/-- The probabilities at the time `s` of a system that is in the state `a` at the time `t`. -/
noncomputable def transitionDistribution (α ε ω t : ℝ) (a : ℤˣ) (s : ℝ) (x : ℤˣ) : ℝ :=
  (1 + signValue x * (periodicMean α ε ω s
    + (signValue a - periodicMean α ε ω t) * exp (-(α * (s - t))))) / 2

/-- At the starting time the state is `a`. -/
theorem transitionDistribution_self (t : ℝ) (a : ℤˣ) :
    transitionDistribution α ε ω t a t = Pi.single a 1 := by
  funext x
  simp only [transitionDistribution, sub_self, mul_zero, neg_zero, exp_zero, mul_one,
    add_sub_cancel]
  rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or a with rfl | rfl <;>
    norm_num [show (-1 : ℤˣ) ≠ 1 by decide, show (1 : ℤˣ) ≠ -1 by decide]

/-- The transition probabilities solve the master equation. -/
theorem solvesMasterEquation_transitionDistribution (h : α ^ 2 + ω ^ 2 ≠ 0) (t : ℝ) (a : ℤˣ) :
    SolvesMasterEquation (signalRates α ε ω) (transitionDistribution α ε ω t a) (Ici t) := by
  intro s _ x
  have he : HasDerivAt (fun s => exp (-(α * (s - t)))) (exp (-(α * (s - t))) * -α) s := by
    simpa using (((hasDerivAt_id s).sub_const t).const_mul α).neg.exp
  have hd := ((((hasDerivAt_periodicMean (ε := ε) h s).add (he.const_mul
    (signValue a - periodicMean α ε ω t))).const_mul (signValue x)).const_add 1).div_const 2
  refine hd.hasDerivWithinAt.congr_deriv ?_
  rcases Int.units_eq_one_or x with rfl | rfl <;>
    simp only [masterRHS, flux, signalRates, sum_units_int, transitionDistribution,
      show (-1 : ℤˣ) ≠ 1 by decide, show (1 : ℤˣ) ≠ -1 by decide, ite_true, ite_false,
      signValue_one, signValue_neg_one] <;> ring

/-- **The correlation in the periodic state**, from the Markov property: if `K a` are the
transition probabilities out of the state `a` at the time `t`, then
`∑_a p_a(t) a ⟨x(t + τ)⟩_a = (1 - m(t)²) e^{-α₀τ} + m(t) m(t + τ)`. -/
theorem eq_correlation (h : α ^ 2 + ω ^ 2 ≠ 0) {t τ : ℝ} (hτ : 0 ≤ τ)
    {K : ℤˣ → ℝ → ℤˣ → ℝ}
    (hK : ∀ a, SolvesMasterEquation (signalRates α ε ω) (K a) (Ici t))
    (hK0 : ∀ a, K a t = Pi.single a 1) :
    ∑ a, periodicDistribution α ε ω t a * signValue a * meanSignal (K a (t + τ))
      = (1 - periodicMean α ε ω t ^ 2) * exp (-(α * τ))
        + periodicMean α ε ω t * periodicMean α ε ω (t + τ) := by
  have hmean : ∀ a, meanSignal (K a (t + τ)) = periodicMean α ε ω (t + τ)
      + (signValue a - periodicMean α ε ω t) * exp (-(α * τ)) := fun a => by
    have h1 : ∑ x, K a t x = 1 := by
      rw [hK0, Finset.sum_pi_single', ite_eq_left (Finset.mem_univ a)]
    have h2 := meanSignal_sub_periodicMean h (hK a) h1 (le_add_of_nonneg_right hτ)
    have h3 : meanSignal (K a t) = signValue a := by
      rw [meanSignal, hK0, Finset.sum_eq_single a]
      · rw [Pi.single_eq_same, one_mul]
      · intro b _ hb
        rw [Pi.single_eq_of_ne hb, zero_mul]
      · exact fun ha => absurd (Finset.mem_univ a) ha
    rw [h3, add_sub_cancel_left] at h2
    linarith
  simp only [sum_units_int, hmean, periodicDistribution, signValue_one, signValue_neg_one]
  ring

/-- The correlation averaged over the phase of the signal,
`(1 - ε² / (2 (α₀² + ω²))) e^{-α₀|τ|} + ε² cos ωτ / (2 (α₀² + ω²))`. -/
noncomputable def averagedCorrelation (α ε ω τ : ℝ) : ℝ :=
  (1 - ε ^ 2 / (2 * (α ^ 2 + ω ^ 2))) * exp (-(α * |τ|))
    + ε ^ 2 / (2 * (α ^ 2 + ω ^ 2)) * cos (ω * τ)

private theorem integral_cos_add_period (hω : ω ≠ 0) (c : ℝ) :
    ∫ t in (0 : ℝ)..2 * π / ω, cos (2 * ω * t + c) = 0 := by
  rw [integral_comp_mul_add cos (mul_ne_zero two_ne_zero hω), integral_cos, mul_zero, zero_add,
    show 2 * ω * (2 * π / ω) + c = c + (2 : ℕ) * (2 * π) by push_cast; field_simp; ring,
    sin_add_nat_mul_two_pi, sub_self, smul_zero]

private theorem integral_periodicMean_mul (hα : 0 < α) (hω : ω ≠ 0) (τ : ℝ) :
    ∫ t in (0 : ℝ)..2 * π / ω, periodicMean α ε ω t * periodicMean α ε ω (t + τ)
      = 2 * π / ω * (ε ^ 2 / (2 * (α ^ 2 + ω ^ 2)) * cos (ω * τ)) := by
  set φ := arctan (ω / α) with hφ
  have hpos : 0 < α ^ 2 + ω ^ 2 := by positivity
  have e : ∀ t, periodicMean α ε ω t * periodicMean α ε ω (t + τ)
      = ε ^ 2 / (2 * (α ^ 2 + ω ^ 2)) * (cos (ω * τ) + cos (2 * ω * t + (ω * τ - 2 * φ))) := by
    intro t
    have h := two_mul_cos_mul_cos (ω * (t + τ) - φ) (ω * t - φ)
    rw [show ω * (t + τ) - φ - (ω * t - φ) = ω * τ by ring,
      show ω * (t + τ) - φ + (ω * t - φ) = 2 * ω * t + (ω * τ - 2 * φ) by ring] at h
    rw [periodicMean_eq_cos hα, periodicMean_eq_cos hα, ← hφ, div_mul_div_comm,
      mul_self_sqrt hpos.le, ← h]
    field_simp
  simp only [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_cos_add_period hω,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, add_zero]
  ring

/-- **The mean of the correlation over a period of the signal**: a decaying part and an
oscillation. -/
theorem integral_period_correlation (hα : 0 < α) (hω : ω ≠ 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    (∫ t in (0 : ℝ)..2 * π / ω, ((1 - periodicMean α ε ω t ^ 2) * exp (-(α * τ))
        + periodicMean α ε ω t * periodicMean α ε ω (t + τ))) / (2 * π / ω)
      = averagedCorrelation α ε ω τ := by
  have hc : Continuous (periodicMean α ε ω) := by
    unfold periodicMean
    fun_prop
  have h0 := integral_periodicMean_mul (ε := ε) hα hω 0
  simp only [add_zero, mul_zero, cos_zero, mul_one, ← sq] at h0
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, h0, integral_periodicMean_mul hα hω, averagedCorrelation,
    abs_of_nonneg hτ, smul_eq_mul, sub_zero, mul_one]
  have : 2 * π / ω ≠ 0 := div_ne_zero (by positivity) hω
  field_simp

/-- The Lorentzian background of the spectrum. -/
noncomputable def backgroundSpectrum (α ε ω Ω : ℝ) : ℝ :=
  (1 - ε ^ 2 / (2 * (α ^ 2 + ω ^ 2))) * (2 * α / (α ^ 2 + Ω ^ 2))

/-- The weight of each of the two lines of the spectrum at `±ω`. -/
noncomputable def lineWeight (α ε ω : ℝ) : ℝ := π * ε ^ 2 / (2 * (α ^ 2 + ω ^ 2))

/-- The Fourier transform of `e^{-α|τ|}`. -/
private theorem integral_exp_neg_mul_abs_mul_cos (hα : 0 < α) (Ω : ℝ) :
    ∫ τ : ℝ, exp (-(α * |τ|)) * cos (Ω * τ) = 2 * α / (α ^ 2 + Ω ^ 2) := by
  have h : ∀ τ : ℝ, exp (-(α * |τ|)) * cos (Ω * τ)
      = (fun u => exp (-(α * u)) * cos (Ω * u)) |τ| := fun τ => by
    rcases abs_choice τ with h | h <;> simp only [h, mul_neg, cos_neg]
  simp only [h]
  rw [integral_comp_abs (f := fun u => exp (-(α * u)) * cos (Ω * u))]
  set z : ℂ := -α + Ω * Complex.I with hz
  have hzre : z.re < 0 := by simpa [hz] using hα
  have hre : ∀ u : ℝ, exp (-(α * u)) * cos (Ω * u) = (Complex.exp (z * u)).re := fun u => by
    rw [Complex.exp_re]
    simp [hz]
  simp only [hre]
  have hint := integrableOn_exp_mul_complex_Ioi hzre 0
  have := integral_re (μ := volume.restrict (Ioi (0 : ℝ))) hint
  simp only [RCLike.re_to_complex] at this
  rw [this, integral_exp_mul_complex_Ioi hzre, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [neg_div, Complex.neg_re, one_div, Complex.inv_re, Complex.normSq_apply]
  simp only [hz, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.add_im, Complex.neg_im, neg_zero, Complex.mul_im, zero_add, neg_mul_neg]
  ring

/-- The background is the Fourier transform of the decaying part of the correlation. -/
theorem integral_background_eq_backgroundSpectrum (hα : 0 < α) (ε ω Ω : ℝ) :
    ∫ τ : ℝ, (1 - ε ^ 2 / (2 * (α ^ 2 + ω ^ 2))) * exp (-(α * |τ|)) * cos (Ω * τ)
      = backgroundSpectrum α ε ω Ω := by
  simp only [mul_assoc]
  rw [MeasureTheory.integral_const_mul, integral_exp_neg_mul_abs_mul_cos hα, backgroundSpectrum]

/-- **The strength of the line**: the mean of `C(τ) cos ωτ` over a long time is
`lineWeight / (2π)`, as for a line of this weight at `ω` and one at `-ω`. -/
theorem tendsto_integral_averagedCorrelation_mul_cos (hα : 0 < α) (hω : ω ≠ 0) (ε : ℝ) :
    Tendsto (fun T => (∫ τ in (0 : ℝ)..T, averagedCorrelation α ε ω τ * cos (ω * τ)) / T) atTop
      (𝓝 (lineWeight α ε ω / (2 * π))) := by
  set a := 1 - ε ^ 2 / (2 * (α ^ 2 + ω ^ 2)) with ha
  set b := ε ^ 2 / (2 * (α ^ 2 + ω ^ 2)) with hb
  have hlim : lineWeight α ε ω / (2 * π) = 0 + b / 2 := by
    rw [lineWeight, hb]
    have := pi_ne_zero
    field_simp
    ring
  rw [hlim]
  have hcont : Continuous fun τ => a * exp (-(α * |τ|)) * cos (ω * τ) := by fun_prop
  have hsplit : ∀ T, ∫ τ in (0 : ℝ)..T, averagedCorrelation α ε ω τ * cos (ω * τ)
      = (∫ τ in (0 : ℝ)..T, a * exp (-(α * |τ|)) * cos (ω * τ))
        + b * ∫ τ in (0 : ℝ)..T, cos (ω * τ) ^ 2 := fun T => by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (hcont.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [averagedCorrelation, ← ha, ← hb]
    ring
  have hcos : ∀ T, ∫ τ in (0 : ℝ)..T, cos (ω * τ) ^ 2
      = T / 2 + sin (ω * T) * cos (ω * T) / (2 * ω) := fun T => by
    rw [integral_comp_mul_left (fun x => cos x ^ 2) hω, integral_cos_sq, mul_zero, sin_zero,
      cos_zero, smul_eq_mul]
    field_simp
    ring
  have h1 : Tendsto (fun T => (∫ τ in (0 : ℝ)..T, a * exp (-(α * |τ|)) * cos (ω * τ)) / T)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun T => |a| / α / T) ?_
      (tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [norm_div, norm_of_nonneg hT.le]
    refine div_le_div_of_nonneg_right ?_ hT.le
    have hbound : ∫ τ in (0 : ℝ)..T, exp (-(α * τ)) ≤ 1 / α := by
      rw [show (fun τ => exp (-(α * τ))) = fun τ => exp ((-α) * τ) by
          funext τ; rw [neg_mul],
        integral_comp_mul_left exp (neg_ne_zero.2 hα.ne'), integral_exp, mul_zero, exp_zero,
        smul_eq_mul, inv_neg, neg_mul, ← mul_neg, neg_sub, one_div]
      exact mul_le_of_le_one_right (inv_nonneg.2 hα.le) (sub_le_self _ (exp_pos _).le)
    refine (norm_integral_le_of_norm_le (g := fun τ => |a| * exp (-(α * τ))) hT.le
      (Eventually.of_forall fun τ hτ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)).trans ?_
    · rw [norm_mul, norm_mul, norm_of_nonneg (exp_pos _).le, abs_of_pos hτ.1, norm_eq_abs]
      exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
    · rw [intervalIntegral.integral_const_mul, div_eq_mul_one_div |a|]
      exact mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
  have h2 : Tendsto (fun T => b / 2 + b * (sin (ω * T) * cos (ω * T) / (2 * ω)) / T) atTop
      (𝓝 (b / 2 + 0)) := by
    refine tendsto_const_nhds.add (squeeze_zero_norm' (a := fun T => |b| / |2 * ω| / T) ?_
      (tendsto_const_nhds.div_atTop tendsto_id))
    filter_upwards [eventually_gt_atTop 0] with T hT
    have e : ‖b * (sin (ω * T) * cos (ω * T) / (2 * ω)) / T‖
        = |b| * |sin (ω * T) * cos (ω * T)| / |2 * ω| / T := by
      simp only [norm_eq_abs, abs_div, abs_mul, abs_of_pos hT]
      ring
    rw [e]
    refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg _) ?_) (abs_nonneg _)) hT.le
    rw [abs_mul]
    exact (mul_le_mul (abs_sin_le_one _) (abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  rw [add_zero] at h2
  refine (h1.add h2).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [hsplit, hcos]
  field_simp

/-- **Line to background** at the frequency of the signal. -/
theorem lineWeight_div_backgroundSpectrum (hα : 0 < α) (h : |ε| ≤ α) (ω : ℝ) :
    lineWeight α ε ω / backgroundSpectrum α ε ω ω
      = π * ε ^ 2 / (4 * α) / (1 - ε ^ 2 / (2 * (α ^ 2 + ω ^ 2))) := by
  have hpos : 0 < α ^ 2 + ω ^ 2 := by positivity
  have he : ε ^ 2 ≤ α ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have h1 : 0 < 1 - ε ^ 2 / (2 * (α ^ 2 + ω ^ 2)) := by
    rw [sub_pos, div_lt_one (by positivity)]
    nlinarith [sq_nonneg ω, pow_pos hα 2]
  rw [lineWeight, backgroundSpectrum]
  field_simp
  ring

end PhysicsMath.StatisticalMechanics.StochasticResonance
