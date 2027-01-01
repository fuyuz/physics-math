module

public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.ThreeOrAllStates
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle.RingLimit
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle.TwoPointBound

/-!
# The price of a clock for every drive: a diffusion on a circle

For a diffusion on a circle with an arbitrary periodic drift and diffusion coefficient, let `J` be
the stationary current, `A = ∫ f/T` the affinity, `σ = J A` the entropy production, and
`-λ_R ± i λ_I` the exponent of an arbitrary oscillating mode, `λ_I ≠ 0`. Then

* **`λ_R ≥ min (9/2 · J coth (A/6), 4π² J/A)`**, whatever the drive is,
* **`σ ≥ (2πJ)² / λ_R`** if `4π² tanh (|A|/6) ≤ 9/2 |A|`, for example if `|A| ≥ 15/2`,

however fast the mode decays and however often it turns. For weak driving the first number of the
minimum tends to `27 J/A`, the bound of `UnconditionalBound.lean`; for strong driving the second one
is smaller, and it is attained by constant coefficients. So for every affinity with
`4π² tanh (A/6) ≤ 9/2 A` the smallest decay rate of an oscillating mode is exactly `4π² J/A`.

The diffusion is a limit of rings with the same current and the same affinity (`RingLimit.lean`),
and for the rings the bound is in `CoherentOscillations/ThreeOrAllStates.lean`. The bounds were not
found in the literature in a search in January 2027.

The first number is the best possible one for a smaller affinity: for every `A > 0` there are
diffusions with the affinity `A` for which `λ_R A/J` is as close as desired to `9/2 · A coth (A/6)`
(`NearTriangle.lean`).

## Physical assumptions
Those of `Basic.lean`: the Fokker–Planck equation with continuous periodic coefficients.

## Main results
- `IsDiffusionMode.min_three_infinity_le`: **`min (9/2 · J coth (A/6), 4π² J/A) ≤ λ_R`**
- `IsDiffusionMode.sq_current_div_le_entropyProduction_of_tanh`,
  `IsDiffusionMode.sq_current_div_le_entropyProduction_of_affinity`: **`(2πJ)² / λ_R ≤ σ`** for
  strong driving
- `isLeast_decayRate`: **for strong driving the smallest decay rate is `4π² J/A`**

## References
- A. Kolchinsky, *Elementary derivation of the dissipation-coherence bound for stochastic
  oscillators*, Phys. Rev. E **114**, L012104 (2026)
- L. Oberreiter, U. Seifert, A. C. Barato, *Universal minimal cost of coherent biochemical
  oscillations*, Phys. Rev. E **106**, 014106 (2022)
-/

@[expose] public section

open Real

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle

open ActiveMatter CoherentOscillations CoherentOscillations.SingleCycle Mathematics

/-- The bound for the equation of the amplitude, with a positive current. -/
private theorem min_le_of_isPeriodicMode {ℓ J : ℝ} {k m : ℝ → ℝ} {lam : ℂ} {u v : ℝ → ℂ}
    (h : IsPeriodicMode ℓ (-J) k m lam u v) (him : lam.im ≠ 0) (h1 : ∫ x in 0..ℓ, m x = 1)
    (hJ : 0 < J) : min (9 / 2 * (J / tanh (J * (∫ x in 0..ℓ, k x) / 6)))
      (4 * π ^ 2 * (J / (J * ∫ x in 0..ℓ, k x))) ≤ -lam.re := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hr : 0 < min ε (|lam.im| / 2) := lt_min hε (half_pos (abs_pos.2 him))
  obtain ⟨N, _, hN, z, w, hz, hw⟩ := (eventually_exists_mode_ringOfCells h hJ hr).exists
  have hre := (Complex.abs_re_le_norm _).trans (hz.trans (min_le_left _ _))
  have hzim : z.im ≠ 0 := fun h0 => by
    have h2 := (Complex.abs_im_le_norm _).trans (hz.trans (min_le_right _ _))
    rw [Complex.sub_im, h0, zero_sub, abs_neg] at h2
    linarith [abs_pos.2 him]
  have h3 := SingleCycle.min_three_infinity_le _ hw hzim
  rw [current_ringOfCells _ _ _ _ _ _ _ h1, affinity_ringOfCells _ _ _ _ _ _ _ h1] at h3
  rw [Complex.sub_re] at hre
  linarith [(abs_le.1 hre).1]

variable {f T P : ℝ → ℝ} {ℓ J : ℝ} {lam : ℂ} {q c : ℝ → ℂ}

namespace IsDiffusionMode

/-- **The price of a clock for every drive**: for every oscillating mode of a diffusion on a circle
`λ_R` is at least the smaller one of `9/2 · J coth (A/6)` and `4π² J/A`. -/
theorem min_three_infinity_le (hq : IsDiffusionMode f T ℓ lam q c)
    (h : IsRatchetLandscape f T ℓ) (hP : IsStationaryRatchet f T ℓ P J)
    (h1 : ∫ x in 0..ℓ, P x = 1) (him : lam.im ≠ 0) :
    min (9 / 2 * (J / tanh (affinity f T ℓ / 6))) (4 * π ^ 2 * (J / affinity f T ℓ))
      ≤ -lam.re := by
  have hJ := hq.current_ne_zero h hP h1 him
  have h2 := hq.isPeriodicMode h hP h1
  rw [affinity_eq h hP h1 hJ]
  rcases hJ.lt_or_gt with hJ | hJ
  · have h3 := min_le_of_isPeriodicMode h2.reflect him
      ((integral_period_comp_neg hP.periodic).trans h1) (neg_pos.2 hJ)
    rwa [integral_period_comp_neg h2.periodic_speed, neg_mul, neg_div (6 : ℝ), tanh_neg,
      neg_div_neg_eq, neg_div_neg_eq] at h3
  · exact min_le_of_isPeriodicMode h2 him h1 hJ

/-- **The entropy production of a clock**: if the affinity is so large that
`4π² tanh (|A|/6) ≤ 9/2 |A|`, then `σ ≥ (2πJ)² / λ_R` for every oscillating mode of a diffusion on a
circle. -/
theorem sq_current_div_le_entropyProduction_of_tanh (hq : IsDiffusionMode f T ℓ lam q c)
    (h : IsRatchetLandscape f T ℓ) (hP : IsStationaryRatchet f T ℓ P J)
    (h1 : ∫ x in 0..ℓ, P x = 1) (him : lam.im ≠ 0)
    (hA : 4 * π ^ 2 * tanh (|affinity f T ℓ| / 6) ≤ 9 / 2 * |affinity f T ℓ|) :
    (2 * π * J) ^ 2 / -lam.re ≤ entropyProduction T P J ℓ := by
  have hJ := hq.current_ne_zero h hP h1 him
  have hk := (hq.isPeriodicMode h hP h1).integral_speed_pos
  have h2 := hq.min_three_infinity_le h hP h1 him
  have hJA : 0 < J * affinity f T ℓ := by
    rw [affinity_eq h hP h1 hJ, ← mul_assoc, ← sq]
    positivity
  rw [div_le_iff₀ (neg_pos.2 (hq.re_neg h fun h0 => him (by simp [h0]))),
    entropyProduction_eq_mul_affinity h hP h1]
  set A := affinity f T ℓ
  have hA0 : 0 < |A| := abs_pos.2 fun h0 => by simp [h0] at hJA
  have h3 : min (9 / 2 * (|J| / tanh (|A| / 6))) (4 * π ^ 2 * (|J| / |A|)) ≤ -lam.re := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hJA with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rwa [abs_of_pos h3, abs_of_pos h4]
    · rwa [abs_of_neg h3, abs_of_neg h4, neg_div (6 : ℝ), tanh_neg, neg_div_neg_eq, neg_div_neg_eq]
  rw [min_three_infinity_eq (abs_nonneg _) hA0 hA, ← mul_div_assoc, div_le_iff₀ hA0] at h3
  rw [← abs_of_pos hJA, abs_mul, mul_pow, ← sq_abs J]
  linarith [mul_le_mul_of_nonneg_right h3 (abs_nonneg J)]

/-- **The entropy production of a strongly driven clock**: `σ ≥ (2πJ)² / λ_R` for every oscillating
mode of a diffusion on a circle with `|A| ≥ 15/2`, also if the mode decays faster than it
oscillates. -/
theorem sq_current_div_le_entropyProduction_of_affinity (hq : IsDiffusionMode f T ℓ lam q c)
    (h : IsRatchetLandscape f T ℓ) (hP : IsStationaryRatchet f T ℓ P J)
    (h1 : ∫ x in 0..ℓ, P x = 1) (him : lam.im ≠ 0) (hA : 15 / 2 ≤ |affinity f T ℓ|) :
    (2 * π * J) ^ 2 / -lam.re ≤ entropyProduction T P J ℓ :=
  hq.sq_current_div_le_entropyProduction_of_tanh h hP h1 him
    ((four_mul_pi_sq_mul_tanh_le (by linarith)).trans_eq (by ring))

end IsDiffusionMode

/-- **The smallest decay rate of a strongly driven clock**: if `4π² tanh (A/6) ≤ 9/2 A`, the decay
rates of the oscillating modes of all diffusions on circles with the current `J` and the affinity
`A` have the minimum `4π² J/A`. Constant coefficients attain it. -/
theorem isLeast_decayRate {J A : ℝ} (hJ : 0 < J) (hA : 0 < A)
    (h : 4 * π ^ 2 * tanh (A / 6) ≤ 9 / 2 * A) :
    IsLeast {x : ℝ | ∃ (f T P : ℝ → ℝ) (ℓ : ℝ) (lam : ℂ) (q c : ℝ → ℂ),
      IsRatchetLandscape f T ℓ ∧ IsStationaryRatchet f T ℓ P J ∧ ∫ x in 0..ℓ, P x = 1
        ∧ affinity f T ℓ = A ∧ IsDiffusionMode f T ℓ lam q c ∧ lam.im ≠ 0 ∧ -lam.re = x}
      (4 * π ^ 2 * (J / A)) := by
  constructor
  · refine ⟨fun _ => J, fun _ => J / A, fun _ => 1⁻¹, 1, _, _, _,
      isRatchetLandscape_uniform one_pos (div_pos hJ hA) J, ?_, integral_uniform one_pos, ?_,
      isDiffusionMode_uniform one_pos J (J / A) 1, ?_, ?_⟩
    · simpa using isStationaryRatchet_uniform J (J / A) 1
    · rw [affinity_uniform, one_mul, div_div_cancel₀ hJ.ne']
    · simp [uniformExponent, hJ.ne', pi_ne_zero]
    · simp only [uniformExponent]
      push_cast
      ring
  · rintro x ⟨f, T, P, ℓ, lam, q, c, hf, hP, h1, rfl, hq, him, rfl⟩
    rw [← min_three_infinity_eq hJ.le hA h]
    exact hq.min_three_infinity_le hf hP h1 him

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle
