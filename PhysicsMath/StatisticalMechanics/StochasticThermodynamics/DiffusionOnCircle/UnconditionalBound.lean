module

public import PhysicsMath.Mathematics.PeriodicModeDecay
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle.TwoPointBound

/-!
# The price of a clock without any condition: a diffusion on a circle

For a diffusion on a circle with an arbitrary periodic drift and diffusion coefficient, let `J` be
the stationary current, `A = ∫ f/T` the affinity, `σ = J A` the entropy production, and
`-λ_R ± i λ_I` the exponent of an arbitrary oscillating mode, `λ_I ≠ 0`. Then

* **`λ_R ≥ 27 J/A`**,
* **`σ ≥ 27 J² / λ_R`**,

however fast the mode decays and however often it turns. For modes that turn `W` times and satisfy
`2π|W| λ_R ≤ |A| λ_I` the number `27` can be replaced by `(2πW)²` (`TwoPointBound.lean`); here
no condition is needed. Formally this is the limit for many states of the bound for a ring in
`CoherentOscillations/UnconditionalBound.lean`; the proof does not use this limit.

The amplitude of the mode relative to the stationary density is a closed curve in the plane. After a
rotation and a change of the scales of the two axes the stationary density is an isotropic density
of mass on it, so the curve is at least as long as an equilateral triangle in the unit circle
(`Mathematics/IsotropicCurve.lean`). The decay rate is a quadratic form of its velocity
(`Mathematics/PeriodicModeDecay.lean`), and the inequality of Cauchy and Schwarz gives the bound.
The bounds were not found in the literature in a search in January 2027.

The constant `27` is the best one: for weakly driven diffusions with a mode whose curve is close to
an equilateral triangle `λ_R A/J` comes as close to `27` as desired (`BestConstant.lean`). For a
given affinity there is a better bound, `λ_R ≥ min (9/2 · J coth (A/6), 4π² J/A)`
(`SharpBound.lean`). Not covered: whether a diffusion with equality exists.

## Physical assumptions
Those of `Basic.lean`: the Fokker–Planck equation with continuous periodic coefficients.

## Main results
- `IsDiffusionMode.twentySeven_mul_abs_current_le`: `27 |J| ≤ λ_R |A|`
- `IsDiffusionMode.twentySeven_mul_current_div_affinity_le`: **`27 J/A ≤ λ_R`**
- `IsDiffusionMode.twentySeven_mul_sq_current_le`: **`27 J² / λ_R ≤ σ`**

## References
- A. Kolchinsky, *Elementary derivation of the dissipation-coherence bound for stochastic
  oscillators*, Phys. Rev. E **114**, L012104 (2026)
-/

@[expose] public section

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle

namespace IsDiffusionMode

open ActiveMatter Mathematics

variable {f T P : ℝ → ℝ} {ℓ J : ℝ} {lam : ℂ} {q c : ℝ → ℂ}

/-- **The affinity of a clock**: `27 |J| ≤ λ_R |A|` for every oscillating mode. -/
theorem twentySeven_mul_abs_current_le (hq : IsDiffusionMode f T ℓ lam q c)
    (h : IsRatchetLandscape f T ℓ) (hP : IsStationaryRatchet f T ℓ P J)
    (h1 : ∫ x in 0..ℓ, P x = 1) (him : lam.im ≠ 0) :
    27 * |J| ≤ -lam.re * |affinity f T ℓ| := by
  have hJ := hq.current_ne_zero h hP h1 him
  have h2 := hq.isPeriodicMode h hP h1
  have h3 := mul_le_mul_of_nonneg_right (h2.twentySeven_le him h1) (abs_nonneg J)
  rw [affinity_eq h hP h1 hJ, abs_mul, abs_of_pos h2.integral_speed_pos]
  linarith

/-- **The price of a clock without any condition**: `λ_R ≥ 27 J/A` for every oscillating mode of a
diffusion on a circle. -/
theorem twentySeven_mul_current_div_affinity_le (hq : IsDiffusionMode f T ℓ lam q c)
    (h : IsRatchetLandscape f T ℓ) (hP : IsStationaryRatchet f T ℓ P J)
    (h1 : ∫ x in 0..ℓ, P x = 1) (him : lam.im ≠ 0) : 27 * (J / affinity f T ℓ) ≤ -lam.re := by
  have hJ := hq.current_ne_zero h hP h1 him
  have hk := (hq.isPeriodicMode h hP h1).integral_speed_pos
  have h2 := (hq.isPeriodicMode h hP h1).twentySeven_le him h1
  rw [affinity_eq h hP h1 hJ, div_mul_cancel_left₀ hJ, ← div_eq_mul_inv, div_le_iff₀ hk]
  exact h2

/-- **The entropy production of a clock**: `σ ≥ 27 J² / λ_R` for every oscillating mode of a
diffusion on a circle, whatever the ratio of its decay rate and its frequency is. -/
theorem twentySeven_mul_sq_current_le (hq : IsDiffusionMode f T ℓ lam q c)
    (h : IsRatchetLandscape f T ℓ) (hP : IsStationaryRatchet f T ℓ P J)
    (h1 : ∫ x in 0..ℓ, P x = 1) (him : lam.im ≠ 0) :
    27 * J ^ 2 / -lam.re ≤ entropyProduction T P J ℓ := by
  rw [div_le_iff₀ (neg_pos.2 (hq.re_neg h fun h0 => him (by simp [h0]))), entropyProduction_eq_mul]
  have h2 := mul_le_mul_of_nonneg_left ((hq.isPeriodicMode h hP h1).twentySeven_le him h1)
    (sq_nonneg J)
  linarith

end IsDiffusionMode

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle
