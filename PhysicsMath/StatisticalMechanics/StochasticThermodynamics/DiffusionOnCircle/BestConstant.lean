module

public import Mathlib.Analysis.Real.Pi.Bounds
public import PhysicsMath.Mathematics.CothBounds
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle.NearTriangle
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle.UnconditionalBound

/-!
# The constant `27` in the price of a clock is the best one

For every oscillating mode of a diffusion on a circle `λ_R ≥ 27 J/A` and `σ ≥ 27 J²/λ_R`
(`UnconditionalBound.lean`), where `J` is the stationary current, `A` the affinity, `σ = J A` the
entropy production and `λ_R` the decay rate of the mode. The diffusions of `NearTriangle.lean` show:

* **no number larger than `27` is possible** in these bounds;
* for every affinity `A` with `(9/2) A coth (A/6) < (2π)²` the bound `σ ≥ (2πJ)²/λ_R` of
  `CostOfClock.lean` and `TwoPointBound.lean` fails for a diffusion with this affinity, so the
  conditions there are needed.

The quantity `(9/2) A coth (A/6)` is at most `27 + A²/4`, so the second statement holds for every
affinity `0 < A ≤ 7`. The condition of `TwoPointBound.lean` can hold only for `A ≥ 2π`.

Kolchinsky (2026) states the bound `σ ≥ (2πJ)²/λ_R` for `λ_R ≤ λ_I`. Neither of the two statements
above was found in the literature in a search in January 2027.

## Physical assumptions
Those of `Basic.lean`; drift and diffusion coefficient are constructed.

The best bound for a given affinity is in `SharpBound.lean`. Not covered: whether a diffusion with
an oscillating mode and `λ_R = 27 J/A` exists.

## Main results
- `exists_mul_affinity_lt`: `λ_R A < C J` and `λ_R σ < C J²` are possible for every `C > 27`
- `isGreatest_twentySeven`: **`27` is the largest number `C` with `C |J| ≤ λ_R |A|` for every
  oscillating mode of every diffusion on a circle**
- `exists_mul_entropyProduction_lt`, `mul_coth_lt_of_le_seven`: **`λ_R σ < (2πJ)²` is possible** for
  every affinity with `(9/2) A coth (A/6) < (2π)²`, and so for `0 < A ≤ 7`

## References
- A. Kolchinsky, *Elementary derivation of the dissipation-coherence bound for stochastic
  oscillators*, Phys. Rev. E **114**, L012104 (2026)
-/

@[expose] public section

open Real

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle

open ActiveMatter Mathematics

/-- `(9/2) A coth (A/6) ≤ 27 + A²/4`. -/
private theorem mul_coth_le {A : ℝ} (hA : 0 < A) : 9 / 2 * A * coth (A / 6) ≤ 27 + A ^ 2 / 4 := by
  have h := mul_cosh_le_one_add_mul_sinh (by positivity : 0 ≤ A / 6)
  rw [coth_eq_cosh_div_sinh, mul_div_assoc', div_le_iff₀ (sinh_pos_iff.2 (by positivity))]
  linarith

/-- The condition of `exists_mul_entropyProduction_lt` holds for `0 < A ≤ 7`. -/
theorem mul_coth_lt_of_le_seven {A : ℝ} (hA : 0 < A) (h : A ≤ 7) :
    9 / 2 * A * coth (A / 6) < (2 * π) ^ 2 := by
  refine (mul_coth_le hA).trans_lt ?_
  nlinarith [pi_gt_d2]

/-- If `(9/2) A coth (A/6) < C`, there is a diffusion with the affinity `A` and an oscillating mode
with `λ_R A < C J`. -/
private theorem exists_mul_lt {A C : ℝ} (hA : 0 < A) (hC : 9 / 2 * A * coth (A / 6) < C) :
    ∃ (f T P : ℝ → ℝ) (ℓ J : ℝ) (lam : ℂ) (q c : ℝ → ℂ), IsRatchetLandscape f T ℓ
      ∧ IsStationaryRatchet f T ℓ P J ∧ ∫ x in 0..ℓ, P x = 1 ∧ IsDiffusionMode f T ℓ lam q c
      ∧ lam.im ≠ 0 ∧ 0 < J ∧ affinity f T ℓ = A ∧ -lam.re * A < C * J
      ∧ -lam.re * entropyProduction T P J ℓ < C * J ^ 2 := by
  obtain ⟨f, T, P, ℓ, J, lam, q, c, h1, h2, h3, h4, h5, hJ, h6, -, h7⟩ :=
    exists_diffusion_near_triangle hA (sub_pos.2 hC)
  have h8 : -lam.re * A < C * J := by
    rw [← div_lt_iff₀ hJ]
    linarith [lt_of_abs_lt h7]
  refine ⟨f, T, P, ℓ, J, lam, q, c, h1, h2, h3, h4, h5, hJ, h6, h8, ?_⟩
  rw [entropyProduction_eq_mul_affinity h1 h2 h3, h6]
  linarith [mul_lt_mul_of_pos_left h8 hJ]

/-- **The constant `27` cannot be improved**: for every `C > 27` there is a diffusion on a circle
with an oscillating mode for which `λ_R A < C J` and `λ_R σ < C J²`. -/
theorem exists_mul_affinity_lt {C : ℝ} (hC : 27 < C) :
    ∃ (f T P : ℝ → ℝ) (ℓ J : ℝ) (lam : ℂ) (q c : ℝ → ℂ), IsRatchetLandscape f T ℓ
      ∧ IsStationaryRatchet f T ℓ P J ∧ ∫ x in 0..ℓ, P x = 1 ∧ IsDiffusionMode f T ℓ lam q c
      ∧ lam.im ≠ 0 ∧ 0 < J ∧ 0 < affinity f T ℓ ∧ -lam.re * affinity f T ℓ < C * J
      ∧ -lam.re * entropyProduction T P J ℓ < C * J ^ 2 := by
  have hA : 0 < √(C - 27) := sqrt_pos.2 (sub_pos.2 hC)
  obtain ⟨f, T, P, ℓ, J, lam, q, c, h1, h2, h3, h4, h5, hJ, h6, h7, h8⟩ := exists_mul_lt hA
    (C := C) ((mul_coth_le hA).trans_lt (by rw [sq_sqrt (sub_pos.2 hC).le]; linarith))
  exact ⟨f, T, P, ℓ, J, lam, q, c, h1, h2, h3, h4, h5, hJ, by rwa [h6], by rwa [h6], h8⟩

/-- **The constant `27` is the best one**: it is the largest number `C` such that
`C |J| ≤ λ_R |A|` for every oscillating mode of every diffusion on a circle. -/
theorem isGreatest_twentySeven : IsGreatest {C : ℝ | ∀ (f T P : ℝ → ℝ) (ℓ J : ℝ) (lam : ℂ)
    (q c : ℝ → ℂ), IsRatchetLandscape f T ℓ → IsStationaryRatchet f T ℓ P J →
      ∫ x in 0..ℓ, P x = 1 → IsDiffusionMode f T ℓ lam q c → lam.im ≠ 0 →
        C * |J| ≤ -lam.re * |affinity f T ℓ|} 27 := by
  refine ⟨fun f T P ℓ J lam q c h1 h2 h3 h4 h5 => h4.twentySeven_mul_abs_current_le h1 h2 h3 h5,
    fun C hC => ?_⟩
  by_contra! h
  obtain ⟨f, T, P, ℓ, J, lam, q, c, h1, h2, h3, h4, h5, hJ, h6, h7, -⟩ := exists_mul_affinity_lt h
  have h8 := hC f T P ℓ J lam q c h1 h2 h3 h4 h5
  rw [abs_of_pos hJ, abs_of_pos h6] at h8
  exact h8.not_gt h7

/-- **The bound `σ ≥ (2πJ)²/λ_R` needs a condition**: for every affinity `A > 0` with
`(9/2) A coth (A/6) < (2π)²` there is a diffusion on a circle with the affinity `A` and an
oscillating mode with `λ_R σ < (2πJ)²`. -/
theorem exists_mul_entropyProduction_lt {A : ℝ} (hA : 0 < A)
    (h : 9 / 2 * A * coth (A / 6) < (2 * π) ^ 2) :
    ∃ (f T P : ℝ → ℝ) (ℓ J : ℝ) (lam : ℂ) (q c : ℝ → ℂ), IsRatchetLandscape f T ℓ
      ∧ IsStationaryRatchet f T ℓ P J ∧ ∫ x in 0..ℓ, P x = 1 ∧ IsDiffusionMode f T ℓ lam q c
      ∧ lam.im ≠ 0 ∧ affinity f T ℓ = A
      ∧ -lam.re * entropyProduction T P J ℓ < (2 * π * J) ^ 2 := by
  obtain ⟨f, T, P, ℓ, J, lam, q, c, h1, h2, h3, h4, h5, -, h6, -, h7⟩ := exists_mul_lt hA h
  exact ⟨f, T, P, ℓ, J, lam, q, c, h1, h2, h3, h4, h5, h6, by rwa [mul_pow]⟩

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle
