module

public import PhysicsMath.Mathematics.TurningCurveOnce
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle.Basic

/-!
# The cost of a clock: a diffusion on a circle

For a diffusion on a circle with an arbitrary periodic drift and diffusion coefficient, let `J` be
the stationary current (the number of rounds per unit of time), `σ` the entropy production, and
`-λ_R ± i λ_I` the exponent of an oscillating mode, which turns `W` times around the origin in one
round. Then `J ≠ 0` and `W ≠ 0`, the mode has no zero, and

* **`σ ≥ 2π |W J λ_I| / λ_R`** for every oscillating mode;
* **`σ ≥ (2πWJ)² / λ_R`** and so **`σ ≥ (2πJ)² / λ_R`** if `λ_R ≤ λ_I`, for any number of turns;
* **`σ ≥ λ_I² / λ_R`** if `λ_R ≤ λ_I` and the mode turns once.

For constant coefficients all three are equalities (`Uniform.lean`). An inequality for every mode
without a condition, and the form with the current under a weaker condition, are in
`TwoPointBound.lean`. Without a condition that form can fail for weak driving (`BestConstant.lean`);
it holds for every oscillating mode if the affinity is at least `15/2` (`SharpBound.lean`), and
`σ ≥ 27 J² / λ_R` holds for every drive (`UnconditionalBound.lean`).

Oberreiter, Seifert and Barato (2022) conjecture a bound of the last form for the slowest mode, and
Santolin and Falasco (2025) prove it for limit cycles with weak noise. Kolchinsky (2026) states the
form with the current, with a proof for weak noise and for Gaussian fluctuations, and for
one-dimensional systems such as this one only with an equivalence. A proof for a diffusion on a
circle with arbitrary coefficients was not found in the literature in a search in January 2027.

## Physical assumptions
Those of `Basic.lean`: the Fokker–Planck equation with continuous periodic coefficients.

Not covered: that the slowest mode turns once. For a ring of states this is proved in
`CoherentOscillations/Winding.lean`; here the last inequality is stated for modes that turn once.
For modes that turn twice it can fail (`TwoTurns.lean`).

## Main definitions
- `modeWinding ℓ q`: the number of turns of a mode

## Main results
- `IsDiffusionMode.current_ne_zero`, `.apply_ne_zero`, `.modeWinding_ne_zero`
- `IsDiffusionMode.two_pi_mul_le`: **`2π |W J λ_I| ≤ λ_R σ`**
- `IsDiffusionMode.sq_winding_mul_current_le`: **`(2πWJ)² ≤ λ_R σ`**
- `IsDiffusionMode.sq_current_div_le_entropyProduction`: **`(2πJ)² / λ_R ≤ σ`**
- `IsDiffusionMode.sq_frequency_div_le_entropyProduction`: **`λ_I² / λ_R ≤ σ`**

## References
- A. Kolchinsky, *Elementary derivation of the dissipation-coherence bound for stochastic
  oscillators*, Phys. Rev. E **114**, L012104 (2026)
- L. Oberreiter, U. Seifert, A. C. Barato, *Universal minimal cost of coherent biochemical
  oscillations*, Phys. Rev. E **106**, 014106 (2022)
- D. Santolin, G. Falasco, *Dissipation bounds the coherence of stochastic limit cycles*, Phys.
  Rev. Lett. **135**, 057101 (2025)
-/

@[expose] public section

open Real

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle

open ActiveMatter Mathematics

variable {f T P : ℝ → ℝ} {ℓ J : ℝ} {lam : ℂ} {q c : ℝ → ℂ}

/-- **The number of turns** of a mode around the origin in one round of the circle. -/
noncomputable def modeWinding (ℓ : ℝ) (q : ℝ → ℂ) : ℤ := periodWinding ℓ q

namespace IsDiffusionMode

/-- The amplitude of an oscillating mode as a curve that turns around the origin. -/
private theorem exists_curve (hq : IsDiffusionMode f T ℓ lam q c) (h : IsRatchetLandscape f T ℓ)
    (hP : IsStationaryRatchet f T ℓ P J) (h1 : ∫ x in 0..ℓ, P x = 1) (him : lam.im ≠ 0) :
    J ≠ 0 ∧ (∀ x, q x ≠ 0) ∧ ∃ k M w Ω, IsTurningCurve (-lam.re / |lam.im|) ℓ k M w Ω
      ∧ ∫ x in 0..ℓ, k x * Ω x = 2 * π * |(modeWinding ℓ q : ℝ)|
      ∧ ∫ x in 0..ℓ, M x = |lam.im| / |J|
      ∧ |J| * ∫ x in 0..ℓ, k x = entropyProduction T P J ℓ := by
  obtain ⟨hJ, hz, k, M, w, Ω, hc, h2, h3, h4⟩ :=
    (hq.isPeriodicMode h hP h1).exists_isTurningCurve him
  have hz' : ∀ x, q x ≠ 0 := fun x h0 => hz x (by rw [h0, zero_div])
  refine ⟨neg_ne_zero.1 hJ, hz', k, M, w, Ω, hc, ?_, ?_, ?_⟩
  · rw [h2, periodWinding_div (hq.continuous h) hq.periodic hz' (continuous_stationary h hP)
      hP.periodic (hP.pos h h1), modeWinding]
  · rw [h3, h1, mul_one, abs_neg]
  · rw [h4, abs_neg, ← mul_assoc, abs_mul_abs_self, ← pow_two, entropyProduction_eq_mul]

/-- **Without a current no mode oscillates.** -/
theorem current_ne_zero (hq : IsDiffusionMode f T ℓ lam q c) (h : IsRatchetLandscape f T ℓ)
    (hP : IsStationaryRatchet f T ℓ P J) (h1 : ∫ x in 0..ℓ, P x = 1) (him : lam.im ≠ 0) : J ≠ 0 :=
  (hq.exists_curve h hP h1 him).1

/-- **An oscillating mode has no zero.** -/
theorem apply_ne_zero (hq : IsDiffusionMode f T ℓ lam q c) (h : IsRatchetLandscape f T ℓ)
    (him : lam.im ≠ 0) (x : ℝ) : q x ≠ 0 := by
  obtain ⟨P, J, hP, h1⟩ := exists_stationaryRatchet h
  exact (hq.exists_curve h hP h1 him).2.1 x

/-- **An oscillating mode turns at least once around the origin.** -/
theorem modeWinding_ne_zero (hq : IsDiffusionMode f T ℓ lam q c) (h : IsRatchetLandscape f T ℓ)
    (him : lam.im ≠ 0) : modeWinding ℓ q ≠ 0 := fun h0 => by
  obtain ⟨P, J, hP, h1⟩ := exists_stationaryRatchet h
  obtain ⟨-, -, k, M, w, Ω, hc, h2, -⟩ := hq.exists_curve h hP h1 him
  have := hc.angle_pos
  simp [h2, h0] at this

private theorem entropyProduction_nonneg (h : IsRatchetLandscape f T ℓ)
    (hP : IsStationaryRatchet f T ℓ P J) (h1 : ∫ x in 0..ℓ, P x = 1) :
    0 ≤ entropyProduction T P J ℓ :=
  intervalIntegral.integral_nonneg h.period_pos.le fun x _ =>
    div_nonneg (sq_nonneg J) (mul_pos (h.temperature_pos x) (hP.pos h h1 x)).le

/-- **The inequality for all modes**: `2π |W J λ_I| ≤ λ_R σ`. The entropy that is
produced in one relaxation time is at least the product of the angles `|λ_I|/λ_R` and
`2π |W J|/λ_R` by which the mode oscillates and a phase with `W` turns advances in this time. -/
theorem two_pi_mul_le (hq : IsDiffusionMode f T ℓ lam q c) (h : IsRatchetLandscape f T ℓ)
    (hP : IsStationaryRatchet f T ℓ P J) (h1 : ∫ x in 0..ℓ, P x = 1) :
    2 * π * |modeWinding ℓ q * J * lam.im| ≤ -lam.re * entropyProduction T P J ℓ := by
  rcases eq_or_ne lam.im 0 with him | him
  · have hre : 0 ≤ -lam.re := by
      rcases eq_or_ne lam 0 with h0 | h0
      · simp [h0]
      · exact (neg_pos.2 (hq.re_neg h h0)).le
    rw [him, mul_zero, abs_zero, mul_zero]
    exact mul_nonneg hre (entropyProduction_nonneg h hP h1)
  obtain ⟨hJ, -, k, M, w, Ω, hc, h2, -, h4⟩ := hq.exists_curve h hP h1 him
  have h5 := mul_le_mul_of_nonneg_left hc.angle_le
    (mul_pos (abs_pos.2 hJ) (abs_pos.2 him)).le
  rw [h2] at h5
  rw [abs_mul, abs_mul, ← h4]
  refine le_of_eq_of_le (by ring) (h5.trans_eq ?_)
  have := (abs_pos.2 him).ne'
  field_simp

/-- **The form with the current and the number of turns**: `(2πWJ)² ≤ λ_R σ` for every oscillating
mode with `λ_R ≤ λ_I`. -/
theorem sq_winding_mul_current_le (hq : IsDiffusionMode f T ℓ lam q c)
    (h : IsRatchetLandscape f T ℓ) (hP : IsStationaryRatchet f T ℓ P J)
    (h1 : ∫ x in 0..ℓ, P x = 1) (him : lam.im ≠ 0) (hρ : -lam.re ≤ |lam.im|) :
    (2 * π * modeWinding ℓ q * J) ^ 2 ≤ -lam.re * entropyProduction T P J ℓ := by
  obtain ⟨hJ, -, k, M, w, Ω, hc, h2, h3, h4⟩ := hq.exists_curve h hP h1 him
  have hi := abs_pos.2 him
  have hj := abs_pos.2 hJ
  have h5 := mul_le_mul_of_nonneg_left (hc.sq_angle_le ((div_le_one hi).2 hρ)) (sq_nonneg |J|)
  rw [h2, h3] at h5
  rw [← h4]
  refine le_of_eq_of_le ?_ (h5.trans_eq ?_)
  · rw [sq_abs, mul_pow, mul_pow _ |_|, sq_abs]
    ring
  · field_simp

/-- Only the stationary mode satisfies `λ_R ≤ λ_I` without an oscillation. -/
private theorem div_re_eq_zero (hq : IsDiffusionMode f T ℓ lam q c) (h : IsRatchetLandscape f T ℓ)
    (him : lam.im = 0) (hρ : -lam.re ≤ |lam.im|) (y : ℝ) : y / -lam.re = 0 := by
  rw [him, abs_zero, neg_nonpos] at hρ
  by_cases h0 : lam = 0
  · simp [h0]
  · exact absurd (hq.re_neg h h0) hρ.not_gt

/-- **The entropy production of a diffusion on a circle is at least `(2πJ)² / λ_R`**, for every
mode with `λ_R ≤ λ_I`. (For the stationary mode, `λ = 0`, the quotient is zero by convention.) -/
theorem sq_current_div_le_entropyProduction (hq : IsDiffusionMode f T ℓ lam q c)
    (h : IsRatchetLandscape f T ℓ) (hP : IsStationaryRatchet f T ℓ P J)
    (h1 : ∫ x in 0..ℓ, P x = 1) (hρ : -lam.re ≤ |lam.im|) :
    (2 * π * J) ^ 2 / -lam.re ≤ entropyProduction T P J ℓ := by
  by_cases him : lam.im = 0
  · rw [hq.div_re_eq_zero h him hρ]
    exact entropyProduction_nonneg h hP h1
  have hre := neg_pos.2 (hq.re_neg h fun h0 => him (by simp [h0]))
  rw [div_le_iff₀ hre, mul_comm _ (-lam.re)]
  refine le_trans ?_ (hq.sq_winding_mul_current_le h hP h1 him hρ)
  have hW : (1 : ℝ) ≤ (modeWinding ℓ q : ℝ) ^ 2 := by
    exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs (hq.modeWinding_ne_zero h him))
  nlinarith [mul_le_mul_of_nonneg_left hW (sq_nonneg (2 * π * J))]

/-- **The entropy production of a diffusion on a circle is at least `λ_I² / λ_R`**, for every mode
with `λ_R ≤ λ_I` that turns once. -/
theorem sq_frequency_div_le_entropyProduction (hq : IsDiffusionMode f T ℓ lam q c)
    (h : IsRatchetLandscape f T ℓ) (hP : IsStationaryRatchet f T ℓ P J)
    (h1 : ∫ x in 0..ℓ, P x = 1) (hρ : -lam.re ≤ |lam.im|) (hW : |modeWinding ℓ q| = 1) :
    lam.im ^ 2 / -lam.re ≤ entropyProduction T P J ℓ := by
  by_cases him : lam.im = 0
  · rw [hq.div_re_eq_zero h him hρ]
    exact entropyProduction_nonneg h hP h1
  have hre := neg_pos.2 (hq.re_neg h fun h0 => him (by simp [h0]))
  obtain ⟨hJ, -, k, M, w, Ω, hc, h2, h3, h4⟩ := hq.exists_curve h hP h1 him
  have hi := abs_pos.2 him
  have hj := abs_pos.2 hJ
  have hW' : |(modeWinding ℓ q : ℝ)| = 1 := by exact_mod_cast hW
  rw [hW', mul_one] at h2
  have h5 := mul_le_mul_of_nonneg_left (hc.integral_weight_le ((div_le_one hi).2 hρ) h2)
    (mul_pos hi hj).le
  rw [h3] at h5
  rw [div_le_iff₀ hre, ← h4, ← sq_abs lam.im]
  refine le_of_eq_of_le ?_ (h5.trans_eq ?_) <;> field_simp

end IsDiffusionMode

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle
