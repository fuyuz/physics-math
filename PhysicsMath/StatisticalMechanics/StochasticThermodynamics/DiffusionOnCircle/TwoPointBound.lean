module

public import PhysicsMath.Mathematics.PeriodicModeTwoPoint
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle.Uniform

/-!
# The price of a clock: a diffusion on a circle

For a diffusion on a circle with an arbitrary periodic drift and diffusion coefficient, let `J` be
the stationary current, `A = ∫ f/T` the affinity, and `-λ_R ± i λ_I` the exponent of a mode that
turns `W` times around the origin in one round. Then

* **`2π|W J| λ_I (1 + (2πW/A)²) ≤ λ_R² + λ_I²`** for every mode;
* **`λ_R ≥ (2πW)² J/A`**, and so `σ ≥ (2πWJ)² / λ_R` for the entropy production `σ = J A`, for every
  oscillating mode with `2π|W| λ_R ≤ |A| λ_I`.

Both are equalities for constant coefficients, the second one also if its condition does not hold.
So for a given current and a given affinity a mode with `W` turns that satisfies the condition
decays at least as fast as with constant coefficients. The condition holds if `λ_R ≤ λ_I`, the
condition of `CostOfClock.lean`, and it can hold only for `|A| ≥ 2π|W|`. Formally these are the
limits for many states of the inequalities for a ring in `CoherentOscillations/TwoPointBound.lean`
and `CoherentOscillations/SharpCurrentForm.lean`; the proof here does not use this limit.

The second inequality needs a condition: for every affinity `0 < A ≤ 7` there is a diffusion with an
oscillating mode for which it fails (`BestConstant.lean`). With `27` in the place of `(2πW)²` it
holds for every oscillating mode (`UnconditionalBound.lean`), and with `(2π)²` for every oscillating
mode if `|A| ≥ 15/2` (`SharpBound.lean`).

Kolchinsky (2026) states `σ ≥ (2πJ)² / λ_R` for `λ_R ≤ λ_I`, with a proof for weak noise and for
Gaussian fluctuations. Neither the first inequality nor the second one under the weaker condition
was found in the literature in a search in January 2027. The use of a holomorphic map of the upper
half-plane into itself for the exponents of a Markov process on a ring is due to Xu and Meng; here
the map is the square of the exponent of Floquet (`Mathematics/ClosedRiccatiMean.lean`).

## Physical assumptions
Those of `Basic.lean`: the Fokker–Planck equation with continuous periodic coefficients.

## Main definitions
- `affinity f T ℓ`: the affinity `∫ f/T` of the circle

## Main results
- `IsDiffusionMode.two_point_le_normSq`: **`2π|W J λ_I| (1 + (2πW/A)²) ≤ |λ|²`**
- `IsDiffusionMode.winding_sq_mul_current_div_affinity_le`: **`(2πW)² J/A ≤ λ_R`** under the
  condition
- `IsDiffusionMode.sq_winding_mul_current_le_of_affinity`: `(2πWJ)² ≤ λ_R σ` under the condition
- `IsDiffusionMode.two_pi_mul_winding_mul_le_of_le`: `λ_R ≤ λ_I` implies the condition
- `IsDiffusionMode.two_pi_mul_winding_le_affinity`: the condition implies `2π|W| ≤ |A|`
- `uniform_two_point_eq`, `uniform_winding_sq_eq`: **equality for constant coefficients**

## References
- A. Kolchinsky, *Elementary derivation of the dissipation-coherence bound for stochastic
  oscillators*, Phys. Rev. E **114**, L012104 (2026)
- R. Xu, C. Meng, *Kinetic heterogeneity tightens thermodynamic bounds on spectra of Markov cycles*,
  arXiv:2608.22934 (2026)
- G. Julia, *Extension nouvelle d'un lemme de Schwarz*, Acta Math. **42**, 349 (1920)
-/

@[expose] public section

open Complex

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle

open ActiveMatter Mathematics

variable {f T P : ℝ → ℝ} {ℓ J : ℝ} {lam : ℂ} {q c : ℝ → ℂ}

/-- **The affinity of the circle**, `∫ f/T`: the entropy that is produced in one round. -/
noncomputable def affinity (f T : ℝ → ℝ) (ℓ : ℝ) : ℝ := ∫ x in 0..ℓ, f x / T x

/-- `σ = J A`. -/
theorem entropyProduction_eq_mul_affinity (h : IsRatchetLandscape f T ℓ)
    (hP : IsStationaryRatchet f T ℓ P J) (h1 : ∫ x in 0..ℓ, P x = 1) :
    entropyProduction T P J ℓ = J * affinity f T ℓ :=
  entropyProduction_eq h hP h1

/-- `A = J ∫ 1/(T P)`: the affinity has the sign of the current. -/
theorem affinity_eq (h : IsRatchetLandscape f T ℓ) (hP : IsStationaryRatchet f T ℓ P J)
    (h1 : ∫ x in 0..ℓ, P x = 1) (hJ : J ≠ 0) :
    affinity f T ℓ = J * ∫ x in 0..ℓ, (T x * P x)⁻¹ := by
  refine mul_left_cancel₀ hJ ?_
  rw [← entropyProduction_eq_mul_affinity h hP h1, entropyProduction_eq_mul]
  ring

namespace IsDiffusionMode

/-- **The inequality for two points**: `2π|W J λ_I| (1 + (2πW/A)²) ≤ |λ|²` for every mode, without a
condition on `λ_R / λ_I`. -/
theorem two_point_le_normSq (hq : IsDiffusionMode f T ℓ lam q c) (h : IsRatchetLandscape f T ℓ)
    (hP : IsStationaryRatchet f T ℓ P J) (h1 : ∫ x in 0..ℓ, P x = 1) :
    2 * Real.pi * |modeWinding ℓ q * J * lam.im|
      * (1 + (2 * Real.pi * modeWinding ℓ q / affinity f T ℓ) ^ 2) ≤ normSq lam := by
  by_cases him : lam.im = 0
  · rw [him, mul_zero, abs_zero, mul_zero, zero_mul]
    exact normSq_nonneg _
  have hJ := hq.current_ne_zero h hP h1 him
  have h2 := (hq.isPeriodicMode h hP h1).winding_mul_le
  rw [periodWinding_div (hq.continuous h) hq.periodic (hq.apply_ne_zero h him)
    (continuous_stationary h hP) hP.periodic (hP.pos h h1), h1, mul_one, abs_neg] at h2
  rw [affinity_eq h hP h1 hJ, abs_mul, abs_mul]
  refine le_of_eq_of_le ?_ h2
  rw [div_pow, div_pow, mul_pow _ |_|, sq_abs, mul_pow |J|, sq_abs, ← mul_pow, ← mul_pow,
    modeWinding]
  ring

/-- The sector `2π|W| λ_I ≤ λ_R |A|` in terms of the affinity. -/
theorem two_pi_mul_winding_mul_le (hq : IsDiffusionMode f T ℓ lam q c)
    (h : IsRatchetLandscape f T ℓ) (him : lam.im ≠ 0) :
    2 * Real.pi * |(modeWinding ℓ q : ℝ)| * |lam.im| ≤ -lam.re * |affinity f T ℓ| := by
  obtain ⟨P, J, hP, h1⟩ := exists_stationaryRatchet h
  have hJ := abs_pos.2 (hq.current_ne_zero h hP h1 him)
  have h2 := hq.two_pi_mul_le h hP h1
  have hσ : entropyProduction T P J ℓ = |J| * |affinity f T ℓ| := by
    rw [← abs_mul, ← entropyProduction_eq_mul_affinity h hP h1, abs_of_nonneg]
    rw [entropyProduction_eq_mul]
    exact mul_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg h.period_pos.le fun x _ =>
      (inv_pos.2 (mul_pos (h.temperature_pos x) (hP.pos h h1 x))).le)
  rw [hσ, abs_mul, abs_mul] at h2
  refine le_of_mul_le_mul_left ?_ hJ
  linarith

/-- For a mode with `λ_R ≤ λ_I` the sector implies the condition `2π|W| λ_R ≤ λ_I |A|`. -/
theorem two_pi_mul_winding_mul_le_of_le (hq : IsDiffusionMode f T ℓ lam q c)
    (h : IsRatchetLandscape f T ℓ) (him : lam.im ≠ 0) (hρ : -lam.re ≤ |lam.im|) :
    2 * Real.pi * |(modeWinding ℓ q : ℝ)| * -lam.re ≤ |lam.im| * |affinity f T ℓ| :=
  (mul_le_mul_of_nonneg_left hρ (by positivity)).trans
    ((hq.two_pi_mul_winding_mul_le h him).trans (mul_le_mul_of_nonneg_right hρ (abs_nonneg _)))

/-- The condition `2π|W| λ_R ≤ λ_I |A|` can hold only if the driving is strong enough:
`2π|W| ≤ |A|`. -/
theorem two_pi_mul_winding_le_affinity (hq : IsDiffusionMode f T ℓ lam q c)
    (h : IsRatchetLandscape f T ℓ) (him : lam.im ≠ 0)
    (hρ : 2 * Real.pi * |(modeWinding ℓ q : ℝ)| * -lam.re ≤ |lam.im| * |affinity f T ℓ|) :
    2 * Real.pi * |(modeWinding ℓ q : ℝ)| ≤ |affinity f T ℓ| := by
  have h2 := hq.two_pi_mul_winding_mul_le h him
  have hA := abs_nonneg (affinity f T ℓ)
  have hW : 0 ≤ 2 * Real.pi * |(modeWinding ℓ q : ℝ)| := by positivity
  set Θ := 2 * Real.pi * |(modeWinding ℓ q : ℝ)|
  set a := |affinity f T ℓ|
  refine (sq_le_sq₀ hW hA).1 (le_of_mul_le_mul_right ?_ (abs_pos.2 him))
  calc Θ ^ 2 * |lam.im| = Θ * (Θ * |lam.im|) := by ring
    _ ≤ Θ * (-lam.re * a) := mul_le_mul_of_nonneg_left h2 hW
    _ = Θ * -lam.re * a := by ring
    _ ≤ |lam.im| * a * a := mul_le_mul_of_nonneg_right hρ hA
    _ = a ^ 2 * |lam.im| := by ring

/-- **The price of a clock**: `(2πW)² J/A ≤ λ_R` for every oscillating mode with
`2π|W| λ_R ≤ λ_I |A|`. With constant coefficients this is an equality. -/
theorem winding_sq_mul_current_div_affinity_le (hq : IsDiffusionMode f T ℓ lam q c)
    (h : IsRatchetLandscape f T ℓ) (hP : IsStationaryRatchet f T ℓ P J)
    (h1 : ∫ x in 0..ℓ, P x = 1) (him : lam.im ≠ 0)
    (hρ : 2 * Real.pi * |(modeWinding ℓ q : ℝ)| * -lam.re ≤ |lam.im| * |affinity f T ℓ|) :
    (2 * Real.pi * modeWinding ℓ q) ^ 2 * (J / affinity f T ℓ) ≤ -lam.re := by
  have hJ := hq.current_ne_zero h hP h1 him
  have hk : 0 < ∫ x in 0..ℓ, (T x * P x)⁻¹ := (hq.isPeriodicMode h hP h1).integral_speed_pos
  have hA0 := affinity_eq h hP h1 hJ
  have h2 := hq.two_pi_mul_winding_mul_le h him
  have h3 := hq.two_point_le_normSq h hP h1
  have hI := abs_pos.2 him
  have hj := abs_pos.2 hJ
  have hA : 0 < |affinity f T ℓ| := abs_pos.2 (by rw [hA0]; exact mul_ne_zero hJ hk.ne')
  have e1 : J / affinity f T ℓ = |J| / |affinity f T ℓ| := by
    rw [hA0, abs_mul, abs_of_pos hk]
    field_simp
  have e2 : (2 * Real.pi * modeWinding ℓ q) ^ 2
      = (2 * Real.pi * |(modeWinding ℓ q : ℝ)|) ^ 2 := by
    rw [mul_pow, mul_pow _ |_|, sq_abs]
  have hW : 0 ≤ 2 * Real.pi * |(modeWinding ℓ q : ℝ)| := by positivity
  rw [div_pow, e2, ← sq_abs (affinity f T ℓ), abs_mul, abs_mul, normSq_apply, ← neg_mul_neg lam.re,
    ← abs_mul_abs_self lam.im] at h3
  rw [e1, e2, ← mul_div_assoc, div_le_iff₀ hA]
  have h4 : 2 * Real.pi * |(modeWinding ℓ q : ℝ)| * |J| * |lam.im|
      * (|affinity f T ℓ| ^ 2 + (2 * Real.pi * |(modeWinding ℓ q : ℝ)|) ^ 2)
        ≤ (-lam.re * -lam.re + |lam.im| * |lam.im|) * |affinity f T ℓ| ^ 2 := by
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right h3 (sq_nonneg |affinity f T ℓ|))
    field_simp
  set Θ := 2 * Real.pi * |(modeWinding ℓ q : ℝ)|
  set a := |affinity f T ℓ|
  set R := -lam.re
  set I := |lam.im|
  -- `ρ + 1/ρ ≤ Θ/a + a/Θ` for `ρ = R/I` between `Θ/a` and `a/Θ`
  have h5 := mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hρ)
  have h6 : 0 < I * (a ^ 2 + Θ ^ 2) := by positivity
  refine le_of_mul_le_mul_right ?_ h6
  calc Θ ^ 2 * |J| * (I * (a ^ 2 + Θ ^ 2)) = Θ * (Θ * |J| * I * (a ^ 2 + Θ ^ 2)) := by ring
    _ ≤ Θ * ((R * R + I * I) * a ^ 2) := mul_le_mul_of_nonneg_left h4 hW
    _ = a * (Θ * a * (R * R + I * I)) := by ring
    _ ≤ a * (R * I * (a ^ 2 + Θ ^ 2)) := mul_le_mul_of_nonneg_left (by linarith) hA.le
    _ = R * a * (I * (a ^ 2 + Θ ^ 2)) := by ring

/-- **The form with the entropy production under the weaker condition**: `(2πWJ)² ≤ λ_R σ` for every
oscillating mode with `2π|W| λ_R ≤ λ_I |A|`. In `CostOfClock.lean` the condition is
`λ_R ≤ λ_I`. -/
theorem sq_winding_mul_current_le_of_affinity (hq : IsDiffusionMode f T ℓ lam q c)
    (h : IsRatchetLandscape f T ℓ) (hP : IsStationaryRatchet f T ℓ P J)
    (h1 : ∫ x in 0..ℓ, P x = 1) (him : lam.im ≠ 0)
    (hρ : 2 * Real.pi * |(modeWinding ℓ q : ℝ)| * -lam.re ≤ |lam.im| * |affinity f T ℓ|) :
    (2 * Real.pi * modeWinding ℓ q * J) ^ 2 ≤ -lam.re * entropyProduction T P J ℓ := by
  have hJ := hq.current_ne_zero h hP h1 him
  have hk : 0 < ∫ x in 0..ℓ, (T x * P x)⁻¹ := (hq.isPeriodicMode h hP h1).integral_speed_pos
  have hA0 := affinity_eq h hP h1 hJ
  have h2 := hq.winding_sq_mul_current_div_affinity_le h hP h1 him hρ
  have hσ : entropyProduction T P J ℓ = J ^ 2 * ∫ x in 0..ℓ, (T x * P x)⁻¹ :=
    entropyProduction_eq_mul
  have h3 := mul_le_mul_of_nonneg_right h2 (hσ ▸ mul_nonneg (sq_nonneg J) hk.le)
  refine le_of_eq_of_le ?_ h3
  rw [hσ, hA0]
  generalize ∫ x in 0..ℓ, (T x * P x)⁻¹ = B at hk
  field_simp

end IsDiffusionMode

/-- The affinity for constant coefficients is `f ℓ/T`. -/
theorem affinity_uniform (f T ℓ : ℝ) : affinity (fun _ => f) (fun _ => T) ℓ = ℓ * (f / T) := by
  rw [affinity, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- **With constant coefficients the inequality for two points is an equality**, for all modes. -/
theorem uniform_two_point_eq {f T ℓ : ℝ} (hℓ : 0 < ℓ) (hf : f ≠ 0) (n : ℤ) :
    2 * Real.pi * |modeWinding ℓ (uniformMode ℓ n) * (f / ℓ) * (uniformExponent f T ℓ n).im|
        * (1 + (2 * Real.pi * modeWinding ℓ (uniformMode ℓ n)
          / affinity (fun _ => f) (fun _ => T) ℓ) ^ 2)
      = normSq (uniformExponent f T ℓ n) := by
  have e : n * (f / ℓ) * (uniformExponent f T ℓ n).im = -(2 * Real.pi * (n * (f / ℓ)) ^ 2) := by
    rw [uniformExponent]
    ring
  rw [modeWinding_uniformMode hℓ, e, abs_neg, abs_of_nonneg (by positivity), affinity_uniform,
    uniformExponent, normSq_mk]
  field_simp
  ring

/-- **With constant coefficients `λ_R = (2πW)² J/A`**, for all modes, also if `λ_R` is large. -/
theorem uniform_winding_sq_eq {f T ℓ : ℝ} (hℓ : 0 < ℓ) (hf : f ≠ 0) (n : ℤ) :
    (2 * Real.pi * modeWinding ℓ (uniformMode ℓ n)) ^ 2
        * ((f / ℓ) / affinity (fun _ => f) (fun _ => T) ℓ)
      = -(uniformExponent f T ℓ n).re := by
  rw [modeWinding_uniformMode hℓ, affinity_uniform, uniformExponent]
  field_simp

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle
