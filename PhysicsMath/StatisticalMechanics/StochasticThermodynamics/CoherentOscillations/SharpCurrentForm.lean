module

public import PhysicsMath.Mathematics.TanhTan
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.CoherentClock
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.TwoPointBound

/-!
# The sharp price of a clock

Let `-λ_R ± i λ_I` be the exponent of an oscillating mode of a ring of `N` states whose phase turns
`W` times around the ring, and `θ = π|W|/N`. If `λ_R ≤ λ_I`, then the mode decays at least as fast
as for uniform rates with the same current `J` and the same affinity `A`:

  **`λ_R ≥ 2N sin² θ · J coth (A / 2N)`**.

It is enough that `λ_R tan θ ≤ λ_I tanh (|A| / 2N)`, which is a weaker condition. For uniform rates
there is equality (`SharpUniformRing.lean`), so the bound is the best one in terms of `N`, `W`, `J`
and `A`. For three states it holds without a condition (`RateMeans.lean`), but not for four
(`SharpFormWeakDriving.lean`). Weaker bounds without a condition are `λ_R ≥ (27/2N) J coth (A / 2N)`
(`UnconditionalBound.lean`) and `λ_R ≥ 2N sin² (π/N) J coth (A / 4)` (`SharpFormEveryMode.lean`).

The form `σ ≥ (2πWJ)² / λ_R` of `CurrentForm.lean` follows, now with the weaker condition. That
form does not contain the number of states; Kolchinsky (2026) states it with a proof for weak noise
and for Gaussian fluctuations. Neither the sharp form for a finite number of states nor a proof was
found in the literature in a search in January 2027.

The bound follows from the two inequalities of `TwoPointBound.lean`. With `ρ = λ_R / λ_I` and
`T = tanh (|A| / 2N)` they are `ρ ≥ tan θ / T` and
`λ_R (ρ + 1/ρ) ≥ 2N tan θ (sin² θ / T² + cos² θ) |J|`, and `ρ + 1/ρ ≤ tan θ / T + T / tan θ` for `ρ`
between `tan θ / T` and `T / tan θ`. The first one is due to Ohga, Ito and Kolchinsky (2023) and
Kolchinsky, Ohga and Ito (2026). The second one is Julia's inequality for a holomorphic map of the
upper half-plane into itself; the use of such maps for rings is due to Xu and Meng (2026).

The analogue for a diffusion on a circle is in `DiffusionOnCircle/TwoPointBound.lean`.

## Physical assumptions
The system is a Markov jump process on a single cycle with arbitrary positive rates, in its
stationary state.

## Main results
- `SingleCycle.mul_tan_le_of_le`: the condition `λ_R ≤ λ_I` implies the weaker one
- `SingleCycle.sharp_current_form`: **`2N sin² θ J / tanh (A / 2N) ≤ λ_R`** under the weaker
  condition
- `SingleCycle.sharp_current_form_of_le`: the same for `λ_R ≤ λ_I`
- `SingleCycle.sharp_current_form_once`: `2N sin² (π/N) J / tanh (A / 2N) ≤ λ_R` for every mode with
  `λ_R ≤ λ_I`, whatever its winding number is
- `SingleCycle.four_mul_abs_windingNumber_lt`: the condition can hold only for `N > 4|W|`
- `SingleCycle.sq_winding_mul_current_le_of_tan`: `(2πWJ)² ≤ λ_R σ` under the weaker condition

## References
- A. Kolchinsky, *Elementary derivation of the dissipation-coherence bound for stochastic
  oscillators*, Phys. Rev. E **114**, L012104 (2026)
- A. Kolchinsky, N. Ohga, S. Ito, *Cycle affinity and winding localize eigenvalues of Markov
  generators*, arXiv:2605.15884 (2026)
- R. Xu, C. Meng, *Kinetic heterogeneity tightens thermodynamic bounds on spectra of Markov cycles*,
  arXiv:2608.22934 (2026)
- N. Ohga, S. Ito, A. Kolchinsky, *Thermodynamic bound on the asymmetry of cross-correlations*,
  Phys. Rev. Lett. **131**, 077101 (2023)
- G. Julia, *Extension nouvelle d'un lemme de Schwarz*, Acta Math. **42**, 349 (1920)
-/

@[expose] public section

open Finset

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle

open Mathematics

variable {N : ℕ} [NeZero N] (S : SingleCycle N) {lam : ℂ} {v : ZMod N → ℂ} {θ : ℝ}

/-- The current and the affinity have the same sign, so the signs cancel in `J coth (A / 2N)`. -/
theorem current_div_tanh (n : ℝ) :
    S.current / Real.tanh (S.affinity / n) = |S.current| / Real.tanh (|S.affinity| / n) := by
  rcases lt_trichotomy S.current 0 with h | h | h
  · have hA : S.affinity ≤ 0 := not_lt.1 fun h0 => h.not_gt (S.current_pos_iff.2 h0)
    rw [abs_of_neg h, abs_of_nonpos hA, neg_div n, Real.tanh_neg, neg_div_neg_eq]
  · rw [h, abs_zero, zero_div, zero_div]
  · rw [abs_of_pos h, abs_of_pos (S.current_pos_iff.1 h)]

/-- For a mode with `λ_R ≤ λ_I` the sector implies `tan θ ≤ tanh (|A| / 2N)`, and so
`λ_R tan θ ≤ λ_I tanh (|A| / 2N)`. -/
theorem mul_tan_le_of_le (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0)
    (hθ : θ = Real.pi * |windingNumber v| / N) (hρ : -lam.re ≤ |lam.im|) :
    -lam.re * Real.tan θ ≤ |lam.im| * Real.tanh (|S.affinity| / (2 * N)) := by
  have h1 := S.tan_mul_abs_im_le h him hθ
  have hT := S.tanh_abs_affinity_pos h him
  have hI := abs_pos.2 him
  obtain ⟨h2, h3⟩ := S.halfAngle_mem h him hθ
  have ht := Real.tan_pos_of_pos_of_lt_pi_div_two h2 h3
  have h4 : Real.tan θ ≤ Real.tanh (|S.affinity| / (2 * N)) :=
    le_of_mul_le_mul_right ((h1.trans (mul_le_mul_of_nonneg_right hρ hT.le)).trans_eq
      (mul_comm _ _)) hI
  exact mul_le_mul hρ h4 ht.le hI.le

/-- The condition `λ_R tan θ ≤ λ_I tanh (|A| / 2N)` can hold only if the driving is strong enough:
`tan θ ≤ tanh (|A| / 2N)`. -/
theorem tan_le_tanh (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0)
    (hθ : θ = Real.pi * |windingNumber v| / N)
    (hρ : -lam.re * Real.tan θ ≤ |lam.im| * Real.tanh (|S.affinity| / (2 * N))) :
    Real.tan θ ≤ Real.tanh (|S.affinity| / (2 * N)) := by
  obtain ⟨h0, h1⟩ := S.halfAngle_mem h him hθ
  have ht := Real.tan_pos_of_pos_of_lt_pi_div_two h0 h1
  have hT := S.tanh_abs_affinity_pos h him
  have h2 := S.tan_mul_abs_im_le h him hθ
  set T := Real.tanh (|S.affinity| / (2 * N))
  have h3 : Real.tan θ ^ 2 * |lam.im| ≤ T ^ 2 * |lam.im| :=
    calc Real.tan θ ^ 2 * |lam.im| = Real.tan θ * (Real.tan θ * |lam.im|) := by ring
      _ ≤ Real.tan θ * (-lam.re * T) := mul_le_mul_of_nonneg_left h2 ht.le
      _ = -lam.re * Real.tan θ * T := by ring
      _ ≤ |lam.im| * T * T := mul_le_mul_of_nonneg_right hρ hT.le
      _ = T ^ 2 * |lam.im| := by ring
  exact (sq_le_sq₀ ht.le hT.le).1 (le_of_mul_le_mul_right h3 (abs_pos.2 him))

/-- The condition `λ_R tan θ ≤ λ_I tanh (|A| / 2N)` can hold only if the ring has more than `4|W|`
states. -/
theorem four_mul_abs_windingNumber_lt (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0)
    (hθ : θ = Real.pi * |windingNumber v| / N)
    (hρ : -lam.re * Real.tan θ ≤ |lam.im| * Real.tanh (|S.affinity| / (2 * N))) :
    4 * |windingNumber v| < N := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hπ := Real.pi_pos
  obtain ⟨h0, h1⟩ := S.halfAngle_mem h him hθ
  have h2 : Real.tan θ < Real.tan (Real.pi / 4) := by
    rw [Real.tan_pi_div_four]
    exact (S.tan_le_tanh h him hθ hρ).trans_lt (Real.tanh_lt_one _)
  have h3 := (Real.strictMonoOn_tan.lt_iff_lt ⟨by linarith, h1⟩
    ⟨by linarith, by linarith⟩).1 h2
  rw [hθ, div_lt_iff₀ hN] at h3
  refine lt_of_mul_lt_mul_left ?_ hπ.le
  linarith

/-- **The sharp price of a clock**, without division: `2N sin² θ |J| ≤ λ_R tanh (|A| / 2N)` with
`θ = π|W|/N`, for every mode with `λ_R tan θ ≤ λ_I tanh (|A| / 2N)`. -/
theorem sin_sq_mul_abs_current_le (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0)
    (hθ : θ = Real.pi * |windingNumber v| / N)
    (hρ : -lam.re * Real.tan θ ≤ |lam.im| * Real.tanh (|S.affinity| / (2 * N))) :
    2 * N * Real.sin θ ^ 2 * |S.current| ≤ -lam.re * Real.tanh (|S.affinity| / (2 * N)) :=
  S.forall_mode_of_cyclicWave (P := fun R I W => ∀ θ, θ = Real.pi * W / N →
      R * Real.tan θ ≤ I * Real.tanh (|S.affinity| / (2 * N)) →
      2 * N * Real.sin θ ^ 2 * |S.current| ≤ R * Real.tanh (|S.affinity| / (2 * N)))
    (fun {_ _ _ mu _ _} hw hm hA hΘ θ hθ hρ => by
      have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
      have h1 := hw.sin_sq_mul_le (θ := θ) (by rw [hΘ, hθ]; field_simp) (by
        rw [hA, waveRho, div_mul_eq_mul_div, div_le_iff₀ hw.im_pos, mul_comm _ mu.im]
        exact hρ)
      rwa [hA, hm, mul_one] at h1) h him θ hθ hρ

/-- **The sharp price of a clock**: `λ_R ≥ 2N sin² θ · J coth (A / 2N)` with `θ = π|W|/N`, for
every mode with `λ_R tan θ ≤ λ_I tanh (|A| / 2N)` of a ring with arbitrary rates. -/
theorem sharp_current_form (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0)
    (hθ : θ = Real.pi * |windingNumber v| / N)
    (hρ : -lam.re * Real.tan θ ≤ |lam.im| * Real.tanh (|S.affinity| / (2 * N))) :
    2 * N * Real.sin θ ^ 2 * (S.current / Real.tanh (S.affinity / (2 * N))) ≤ -lam.re := by
  rw [S.current_div_tanh, ← mul_div_assoc, div_le_iff₀ (S.tanh_abs_affinity_pos h him)]
  exact S.sin_sq_mul_abs_current_le h him hθ hρ

/-- **The sharp price of a clock for every mode with `λ_R ≤ λ_I`**. -/
theorem sharp_current_form_of_le (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0)
    (hθ : θ = Real.pi * |windingNumber v| / N) (hρ : -lam.re ≤ |lam.im|) :
    2 * N * Real.sin θ ^ 2 * (S.current / Real.tanh (S.affinity / (2 * N))) ≤ -lam.re :=
  S.sharp_current_form h him hθ (S.mul_tan_le_of_le h him hθ hρ)

/-- **The bound without the winding number**: `λ_R ≥ 2N sin² (π/N) · J coth (A / 2N)` for every
oscillating mode with `λ_R ≤ λ_I`, in particular for the slowest one. -/
theorem sharp_current_form_once (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0)
    (hρ : -lam.re ≤ |lam.im|) :
    2 * N * Real.sin (Real.pi / N) ^ 2 * (S.current / Real.tanh (S.affinity / (2 * N)))
      ≤ -lam.re := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hπ := Real.pi_pos
  have h0 := div_pos hπ hN
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (S.halfAngle_mem h him rfl).2.le
      (S.pi_div_le_halfAngle h him rfl)) 2) (by positivity)) ?_)
    (S.sharp_current_form_of_le h him rfl hρ)
  · refine Real.sin_nonneg_of_nonneg_of_le_pi h0.le (div_le_self hπ.le ?_)
    exact_mod_cast NeZero.one_le
  · rw [S.current_div_tanh]
    exact div_nonneg (abs_nonneg _) (S.tanh_abs_affinity_pos h him).le

/-- **The form with the entropy production under the weaker condition**: `(2πWJ)² ≤ λ_R σ` for every
mode with `λ_R tan θ ≤ λ_I tanh (|A| / 2N)`. In `CurrentForm.lean` the condition is `λ_R ≤ λ_I`. -/
theorem sq_winding_mul_current_le_of_tan (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0)
    (hθ : θ = Real.pi * |windingNumber v| / N)
    (hρ : -lam.re * Real.tan θ ≤ |lam.im| * Real.tanh (|S.affinity| / (2 * N))) :
    (2 * Real.pi * windingNumber v * S.current) ^ 2 ≤ -lam.re * S.entropyRate := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  obtain ⟨h0, h1⟩ := S.halfAngle_mem h him hθ
  have hT := S.tanh_abs_affinity_pos h him
  have h4 := sq_mul_tanh_le h0 h1 (S.tan_le_tanh h him hθ hρ)
  have h5 := S.sin_sq_mul_abs_current_le h him hθ hρ
  have hA := abs_nonneg S.affinity
  have hJ := abs_nonneg S.current
  have e1 : (2 * Real.pi * windingNumber v * S.current) ^ 2
      = 4 * N ^ 2 * θ ^ 2 * |S.current| ^ 2 := by
    rw [hθ, sq_abs, div_pow, mul_pow Real.pi, sq_abs]
    field_simp
    ring
  rw [e1, S.entropyRate_eq_abs]
  refine le_of_mul_le_mul_right ?_ hT
  set T := Real.tanh (|S.affinity| / (2 * N))
  calc 4 * N ^ 2 * θ ^ 2 * |S.current| ^ 2 * T
      = 4 * N ^ 2 * |S.current| ^ 2 * (θ ^ 2 * T) := by ring
    _ ≤ 4 * N ^ 2 * |S.current| ^ 2 * (Real.sin θ ^ 2 * (|S.affinity| / (2 * N))) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 2 * N * Real.sin θ ^ 2 * |S.current| * (|S.current| * |S.affinity|) := by
        field_simp
        ring
    _ ≤ -lam.re * T * (|S.current| * |S.affinity|) :=
        mul_le_mul_of_nonneg_right h5 (mul_nonneg hJ hA)
    _ = _ := by ring

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle
