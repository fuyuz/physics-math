module

public import PhysicsMath.Mathematics.SlopeCycleCurrent
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.CoherentClock
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.ModeWave

/-!
# The cost of a clock in terms of its current

A single cycle of states with the stationary current `J` runs through the ring `J` times per unit of
time, so a hand that turns once per round has the mean angular velocity `2πJ`. Let `-λ_R ± i λ_I` be
the exponent of an oscillating mode with `λ_R ≤ λ_I`. For arbitrary rates and any number of states
the entropy production obeys **`σ ≥ (2πJ)² / λ_R`**, and **`σ ≥ (2πWJ)² / λ_R`** if the phase of the
mode turns `W` times around the ring.

Kolchinsky (2026) states the inequality `σ ≥ (2πJ)² / λ_R` as the current-based form of the
dissipation-coherence bound, with a proof for weak noise and for Gaussian fluctuations; for
one-dimensional systems such as a single cycle there is only an equivalence. A proof for a single
cycle with arbitrary rates was not found in the literature in a search in January 2027. The form
with the frequency, `σ ≥ λ_I² / λ_R`, is proved in `DissipationCoherence.lean`. It implies the form
with the current if `λ_I ≥ 2π|J|`, but for uniform rates, for example, `λ_I` is smaller than
`2π|J|`.

In the slopes of the polygon of the mode the inequality is `Θ² ≤ ρ Λ A`, with the total angle
`Θ = 2π|W|`, the affinity `A` and `λ_I = J Λ` (`SlopeCycleCurrent.lean`). The proof uses that the
stationary probabilities are positive: because of this the slope does not increase at the sites.
The same inequality for a diffusion on a circle is in `DiffusionOnCircle/CostOfClock.lean`, and the
condition `λ_R ≤ λ_I` is discussed in `NearEquilibrium.lean`. The sharp form for a given number `N`
of states, `λ_R ≥ 2N sin² (π|W|/N) J coth (A/2N)`, and a weaker condition are in
`SharpCurrentForm.lean`. Without any condition `σ ≥ 27 J² / λ_R` (`UnconditionalBound.lean`).

## Physical assumptions
The system is a Markov jump process on a single cycle with arbitrary positive rates, in its
stationary state.

## Main definitions
- `SingleCycle.meanPhaseVelocity`: the mean increment of a phase per time

## Main results
- `SingleCycle.meanPhaseVelocity_eq`: **it is `2πJ` for every phase that turns once**
- `SingleCycle.sq_winding_mul_current_le`: **`(2πWJ)² ≤ λ_R σ` for every mode with `λ_R ≤ λ_I`**
- `SingleCycle.sq_current_div_le_entropyRate`: **`(2πJ)² / λ_R ≤ σ` for every mode with
  `λ_R ≤ λ_I`**, in particular for the slowest one
- `SingleCycle.four_pi_sq_mul_current_le_affinity`: `4π² |J| / λ_R ≤ |A|`: the entropy that is
  produced in one round is at least `4π²` times the number of rounds in the relaxation time

## References
- A. Kolchinsky, *Elementary derivation of the dissipation-coherence bound for stochastic
  oscillators*, Phys. Rev. E **114**, L012104 (2026)
- L. Oberreiter, U. Seifert, A. C. Barato, *Universal minimal cost of coherent biochemical
  oscillations*, Phys. Rev. E **106**, 014106 (2022)
-/

@[expose] public section

open Finset

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle

open Mathematics

variable {N : ℕ} [NeZero N] (S : SingleCycle N) {lam : ℂ} {v : ZMod N → ℂ}

/-- The mean increment of a phase per time in the stationary state, if the phase increases by
`d i j` in the jump `i → j`. -/
noncomputable def meanPhaseVelocity (d : ZMod N → ZMod N → ℝ) : ℝ :=
  ∑ i, ∑ j, flux S.rates S.stationary i j * d i j

/-- **The mean angular velocity of a clock is `2πJ`**: this holds for every phase of the states that
increases by `2π` in one round, `∑ d i (i + 1) = 2π`. -/
theorem meanPhaseVelocity_eq {d : ZMod N → ZMod N → ℝ} (hd : ∀ i, d (i + 1) i = -d i (i + 1))
    (h : ∑ i, d i (i + 1) = 2 * Real.pi) : S.meanPhaseVelocity d = 2 * Real.pi * S.current := by
  have hrow : ∀ i, ∑ j, flux S.rates S.stationary i j * d i j
      = S.stationary i * S.a i * d i (i + 1)
        - S.stationary (i - 1 + 1) * S.b (i - 1) * d (i - 1) (i - 1 + 1) := fun i => by
    have h1 := S.flux_add_one_left S.stationary (i - 1)
    have h2 := hd (i - 1)
    rw [sub_add_cancel] at h1 h2
    rw [S.sum_neighbours i fun j h1 h2 => by rw [(S.flux_eq_zero _ h1 h2).1, zero_mul],
      sub_add_cancel, h1, h2, S.flux_add_one]
    ring
  rw [meanPhaseVelocity, sum_congr rfl fun i _ => hrow i, sum_sub_distrib,
    ← sum_cyclic_succ fun i => S.stationary (i - 1 + 1) * S.b (i - 1) * d (i - 1) (i - 1 + 1)]
  simp only [add_sub_cancel_right]
  rw [← sum_sub_distrib, ← h, sum_mul]
  exact sum_congr rfl fun i _ => by rw [← S.stationary_mul_sub i]; ring

/-- **The cost of a clock in terms of its current**: if the phase of a mode with `λ_R ≤ λ_I` turns
`W` times around the ring, then `(2πW)² |J| ≤ λ_R |A|`, for any number of states and arbitrary
rates. -/
theorem sq_winding_mul_abs_current_le (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0)
    (hρ : -lam.re ≤ |lam.im|) :
    (2 * Real.pi * |windingNumber v|) ^ 2 * |S.current| ≤ -lam.re * |S.affinity| := by
  have key : ∀ {lam : ℂ} {v : ZMod N → ℂ}, IsRelaxationMode S.rates lam v → 0 < lam.im →
      -lam.re ≤ lam.im →
      (2 * Real.pi * |windingNumber v|) ^ 2 * |S.current| ≤ -lam.re * |S.affinity| :=
    fun {lam v} h him hρ => by
      obtain ⟨F, G, m, u, hw, hm, hA, hΘ, -⟩ := S.exists_isCyclicWave h him
      have hc := hw.isSlopeCycle
      rw [hΘ] at hc
      have h1 := hc.sq_angle_le ((div_le_one him).2 hρ) fun i => (hw.startSlope_succ_lt i).le
      rw [← hw.sum_log_eq, hA] at h1
      have h2 := hw.im_mul_sum_eq
      rw [hm, mul_one] at h2
      refine (mul_le_mul_of_nonneg_right h1 (abs_nonneg S.current)).trans_eq ?_
      calc _ = waveRho lam * (|S.current| * ∑ i, (slopeWeight F |S.current| lam u i
              / startSlope lam u i - slopeWeight F |S.current| lam u (i + 1) / endSlope lam u i))
            * |S.affinity| := by ring
        _ = -lam.re * |S.affinity| := by rw [← h2, waveRho, div_mul_cancel₀ _ him.ne']
  rcases lt_or_gt_of_ne him with h1 | h1
  · have h2 := key h.conj (by rw [Complex.conj_im]; exact neg_pos.2 h1)
      (by rwa [Complex.conj_re, Complex.conj_im, ← abs_of_neg h1])
    rwa [Complex.conj_re, S.windingNumber_conj h h1, abs_neg] at h2
  · exact key h h1 (by rwa [abs_of_pos h1] at hρ)

/-- **The current form of the dissipation-coherence bound for every mode**: `(2πWJ)² ≤ λ_R σ` for a
mode with the winding number `W` and `λ_R ≤ λ_I`, for any number of states and arbitrary rates. -/
theorem sq_winding_mul_current_le (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0)
    (hρ : -lam.re ≤ |lam.im|) :
    (2 * Real.pi * windingNumber v * S.current) ^ 2 ≤ -lam.re * S.entropyRate := by
  have h1 := mul_le_mul_of_nonneg_right (S.sq_winding_mul_abs_current_le h him hρ)
    (abs_nonneg S.current)
  rw [S.entropyRate_eq_abs]
  refine le_of_eq_of_le ?_ (h1.trans_eq (by ring))
  rw [mul_assoc _ |S.current|, abs_mul_abs_self, mul_pow _ |windingNumber v|, sq_abs]
  ring

/-- The entropy that is produced in one round of the clock is at least `4π²` times the number of
rounds in the relaxation time, `4π² |J| ≤ λ_R |A|`, for every oscillating mode with
`λ_R ≤ |λ_I|`. -/
theorem four_pi_sq_mul_current_le_affinity (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0)
    (hρ : -lam.re ≤ |lam.im|) : 4 * Real.pi ^ 2 * |S.current| ≤ -lam.re * |S.affinity| := by
  refine le_trans ?_ (S.sq_winding_mul_abs_current_le h him hρ)
  have h2 := mul_le_mul_of_nonneg_left
    (one_le_pow₀ (S.one_le_abs_windingNumber h him) : 1 ≤ |windingNumber v| ^ 2)
    (by positivity : 0 ≤ 4 * Real.pi ^ 2 * |S.current|)
  linear_combination h2

/-- **The current form of the dissipation-coherence bound**: if a mode, for example the slowest one,
has the exponent `-λ_R ± i λ_I` with `λ_R ≤ λ_I`, then the entropy production is at least
`(2πJ)² / λ_R`, where `2πJ` is the mean angular velocity of the clock. The number of states and the
rates are arbitrary. -/
theorem sq_current_div_le_entropyRate (h : IsRelaxationMode S.rates lam v)
    (hρ : -lam.re ≤ |lam.im|) : (2 * Real.pi * S.current) ^ 2 / -lam.re ≤ S.entropyRate := by
  rw [S.entropyRate_eq_abs]
  rcases eq_or_ne lam.im 0 with him | him
  · rw [him, abs_zero] at hρ
    exact (div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hρ).trans (by positivity)
  rw [div_le_iff₀ (neg_pos.2 (S.re_neg h him)), mul_pow, mul_pow, ← sq_abs S.current]
  have h1 := mul_le_mul_of_nonneg_right (S.four_pi_sq_mul_current_le_affinity h him hρ)
    (abs_nonneg S.current)
  linarith

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle
