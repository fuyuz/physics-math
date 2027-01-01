module

public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.ModeWave

/-!
# The driving force bounds the coherence of a single cycle

An oscillating mode of a single cycle is a wave that runs around the ring in the direction of the
current. Its phase turns by `2πW` in one round, with an integer `W ≥ 1`. The affinity `A` has to be
large enough for this: `λ_R |A| ≥ 2πW λ_I`. So a clock with `𝒩` coherent periods needs the
thermodynamic force `|A| ≥ 4π² W 𝒩`, and without a current no mode oscillates.

## Physical assumptions
The system is a Markov jump process on a single cycle with arbitrary positive rates.

The wave itself is in `ModeWave.lean`.

## Main results
- `SingleCycle.exists_slopeCycle`: **an oscillating mode as a closed polygon**, described by the
  slopes of `Mathematics/SlopeCycle.lean`; its phase turns by `2πW` with an integer `W ≥ 1`
- `SingleCycle.one_le_abs_windingNumber`: an oscillating mode turns at least once
- `SingleCycle.two_pi_mul_winding_le`: `2πW λ_I ≤ λ_R |A|`
- `SingleCycle.coherentPeriods_le_affinity`: **`4π² 𝒩 ≤ |A|`**

The bound `4π² 𝒩 ≤ |A|` follows from the sharper `λ_I/λ_R ≤ tanh(|A|/2N) cot(π/N)`, which was
conjectured by Barato and Seifert and proved by Ohga, Ito and Kolchinsky. This sharper form, for
every winding number, is in `TwoPointBound.lean`.

## References
- A. C. Barato, U. Seifert, *Coherence of biochemical oscillations is bounded by driving force and
  network topology*, Phys. Rev. E **95**, 062409 (2017)
- N. Ohga, S. Ito, A. Kolchinsky, *Thermodynamic bound on the asymmetry of cross-correlations*,
  Phys. Rev. Lett. **131**, 077101 (2023)
-/

@[expose] public section

open Complex Finset
open scoped ComplexConjugate

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations

open Mathematics

variable {N : ℕ} [NeZero N]

namespace SingleCycle

variable (S : SingleCycle N) {lam : ℂ} {v : ZMod N → ℂ}

/-- **An oscillating mode is a closed polygon.** In the variables of `IsSlopeCycle`, with
`ρ = λ_R / λ_I` and the total angle `2π |W|`, the affinity and the frequency are sums over the
bonds. The winding number `W` is a nonzero integer, and the wave runs in the direction of the
current. -/
theorem exists_slopeCycle (h : IsRelaxationMode S.rates lam v) (him : 0 < lam.im) :
    (∃ W : ℕ, 1 ≤ W ∧ |windingNumber v| = W) ∧ windingNumber v * S.current < 0 ∧
      ∃ p e w : ZMod N → ℝ, IsSlopeCycle (-lam.re / lam.im) (2 * Real.pi * |windingNumber v|) p e w
        ∧ ∑ i, Real.log (e i / p i) = |S.affinity|
        ∧ lam.im = |S.current| * ∑ i, (w i / p i - w (i + 1) / e i) := by
  obtain ⟨F, G, m, u, hw, hm, hA, hΘ, hsign⟩ := S.exists_isCyclicWave h him
  obtain ⟨W, hW1, hW⟩ := hw.exists_sum_arg_eq
  have hc := hw.isSlopeCycle
  rw [hΘ] at hc
  refine ⟨⟨W, hW1, mul_left_cancel₀ Real.two_pi_pos.ne' (hΘ.symm.trans hW)⟩, hsign, _, _, _, hc,
    hw.sum_log_eq.symm.trans hA, ?_⟩
  rw [← hw.im_mul_sum_eq, hm, mul_one]

/-- Conjugation reverses the winding number of an oscillating mode. -/
theorem windingNumber_conj (h : IsRelaxationMode S.rates lam v) (him : lam.im < 0) :
    windingNumber (fun i => conj (v i)) = -windingNumber v := by
  have harg : ∀ i, arg (v (i + 1) / v i) ≠ Real.pi := fun i h0 => by
    have h1 := (S.mode_turns h.conj (by rw [conj_im]; exact neg_pos.2 him)).2 i
    rw [← map_div₀, conj_im, (arg_eq_pi_iff.1 h0).2, neg_zero, mul_zero] at h1
    exact lt_irrefl 0 h1
  rw [windingNumber, windingNumber, ← neg_div, ← sum_neg_distrib]
  exact congrArg (· / _) (sum_congr rfl fun i _ => by
    rw [← map_div₀, arg_conj, ite_eq_right (harg i)])

/-- **An oscillating mode turns at least once around the ring.** -/
theorem one_le_abs_windingNumber (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) :
    1 ≤ |windingNumber v| := by
  have key : ∀ {lam : ℂ} {v : ZMod N → ℂ}, IsRelaxationMode S.rates lam v → 0 < lam.im →
      1 ≤ |windingNumber v| := fun h him => by
    obtain ⟨⟨W, hW1, hW⟩, -⟩ := S.exists_slopeCycle h him
    rw [hW]
    exact_mod_cast hW1
  rcases lt_or_gt_of_ne him with h1 | h1
  · have := key h.conj (by rw [conj_im]; exact neg_pos.2 h1)
    rwa [S.windingNumber_conj h h1, abs_neg] at this
  · exact key h h1

/-- **An oscillating mode decays.** -/
theorem re_neg (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) : lam.re < 0 := by
  have key : ∀ {lam : ℂ} {v : ZMod N → ℂ}, IsRelaxationMode S.rates lam v → 0 < lam.im →
      lam.re < 0 := fun h him => by
    obtain ⟨-, -, p, e, w, hs, -⟩ := S.exists_slopeCycle h him
    exact neg_pos.1 ((div_pos_iff_of_pos_right him).1 hs.rho_pos)
  rcases lt_or_gt_of_ne him with h1 | h1
  · have := key h.conj (by rw [conj_im]; exact neg_pos.2 h1)
    rwa [conj_re] at this
  · exact key h h1

/-- **The driving force bounds the coherence of every mode**: `2π |W| λ_I ≤ λ_R |A|` for a mode
with the winding number `W`. -/
theorem two_pi_mul_winding_le (h : IsRelaxationMode S.rates lam v) (him : 0 < lam.im) :
    2 * Real.pi * |windingNumber v| * lam.im ≤ -lam.re * |S.affinity| := by
  obtain ⟨-, -, p, e, w, hs, hA, -⟩ := S.exists_slopeCycle h him
  have h1 := hs.angle_le
  rwa [hA, div_mul_eq_mul_div, le_div_iff₀ him] at h1

/-- **A clock with `𝒩` coherent periods needs the force `|A| ≥ 4π² 𝒩`.** -/
theorem coherentPeriods_le_affinity (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) :
    4 * Real.pi ^ 2 * coherentPeriods lam ≤ |S.affinity| := by
  have key : ∀ {lam : ℂ} {v : ZMod N → ℂ}, IsRelaxationMode S.rates lam v → 0 < lam.im →
      4 * Real.pi ^ 2 * coherentPeriods lam ≤ |S.affinity| := fun {lam v} h him => by
    have h1 := S.two_pi_mul_winding_le h him
    have h2 := S.re_neg h him.ne'
    have h4 : 2 * Real.pi * lam.im ≤ -lam.re * |S.affinity| := by
      refine le_trans ?_ h1
      rw [mul_right_comm (2 * Real.pi)]
      exact le_mul_of_one_le_right (mul_pos Real.two_pi_pos him).le
        (S.one_le_abs_windingNumber h him.ne')
    have h5 : 4 * Real.pi ^ 2 * coherentPeriods lam = 2 * Real.pi * lam.im / -lam.re := by
      rw [coherentPeriods, abs_of_pos him]
      have := Real.pi_pos
      field_simp
      ring
    rw [h5, div_le_iff₀ (neg_pos.2 h2), mul_comm |S.affinity|]
    exact h4
  rcases lt_or_gt_of_ne him with h1 | h1
  · have := key h.conj (by rw [conj_im]; exact neg_pos.2 h1)
    rwa [coherentPeriods, conj_re, conj_im, abs_neg] at this
  · exact key h h1

/-- Without a driving force no mode oscillates. -/
theorem affinity_ne_zero (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) :
    S.affinity ≠ 0 := fun h0 => by
  have h1 := S.coherentPeriods_le_affinity h him
  have h3 : 0 < coherentPeriods lam :=
    div_pos (abs_pos.2 him) (mul_pos Real.two_pi_pos (neg_pos.2 (S.re_neg h him)))
  rw [h0, abs_zero] at h1
  exact (mul_pos (mul_pos four_pos (pow_pos Real.pi_pos 2)) h3).not_ge h1

end SingleCycle

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations
