module

public import PhysicsMath.Mathematics.SlopeCycleTurn
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.EveryRing

/-!
# The dissipation-coherence bound for a single cycle

Let `-λ_R ± i λ_I` be the exponent of the slowest mode of a Markov process on a single cycle with
arbitrary rates. If `λ_I ≥ λ_R`, the entropy production of the stationary state obeys
**`σ ≥ λ_I² / λ_R`**. Equivalently, a clock that is coherent for `𝒩 = λ_I / (2π λ_R) ≥ 1/(2π)`
periods produces at least the entropy `4π² 𝒩` in every period. This is the inequality that
Oberreiter, Seifert and Barato conjectured in 2022, for a single cycle with any number of states.
The constant cannot be improved (`UniformRing.lean`).

For limit cycles with weak noise the inequality was proved by Santolin and Falasco (2025) and by
Nagayama and Ito (2025). For networks with several cycles the conjecture is false (Shiraishi 2026),
and Gu (2026) proved a weaker inequality with a factor that depends on the mode. Kolchinsky (2026)
states the conjecture in the form used here and calls it unproven. A proof for a single cycle with
arbitrary rates was not found in the literature in a search in January 2027.

The mode is a polygon that turns once around the origin (`Winding.lean`). In its slopes and weights
the inequality is an integral inequality over one turn. It follows from Wirtinger's inequality for a
function of the weight that vanishes at two antipodal points, and from a pointwise comparison of the
integrands (`SlopeCycleTurn.lean`).

## Physical assumptions
The system is a Markov jump process on a single cycle with arbitrary positive rates, in its
stationary state.

## Main results
- `SingleCycle.sq_im_div_le_entropyRate`: **`λ_I² / λ_R ≤ σ` for the slowest mode, if `λ_R ≤ λ_I`**
- `SingleCycle.four_pi_sq_mul_coherentPeriods_le`: **`4π² 𝒩 ≤ ΔS` for the slowest mode, if
  `1/(2π) ≤ 𝒩`**
- `SingleCycle.sq_im_le_of_winding_one`: the inequality for every mode that winds once
- `SingleCycle.four_mul_winding_le`: a mode with `λ_R ≤ λ_I` and the winding number `W` needs
  `4|W| ≤ N` states
- `SingleCycle.sq_im_le_of_le_seven`: the inequality for every mode of a cycle with `N ≤ 7` states

## Not covered
Modes that are not the slowest and wind more than once around a cycle with at least eight states.
For them the inequality can fail: numerically, a ring with 14 states has a mode with `W = 2`,
`λ_R = 0.97 λ_I` and `σ = 0.93 λ_I² / λ_R`, and for a diffusion on a circle it is proved that it can
fail (`DiffusionOnCircle/TwoTurns.lean`). The inequality with the current, `σ ≥ (2πJ)² / λ_R`, holds
for all modes with `λ_R ≤ λ_I` (`CurrentForm.lean`).

## References
- L. Oberreiter, U. Seifert, A. C. Barato, *Universal minimal cost of coherent biochemical
  oscillations*, Phys. Rev. E **106**, 014106 (2022)
- D. Santolin, G. Falasco, *Dissipation bounds the coherence of stochastic limit cycles*, Phys. Rev.
  Lett. **135**, 057101 (2025)
- R. Nagayama, S. Ito, *Duality between dissipation-coherence trade-off and thermodynamic speed
  limit based on thermodynamic uncertainty relation for stochastic limit cycles*, arXiv:2509.06421
  (2025)
- N. Shiraishi, *Second largest eigenvalue does not bound stationary entropy production*,
  arXiv:2609.34352 (2026)
- J. Gu, *Dissipation-coherence tradeoff for stochastic oscillations*, Phys. Rev. E **113**, 064130
  (2026)
- A. Kolchinsky, *Elementary derivation of the dissipation-coherence bound for stochastic
  oscillators*, Phys. Rev. E **114**, L012104 (2026)
-/

@[expose] public section

open Finset

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle

open Mathematics

variable {N : ℕ} [NeZero N] (S : SingleCycle N) {lam : ℂ} {v : ZMod N → ℂ}

/-- **The cost of a mode that winds once around the cycle**: `λ_I² ≤ λ_R σ` if `λ_R ≤ λ_I`, for any
number of states and arbitrary rates. -/
theorem sq_im_le_of_winding_one (h : IsRelaxationMode S.rates lam v) (him : 0 < lam.im)
    (hW : |windingNumber v| = 1) (hρ : -lam.re ≤ lam.im) :
    lam.im ^ 2 ≤ -lam.re * S.entropyRate := by
  obtain ⟨-, -, p, e, w, hs, hA, hJ⟩ := S.exists_slopeCycle h him
  rw [hW, mul_one] at hs
  have h1 := S.sq_im_le_of_sum_le (k := 1) him hA hJ
    (by rw [one_mul]; exact hs.sum_le_of_two_pi ((div_le_one him).2 hρ))
  rwa [one_mul] at h1

/-- **The dissipation-coherence bound for a single cycle**: if the slowest mode has the exponent
`-λ_R ± i λ_I` with `λ_R ≤ λ_I`, then the entropy production is at least `λ_I² / λ_R`, for any
number of states and arbitrary rates. -/
theorem sq_im_div_le_entropyRate (h : IsSlowestMode S.rates lam v) (hρ : -lam.re ≤ |lam.im|) :
    lam.im ^ 2 / -lam.re ≤ S.entropyRate := by
  rcases eq_or_ne lam.im 0 with him | him
  · rw [him, zero_pow two_ne_zero, zero_div, S.entropyRate_eq_abs]
    positivity
  refine S.of_im_pos (P := fun lam => -lam.re ≤ |lam.im| → lam.im ^ 2 / -lam.re ≤ S.entropyRate)
    (fun lam h1 => by rwa [Complex.conj_im, Complex.conj_re, abs_neg, neg_sq] at h1)
    (fun {lam v} h him hρ => ?_) h him hρ
  rw [abs_of_pos him] at hρ
  rw [div_le_iff₀' (neg_pos.2 (S.re_neg h.toIsRelaxationMode him.ne'))]
  exact S.sq_im_le_of_winding_one h.toIsRelaxationMode him (S.abs_windingNumber_eq_one h him) hρ

/-- **What a clock costs**: if the slowest mode of a single cycle is coherent for `𝒩 ≥ 1/(2π)`
periods, at least the entropy `4π² 𝒩` is produced in every period, for any number of states and
arbitrary rates. -/
theorem four_pi_sq_mul_coherentPeriods_le (h : IsSlowestMode S.rates lam v)
    (hc : 1 ≤ 2 * Real.pi * coherentPeriods lam) :
    4 * Real.pi ^ 2 * coherentPeriods lam ≤ S.entropyPerPeriod lam := by
  have him : lam.im ≠ 0 := fun h0 => by
    rw [coherentPeriods, h0, abs_zero, zero_div, mul_zero] at hc
    exact hc.not_gt one_pos
  have hre := S.re_neg h.toIsRelaxationMode him
  have hR := neg_pos.2 hre
  have h1 := S.coherentPeriods_le_of_sq_le (k := 1) him hre (by
    rw [one_mul, ← div_le_iff₀' hR]
    refine S.sq_im_div_le_entropyRate h ?_
    have e1 : 2 * Real.pi * coherentPeriods lam = |lam.im| / -lam.re := by
      have := Real.pi_pos
      rw [coherentPeriods]
      field_simp
    rwa [e1, one_le_div hR] at hc)
  rwa [one_mul] at h1

/-- **A coherent mode needs four states for every turn**: `4|W| ≤ N` for a mode with the winding
number `W` and `λ_R ≤ λ_I`. -/
theorem four_mul_winding_le (h : IsRelaxationMode S.rates lam v) (him : 0 < lam.im)
    (hρ : -lam.re ≤ lam.im) : 4 * |windingNumber v| ≤ N := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hπ := Real.pi_pos
  by_contra hlt
  have h1 : 2 * |windingNumber v| < N := by
    have h2 : ∑ j, Complex.arg (lam + S.nu j) < ∑ _j : ZMod N, Real.pi :=
      sum_lt_sum_of_nonempty univ_nonempty fun j _ => by
        have h3 : 0 < (lam + S.nu j).im := by simpa using him
        refine lt_of_le_of_ne (Complex.arg_le_pi _) fun h4 => ?_
        exact h3.ne' (Complex.arg_eq_pi_iff.1 h4).2
    rw [S.sum_arg_add_nu h him, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at h2
    exact lt_of_mul_lt_mul_right (by linarith) hπ.le
  have h5 : Real.tan (Real.pi / 4) < Real.tan (Real.pi * |windingNumber v| / N) := by
    refine Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) ?_ ?_
    · rw [div_lt_iff₀ hN]
      nlinarith
    · rw [lt_div_iff₀ hN]
      nlinarith
  rw [Real.tan_pi_div_four] at h5
  exact (h5.trans_le (S.tan_le h him)).not_ge ((div_le_one him).2 hρ)

/-- **Few states**: for a cycle with at most seven states, every mode with `λ_R ≤ λ_I` obeys
`λ_I² ≤ λ_R σ`, also if it is not the slowest one. -/
theorem sq_im_le_of_le_seven (hN : N ≤ 7) (h : IsRelaxationMode S.rates lam v)
    (him : 0 < lam.im) (hρ : -lam.re ≤ lam.im) : lam.im ^ 2 ≤ -lam.re * S.entropyRate := by
  refine S.sq_im_le_of_winding_one h him ?_ hρ
  obtain ⟨⟨W, hW1, hW⟩, -⟩ := S.exists_slopeCycle h him
  have h1 := S.four_mul_winding_le h him hρ
  rw [hW] at h1 ⊢
  have h2 : 4 * W ≤ N := by exact_mod_cast h1
  have h3 : W = 1 := by omega
  rw [h3, Nat.cast_one]

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle
