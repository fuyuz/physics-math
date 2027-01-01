module

public import PhysicsMath.Mathematics.SineCothMinimum
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SharpBoundOptimal

/-!
# Three states or all of them

For every oscillating mode of a ring of `N` states there is a number `k` with `3 ≤ k ≤ N` and
`λ_R ≥ 2k sin² (π/k) J coth (A/2k)` (`SharpBoundEveryRing.lean`). Here it is shown which `k` matter:
the smallest of these numbers belongs to `k = 3` or to `k = N`. So

  **`λ_R ≥ min (9/2 · J coth (A/6)) (2N sin² (π/N) · J coth (A/2N))`**,

and this is the best bound in terms of `N`, `J` and `A`. In the same way, for every number of states

  **`λ_R ≥ min (9/2 · J coth (A/6)) (4π² J/A)`**.

The second number is the limit `N → ∞`. It is the smaller one if the affinity is at least the
solution `A ≈ 7.40` of `9/2 A coth (A/6) = 4π²`, for example for `A ≥ 15/2`. Then the entropy
production satisfies `σ ≥ (2πJ)² / λ_R` for every oscillating mode, also if `λ_R > λ_I`.

The results were not found in the literature in a search in January 2027.

## Physical assumptions
The system is a Markov jump process on a single cycle with arbitrary positive rates, in its
stationary state.

## Main results
- `SingleCycle.min_three_all_le`: **the bound for `N` states**
- `SingleCycle.isGLB_decayRate_three_all`: **it is the best one**
- `SingleCycle.min_three_infinity_le`: **the bound for every number of states**
- `SingleCycle.sq_current_div_le_entropyRate_of_affinity`: **`(2πJ)² / λ_R ≤ σ` for every
  oscillating mode of a ring with `|A| ≥ 15/2`**

## References
- L. Oberreiter, U. Seifert, A. C. Barato, *Universal minimal cost of coherent biochemical
  oscillations*, Phys. Rev. E **106**, 014106 (2022)
- A. Kolchinsky, *Elementary derivation of the dissipation-coherence bound for stochastic
  oscillators*, Phys. Rev. E **114**, L012104 (2026)
-/

@[expose] public section

open Finset

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle

open Mathematics

variable {N : ℕ} [NeZero N] (S : SingleCycle N) {lam : ℂ} {v : ZMod N → ℂ}

/-- **The smallest of the numbers for `3 ≤ k ≤ n` states belongs to `3` or to `n`.** -/
theorem min_three_all_le_sharp {J A : ℝ} (hJ : 0 ≤ J) (hA : 0 < A) {k n : ℕ} (h3 : 3 ≤ k)
    (hn : k ≤ n) : min (9 / 2 * (J / Real.tanh (A / 6)))
      (2 * n * Real.sin (Real.pi / n) ^ 2 * (J / Real.tanh (A / (2 * n))))
        ≤ 2 * k * Real.sin (Real.pi / k) ^ 2 * (J / Real.tanh (A / (2 * k))) := by
  have h := mul_le_mul_of_nonneg_left (min_le_mul_sin_sq_div_tanh (n := n) hA
    (by exact_mod_cast h3 : (3 : ℝ) ≤ k) (by exact_mod_cast hn)) hJ
  simpa only [mul_min_of_nonneg _ _ hJ, mul_sin_sq_div_tanh_three, mul_div_left_comm J] using h

/-- The smallest of the numbers for all `k ≥ 3` is the one for `3` or the limit `k → ∞`. -/
theorem min_three_infinity_le_sharp {J A : ℝ} (hJ : 0 ≤ J) (hA : 0 < A) {k : ℕ} (h3 : 3 ≤ k) :
    min (9 / 2 * (J / Real.tanh (A / 6))) (4 * Real.pi ^ 2 * (J / A))
      ≤ 2 * k * Real.sin (Real.pi / k) ^ 2 * (J / Real.tanh (A / (2 * k))) := by
  have h := mul_le_mul_of_nonneg_left (min_le_mul_sin_sq_div_tanh_of_three_le hA
    (by exact_mod_cast h3 : (3 : ℝ) ≤ k)) hJ
  simpa only [mul_min_of_nonneg _ _ hJ, mul_sin_sq_div_tanh_three, mul_div_left_comm J] using h

/-- For a large affinity, `4π² tanh (A/6) ≤ 9/2 A`, the smaller number is the one for infinitely
many states. -/
theorem min_three_infinity_eq {J A : ℝ} (hJ : 0 ≤ J) (hA : 0 < A)
    (h : 4 * Real.pi ^ 2 * Real.tanh (A / 6) ≤ 9 / 2 * A) :
    min (9 / 2 * (J / Real.tanh (A / 6))) (4 * Real.pi ^ 2 * (J / A))
      = 4 * Real.pi ^ 2 * (J / A) := by
  have hT : 0 < Real.tanh (A / 6) := Real.tanh_zero ▸ strictMono_tanh (by positivity)
  refine min_eq_right ?_
  rw [mul_div_left_comm, mul_div_left_comm (9 / 2)]
  exact mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hA hT).2 h) hJ

/-- **Three states or all of them**: for every oscillating mode of a ring of `N` states `λ_R` is at
least the smaller one of `9/2 · J coth (A/6)` and `2N sin² (π/N) · J coth (A/2N)`. -/
theorem min_three_all_le (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) :
    min (9 / 2 * (S.current / Real.tanh (S.affinity / 6)))
      (2 * N * Real.sin (Real.pi / N) ^ 2 * (S.current / Real.tanh (S.affinity / (2 * N))))
        ≤ -lam.re := by
  obtain ⟨k, h3, hN, hk⟩ := S.exists_sharp_bound h him
  simp only [S.current_div_tanh] at hk ⊢
  exact (min_three_all_le_sharp (abs_nonneg _) (abs_pos.2 (S.affinity_ne_zero h him)) h3
    hN).trans hk

/-- The current and the affinity have the same sign. -/
private theorem current_div_affinity : S.current / S.affinity = |S.current| / |S.affinity| := by
  have h1 : 0 ≤ S.current * S.affinity := by
    rw [← S.entropyRate_eq, S.entropyRate_eq_abs]
    positivity
  rw [← abs_div, abs_of_nonneg (div_nonneg_iff.2 (mul_nonneg_iff.1 h1))]

/-- **The price of a clock for every number of states**: for every oscillating mode `λ_R` is at
least the smaller one of `9/2 · J coth (A/6)` and `4π² J/A`. -/
theorem min_three_infinity_le (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) :
    min (9 / 2 * (S.current / Real.tanh (S.affinity / 6)))
      (4 * Real.pi ^ 2 * (S.current / S.affinity)) ≤ -lam.re := by
  obtain ⟨k, h3, -, hk⟩ := S.exists_sharp_bound h him
  rw [S.current_div_affinity]
  simp only [S.current_div_tanh] at hk ⊢
  exact (min_three_infinity_le_sharp (abs_nonneg _) (abs_pos.2 (S.affinity_ne_zero h him))
    h3).trans hk

/-- **The entropy production of a clock**: if the affinity is so large that
`4π² tanh (|A|/6) ≤ 9/2 |A|`, then `σ ≥ (2πJ)² / λ_R` for every oscillating mode. -/
theorem sq_current_div_le_entropyRate_of_tanh (h : IsRelaxationMode S.rates lam v)
    (him : lam.im ≠ 0)
    (hA : 4 * Real.pi ^ 2 * Real.tanh (|S.affinity| / 6) ≤ 9 / 2 * |S.affinity|) :
    (2 * Real.pi * S.current) ^ 2 / -lam.re ≤ S.entropyRate := by
  have hA0 := abs_pos.2 (S.affinity_ne_zero h him)
  have h1 := S.min_three_infinity_le h him
  rw [S.current_div_affinity, S.current_div_tanh, min_three_infinity_eq (abs_nonneg _) hA0 hA,
    ← mul_div_assoc, div_le_iff₀ hA0] at h1
  rw [div_le_iff₀ (neg_pos.2 (S.re_neg h him)), S.entropyRate_eq_abs, mul_pow, ← sq_abs S.current]
  linarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg S.current)]

/-- **The entropy production of a strongly driven clock**: `σ ≥ (2πJ)² / λ_R` for every oscillating
mode of a ring with `|A| ≥ 15/2`, also if the mode decays faster than it oscillates. -/
theorem sq_current_div_le_entropyRate_of_affinity (h : IsRelaxationMode S.rates lam v)
    (him : lam.im ≠ 0) (hA : 15 / 2 ≤ |S.affinity|) :
    (2 * Real.pi * S.current) ^ 2 / -lam.re ≤ S.entropyRate :=
  S.sq_current_div_le_entropyRate_of_tanh h him
    ((four_mul_pi_sq_mul_tanh_le (by linarith)).trans_eq (by ring))

/-- **The bound is the best one**: for a given current `J > 0` and a given affinity `A > 0` the
infimum of the decay rates of the oscillating modes of all rings of `N` states is the number for
three states or the number for `N` states. -/
theorem isGLB_decayRate_three_all (hN : 3 ≤ N) {J A : ℝ} (hJ : 0 < J) (hA : 0 < A) :
    IsGLB {r | ∃ (S : SingleCycle N) (lam : ℂ) (v : ZMod N → ℂ), S.current = J ∧ S.affinity = A
        ∧ IsRelaxationMode S.rates lam v ∧ lam.im ≠ 0 ∧ -lam.re = r}
      (min (9 / 2 * (J / Real.tanh (A / 6)))
        (2 * N * Real.sin (Real.pi / N) ^ 2 * (J / Real.tanh (A / (2 * N))))) := by
  constructor
  · rintro r ⟨S, lam, v, rfl, rfl, h, him, rfl⟩
    exact S.min_three_all_le h him
  · intro m hm
    have h1 := (isGLB_decayRate hN hJ hA).2 hm
    refine le_min ((h1.trans (inf'_le _ (mem_Icc.2 ⟨le_rfl, hN⟩))).trans_eq ?_)
      (h1.trans (inf'_le _ (mem_Icc.2 ⟨hN, le_rfl⟩)))
    rw [Nat.cast_ofNat, mul_div_left_comm, mul_sin_sq_div_tanh_three, mul_div_left_comm]

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle
