module

public import PhysicsMath.Mathematics.SlopeCycleCoherent
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.AffinityBound

/-!
# The cost of a coherent clock

A single cycle with arbitrary rates has an oscillating mode with the exponent `λ = -λ_R ± i λ_I`.
In terms of the number `𝒩 = λ_I / (2π λ_R)` of coherent periods, the inequality `σ ≥ λ_I² / λ_R`
means that the entropy produced in one period is at least `4π² 𝒩`. Here it is proved for every mode
that is sufficiently coherent: if the phase of the mode turns `W` times around the ring, `𝒩 ≥ |W|`
is sufficient. For modes that turn once, `𝒩 ≥ 1/(2π)` is sufficient (`DissipationCoherence.lean`).

## Physical assumptions
The system is a Markov jump process on a single cycle with arbitrary positive rates, in its
stationary state.

## Main definitions
- `SingleCycle.entropyPerPeriod`: the entropy produced in one period of a mode

## Main results
- `SingleCycle.entropyRate_eq_abs`: `σ = |J| |A|`
- `SingleCycle.sq_im_le_of_winding_le`: **`λ_I² ≤ λ_R σ` if `|W| ≤ 𝒩`**
- `SingleCycle.coherentPeriods_le_entropyPerPeriod`: **`4π² 𝒩 ≤ ΔS` if `|W| ≤ 𝒩`**

The result was not found in the literature in a search in January 2027. For networks that are not a
single cycle it can fail (Shiraishi).

## Not covered
Modes with `|W| ≥ 2` and `1/(2π) ≤ 𝒩 < |W|`. They are not the slowest mode (`Winding.lean`), and the
inequality can fail for them, see `DissipationCoherence.lean`.

## References
- L. Oberreiter, U. Seifert, A. C. Barato, *Universal minimal cost of coherent biochemical
  oscillations*, Phys. Rev. E **106**, 014106 (2022)
- N. Shiraishi, *Second largest eigenvalue does not bound stationary entropy production*,
  arXiv:2609.34352 (2026)
-/

@[expose] public section

open Finset

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle

open Mathematics

variable {N : ℕ} [NeZero N] (S : SingleCycle N) {lam : ℂ} {v : ZMod N → ℂ}

/-- The entropy `ΔS = 2π σ / λ_I` that the stationary state produces in one period of a mode with
the exponent `λ`. -/
noncomputable def entropyPerPeriod (lam : ℂ) : ℝ := 2 * Real.pi / |lam.im| * S.entropyRate

/-- The current and the affinity have the same sign, so `σ = |J| |A|`. -/
theorem entropyRate_eq_abs : S.entropyRate = |S.current| * |S.affinity| := by
  rw [S.entropyRate_eq, ← abs_mul, abs_of_nonneg]
  rcases lt_or_ge 0 S.current with h | h
  · exact (mul_pos h (S.current_pos_iff.1 h)).le
  · exact mul_nonneg_of_nonpos_of_nonpos h (not_lt.1 fun h1 => h.not_gt (S.current_pos_iff.2 h1))

/-- An inequality between the sums over the bonds of the polygon of a mode is an inequality between
the frequency, the relaxation rate and the entropy production. -/
theorem sq_im_le_of_sum_le {p e w : ZMod N → ℝ} {k : ℝ} (him : 0 < lam.im)
    (hA : ∑ i, Real.log (e i / p i) = |S.affinity|)
    (hJ : lam.im = |S.current| * ∑ i, (w i / p i - w (i + 1) / e i))
    (h : k * ∑ i, (w i / p i - w (i + 1) / e i)
      ≤ -lam.re / lam.im * ∑ i, Real.log (e i / p i)) :
    k * lam.im ^ 2 ≤ -lam.re * S.entropyRate := by
  have h1 := mul_le_mul_of_nonneg_left h (mul_nonneg (abs_nonneg S.current) him.le)
  rw [hA] at h1
  have e1 : |S.current| * lam.im * (k * ∑ i, (w i / p i - w (i + 1) / e i))
      = k * lam.im * (|S.current| * ∑ i, (w i / p i - w (i + 1) / e i)) := by ring
  have e2 : |S.current| * lam.im * (-lam.re / lam.im * |S.affinity|)
      = -lam.re * S.entropyRate := by
    rw [S.entropyRate_eq_abs]
    field_simp
  rw [e1, ← hJ, e2] at h1
  rw [sq, ← mul_assoc]
  exact h1

/-- **The cost of a coherent clock.** If a mode is coherent for at least as many periods as its
phase turns around the ring, `|W| ≤ 𝒩`, then `λ_I² ≤ λ_R σ`, for any number of states and
arbitrary rates. -/
theorem sq_im_le_of_winding_le (h : IsRelaxationMode S.rates lam v) (him : 0 < lam.im)
    (hW : |windingNumber v| ≤ coherentPeriods lam) :
    lam.im ^ 2 ≤ -lam.re * S.entropyRate := by
  obtain ⟨⟨W, hW1, hWv⟩, -, p, e, w, hs, hA, hJ⟩ := S.exists_slopeCycle h him
  have hre := neg_pos.2 (S.re_neg h him.ne')
  have h2π := Real.two_pi_pos
  have h1 : (1 : ℝ) ≤ W := by exact_mod_cast hW1
  rw [coherentPeriods, abs_of_pos him, le_div_iff₀ (mul_pos h2π hre)] at hW
  have h2 := hs.sum_le_of_rho_mul_le_one (by rw [hWv]; exact le_mul_of_one_le_right h2π.le h1) (by
    rw [div_mul_eq_mul_div, div_le_one him]
    linarith)
  have h3 := S.sq_im_le_of_sum_le (k := 1) him hA hJ (by rwa [one_mul])
  rwa [one_mul] at h3

/-- The inequality `λ_I² ≤ λ_R σ` in terms of the entropy per period: `4π² 𝒩 ≤ ΔS`. -/
theorem coherentPeriods_le_of_sq_le {k : ℝ} (him : lam.im ≠ 0) (hre : lam.re < 0)
    (h : k * lam.im ^ 2 ≤ -lam.re * S.entropyRate) :
    k * (4 * Real.pi ^ 2 * coherentPeriods lam) ≤ S.entropyPerPeriod lam := by
  have h1 := abs_pos.2 him
  have h2 := Real.pi_pos
  have h3 := neg_pos.2 hre
  have h4 := hre.ne
  have e1 : k * (4 * Real.pi ^ 2 * coherentPeriods lam)
      = 2 * Real.pi / (|lam.im| * -lam.re) * (k * lam.im ^ 2) := by
    rw [coherentPeriods, ← sq_abs lam.im]
    field_simp
    ring
  have e2 : S.entropyPerPeriod lam
      = 2 * Real.pi / (|lam.im| * -lam.re) * (-lam.re * S.entropyRate) := by
    rw [entropyPerPeriod]
    field_simp
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- **A clock that is coherent for `𝒩 ≥ |W|` periods produces at least the entropy `4π² 𝒩` in every
period**, for any number of states and arbitrary rates. -/
theorem coherentPeriods_le_entropyPerPeriod (h : IsRelaxationMode S.rates lam v)
    (him : 0 < lam.im) (hW : |windingNumber v| ≤ coherentPeriods lam) :
    4 * Real.pi ^ 2 * coherentPeriods lam ≤ S.entropyPerPeriod lam := by
  have h1 := S.coherentPeriods_le_of_sq_le (k := 1) him.ne' (S.re_neg h him.ne')
    (by rw [one_mul]; exact S.sq_im_le_of_winding_le h him hW)
  rwa [one_mul] at h1

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle
