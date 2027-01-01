module

public import PhysicsMath.Mathematics.SlopeCycleShort
public import PhysicsMath.Mathematics.SumsWithProduct
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.CoherentClock
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.CurrentFormula

/-!
# The cost of a clock with at most six states

For a single cycle with at most six states and arbitrary rates, the conjectured inequality
`σ ≥ λ_I² / λ_R` holds for every mode with `λ_I ≥ λ_R`. In terms of the number `𝒩` of coherent
periods and the entropy `ΔS` per period, this is `ΔS ≥ 4π² 𝒩` for `𝒩 ≥ 1/(2π)`. The proof uses
`σ ∑ 1/ν j = A coth (A/4) ≥ |A|`, and the bounds `λ_I ∑ 1/ν j ≤ 7.2 ≤ |A| λ_R / λ_I`.

For three states there is no mode with `λ_I ≥ λ_R` (`SingleCycle.tan_le` in `EveryRing.lean`), and
for four states only `λ_I = λ_R` is possible, so that the statement is about five and six states.

## Physical assumptions
The system is a Markov jump process on a single cycle with arbitrary positive rates, in its
stationary state.

## Main results
- `SingleCycle.sq_im_le_of_le_six`: **`λ_I² ≤ λ_R σ` for `N ≤ 6` states and `λ_I ≥ λ_R`**
- `SingleCycle.coherentPeriods_le_entropyPerPeriod_of_le_six`: **`4π² 𝒩 ≤ ΔS` for `N ≤ 6` states
  and `𝒩 ≥ 1/(2π)`**

The result was not found in the literature in a search in January 2027. For more than six states and
`1/(2π) ≤ 𝒩 < 1` the inequality is open as of January 2027, as far as a search showed.

## References
- L. Oberreiter, U. Seifert, A. C. Barato, *Universal minimal cost of coherent biochemical
  oscillations*, Phys. Rev. E **106**, 014106 (2022)
-/

@[expose] public section

open Finset

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle

open Mathematics

variable {N : ℕ} [NeZero N] (S : SingleCycle N) {lam : ℂ} {v : ZMod N → ℂ}

/-- **The cost of a clock with at most six states**: `λ_I² ≤ λ_R σ` for every mode with
`λ_R ≤ λ_I`, for arbitrary rates. -/
theorem sq_im_le_of_le_six (hN : N ≤ 6) (h : IsRelaxationMode S.rates lam v) (him : 0 < lam.im)
    (hρ : -lam.re ≤ lam.im) : lam.im ^ 2 ≤ -lam.re * S.entropyRate := by
  have hA := S.affinity_ne_zero h him.ne'
  have hre := S.re_neg h him.ne'
  have hR := neg_pos.2 hre
  have h1 := im_mul_sum_inv_le_of_card_le_six (by rwa [ZMod.card]) (S.nu_pos hA) hre.le him hρ
    (S.prod_add_nu_eq h)
  obtain ⟨⟨W, hW1, hW⟩, -, p, e, w, hs, hA', -⟩ := S.exists_slopeCycle h him
  have h2 := hs.le_sum_log_of_le_six hN (by
    rw [hW]
    exact le_mul_of_one_le_right Real.two_pi_pos.le (by exact_mod_cast hW1))
    ((div_le_one him).2 hρ)
  rw [hA', div_mul_eq_mul_div, le_div_iff₀ him] at h2
  have h3 := mul_le_mul_of_nonneg_left (S.abs_affinity_le hA) hR.le
  have h4 : 0 < ∑ j, (S.nu j)⁻¹ := sum_pos (fun j _ => inv_pos.2 (S.nu_pos hA j)) univ_nonempty
  refine le_of_mul_le_mul_right ?_ h4
  calc lam.im ^ 2 * ∑ j, (S.nu j)⁻¹ = (lam.im * ∑ j, (S.nu j)⁻¹) * lam.im := by ring
    _ ≤ 7.2 * lam.im := mul_le_mul_of_nonneg_right h1 him.le
    _ ≤ -lam.re * S.entropyRate * ∑ j, (S.nu j)⁻¹ := by linarith

/-- **The cost of a clock with at most six states**: if a mode is coherent for `𝒩 ≥ 1/(2π)`
periods, at least the entropy `4π² 𝒩` is produced in every period, for arbitrary rates. -/
theorem coherentPeriods_le_entropyPerPeriod_of_le_six (hN : N ≤ 6)
    (h : IsRelaxationMode S.rates lam v) (hc : 1 ≤ 2 * Real.pi * coherentPeriods lam) :
    4 * Real.pi ^ 2 * coherentPeriods lam ≤ S.entropyPerPeriod lam := by
  have him : lam.im ≠ 0 := fun h0 => by
    rw [coherentPeriods, h0, abs_zero, zero_div, mul_zero] at hc
    exact hc.not_gt one_pos
  have hR := neg_pos.2 (S.re_neg h him)
  have hρ : -lam.re ≤ |lam.im| := by
    have h2π := Real.two_pi_pos
    have e1 : 2 * Real.pi * coherentPeriods lam = |lam.im| / -lam.re := by
      rw [coherentPeriods]
      field_simp
    rwa [e1, one_le_div hR] at hc
  have h1 := S.coherentPeriods_le_of_sq_le (k := 1) him (S.re_neg h him) ?_
  · rwa [one_mul] at h1
  rw [one_mul]
  rcases him.lt_or_gt with h2 | h2
  · rw [abs_of_neg h2] at hρ
    have h3 := S.sq_im_le_of_le_six hN h.conj (by rw [Complex.conj_im]; exact neg_pos.2 h2)
      (by rwa [Complex.conj_im, Complex.conj_re])
    rwa [Complex.conj_im, Complex.conj_re, neg_sq] at h3
  · rw [abs_of_pos h2] at hρ
    exact S.sq_im_le_of_le_six hN h h2 hρ

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle
