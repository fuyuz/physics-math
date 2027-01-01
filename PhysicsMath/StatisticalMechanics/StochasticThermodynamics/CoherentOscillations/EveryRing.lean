module

public import PhysicsMath.Mathematics.ShiftedArguments
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.CoherentClock
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.CurrentFormula
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.Winding

/-!
# The cost of every clock on a single cycle

For a single cycle with arbitrary rates, and without any condition on the coherence, the entropy
`ΔS` produced in one period of the slowest mode is at least `4π² 𝒩 e^{-1/𝒩}`, where `𝒩` is the
number of coherent periods. So the conjectured cost `4π² 𝒩` is right up to a factor that tends to
`1` for a coherent clock. For `𝒩 ≥ 1` the factor can be left out.

## Physical assumptions
The system is a Markov jump process on a single cycle with arbitrary positive rates, in its
stationary state.

## Main results
- `SingleCycle.tan_le`: **`λ_R / λ_I ≥ tan (π |W| / N)`**, and for the slowest mode
  `SingleCycle.coherentPeriods_mul_tan_le`: `2π 𝒩 tan (π/N) ≤ 1`
- `SingleCycle.exp_mul_sq_im_le`: `σ ≥ e^{-2π|W| λ_R/λ_I} λ_I²/λ_R` for every mode
- `SingleCycle.exp_mul_coherentPeriods_le`: **`ΔS ≥ 4π² 𝒩 e^{-1/𝒩}` for every single cycle**
- `SingleCycle.cost_of_coherence`: **`ΔS ≥ 4π² 𝒩` for every single cycle with `𝒩 ≥ 1`**

The last two results were not found in the literature in a search in January 2027. Open as of
January 2027, as far as a search showed: `ΔS ≥ 4π² 𝒩` for `1/(2π) ≤ 𝒩 < 1`, which is the rest of the
conjecture `σ ≥ λ_I²/λ_R` for `λ_I ≥ λ_R`. For networks that are not a single cycle the conjecture
is false (Shiraishi).

## References
- L. Oberreiter, U. Seifert, A. C. Barato, *Universal minimal cost of coherent biochemical
  oscillations*, Phys. Rev. E **106**, 014106 (2022)
- A. C. Barato, U. Seifert, *Coherence of biochemical oscillations is bounded by driving force and
  network topology*, Phys. Rev. E **95**, 062409 (2017)
- N. Shiraishi, *Second largest eigenvalue does not bound stationary entropy production*,
  arXiv:2609.34352 (2026)
-/

@[expose] public section

open Finset

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle

open Mathematics

variable {N : ℕ} [NeZero N] (S : SingleCycle N) {lam : ℂ} {v : ZMod N → ℂ}

/-- **The number of states bounds the coherence of every mode**: `tan (π |W| / N) ≤ λ_R / λ_I` for a
mode with the winding number `W`. -/
theorem tan_le (h : IsRelaxationMode S.rates lam v) (him : 0 < lam.im) :
    Real.tan (Real.pi * |windingNumber v| / N) ≤ -lam.re / lam.im := by
  have h1 := tan_le_of_prod_add_eq (S.nu_pos (S.affinity_ne_zero h him.ne')) him
    (S.prod_add_nu_eq h)
  rw [S.sum_arg_add_nu h him, ZMod.card] at h1
  convert h1 using 2
  ring

/-- **The cost of every mode of a single cycle**: `σ ≥ e^{-2π|W| λ_R/λ_I} λ_I²/λ_R` for a mode with
the winding number `W`, for any number of states and arbitrary rates. -/
theorem exp_mul_sq_im_le (h : IsRelaxationMode S.rates lam v) (him : 0 < lam.im) :
    Real.exp (-(-lam.re / lam.im * (2 * Real.pi * |windingNumber v|))) * lam.im ^ 2
      ≤ -lam.re * S.entropyRate := by
  have hA := S.affinity_ne_zero h him.ne'
  have hre := S.re_neg h him.ne'
  have h1 := im_mul_sum_inv_le (S.nu_pos hA) hre.le him (S.prod_add_nu_eq h)
  rw [S.sum_arg_add_nu h him] at h1
  obtain ⟨⟨W, hW1, hW⟩, -⟩ := S.exists_slopeCycle h him
  have hW0 : 0 < 2 * Real.pi * |windingNumber v| := by
    rw [hW]
    exact mul_pos Real.two_pi_pos (Nat.cast_pos.2 hW1)
  set Φ := 2 * Real.pi * |windingNumber v|
  have h2 : Φ * lam.im ≤ -lam.re * |S.affinity| := S.two_pi_mul_winding_le h him
  have h3 := S.abs_affinity_le hA
  have hσ : 0 ≤ S.entropyRate := by
    rw [S.entropyRate_eq_abs]
    positivity
  have hR := neg_pos.2 hre
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  refine le_of_mul_le_mul_left ?_ hW0
  calc Φ * lam.im ^ 2 = Φ * lam.im * lam.im := by ring
    _ ≤ -lam.re * |S.affinity| * lam.im := mul_le_mul_of_nonneg_right h2 him.le
    _ ≤ -lam.re * (S.entropyRate * ∑ j, (S.nu j)⁻¹) * lam.im :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hR.le) him.le
    _ = -lam.re * S.entropyRate * (lam.im * ∑ j, (S.nu j)⁻¹) := by ring
    _ ≤ -lam.re * S.entropyRate * (Φ * Real.exp (-lam.re / lam.im * Φ)) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hR.le hσ)
    _ = Φ * (Real.exp (-lam.re / lam.im * Φ) * (-lam.re * S.entropyRate)) := by ring

/-- A statement about the slowest mode may be proved for a positive frequency only. -/
private theorem of_im_pos {P : ℂ → Prop} (hP : ∀ lam, P (starRingEnd ℂ lam) → P lam)
    (h : ∀ {lam : ℂ} {v : ZMod N → ℂ}, IsSlowestMode S.rates lam v → 0 < lam.im → P lam)
    (hv : IsSlowestMode S.rates lam v) (him : lam.im ≠ 0) : P lam := by
  rcases him.lt_or_gt with h1 | h1
  · exact hP _ (h hv.conj (by rw [Complex.conj_im]; exact neg_pos.2 h1))
  · exact h hv h1

private theorem coherentPeriods_conj (lam : ℂ) :
    coherentPeriods (starRingEnd ℂ lam) = coherentPeriods lam := by
  rw [coherentPeriods, coherentPeriods, Complex.conj_im, Complex.conj_re, abs_neg]

private theorem entropyPerPeriod_conj (lam : ℂ) :
    S.entropyPerPeriod (starRingEnd ℂ lam) = S.entropyPerPeriod lam := by
  rw [entropyPerPeriod, entropyPerPeriod, Complex.conj_im, abs_neg]

/-- **The number of states bounds the coherence of a clock**: `2π 𝒩 tan (π/N) ≤ 1`. -/
theorem coherentPeriods_mul_tan_le (h : IsSlowestMode S.rates lam v) (him : lam.im ≠ 0) :
    2 * Real.pi * coherentPeriods lam * Real.tan (Real.pi / N) ≤ 1 := by
  refine S.of_im_pos
    (P := fun lam => 2 * Real.pi * coherentPeriods lam * Real.tan (Real.pi / N) ≤ 1)
    (fun lam h1 => by rwa [coherentPeriods_conj] at h1) (fun {lam v} h him => ?_) h him
  have h1 := S.tan_le h.toIsRelaxationMode him
  have h2 := neg_pos.2 (S.re_neg h.toIsRelaxationMode him.ne')
  rw [S.abs_windingNumber_eq_one h him, mul_one, le_div_iff₀ him] at h1
  have h3 := Real.pi_pos
  rw [coherentPeriods, abs_of_pos him]
  have e1 : 2 * Real.pi * (lam.im / (2 * Real.pi * -lam.re)) * Real.tan (Real.pi / N)
      = Real.tan (Real.pi / N) * lam.im / -lam.re := by
    field_simp
  rwa [e1, div_le_one h2]

/-- **The cost of every clock on a single cycle**: the entropy produced in one period of the slowest
mode is at least `4π² 𝒩 e^{-1/𝒩}`, for any number of states and arbitrary rates. -/
theorem exp_mul_coherentPeriods_le (h : IsSlowestMode S.rates lam v) (him : lam.im ≠ 0) :
    Real.exp (-(coherentPeriods lam)⁻¹) * (4 * Real.pi ^ 2 * coherentPeriods lam)
      ≤ S.entropyPerPeriod lam := by
  refine S.of_im_pos (P := fun lam => Real.exp (-(coherentPeriods lam)⁻¹)
    * (4 * Real.pi ^ 2 * coherentPeriods lam) ≤ S.entropyPerPeriod lam)
    (fun lam h1 => by rwa [coherentPeriods_conj, entropyPerPeriod_conj] at h1)
    (fun {lam v} h him => ?_) h him
  have h1 := S.exp_mul_sq_im_le h.toIsRelaxationMode him
  rw [S.abs_windingNumber_eq_one h him, mul_one] at h1
  refine S.coherentPeriods_le_of_sq_le him.ne' (S.re_neg h.toIsRelaxationMode him.ne') ?_
  convert h1 using 4
  rw [coherentPeriods, abs_of_pos him, inv_div]
  ring

/-- **The cost of coherence.** If the slowest mode of a single cycle oscillates coherently for
`𝒩 ≥ 1` periods, at least the entropy `4π² 𝒩` is produced in every period, for any number of
states and arbitrary rates. -/
theorem cost_of_coherence (h : IsSlowestMode S.rates lam v) (hc : 1 ≤ coherentPeriods lam) :
    4 * Real.pi ^ 2 * coherentPeriods lam ≤ S.entropyPerPeriod lam := by
  have him : lam.im ≠ 0 := fun h0 => by
    rw [coherentPeriods, h0, abs_zero, zero_div] at hc
    exact hc.not_gt one_pos
  refine S.of_im_pos (P := fun lam => 1 ≤ coherentPeriods lam →
    4 * Real.pi ^ 2 * coherentPeriods lam ≤ S.entropyPerPeriod lam)
    (fun lam h1 => by rwa [coherentPeriods_conj, entropyPerPeriod_conj] at h1)
    (fun {lam v} h him hc => ?_) h him hc
  exact S.coherentPeriods_le_entropyPerPeriod h.toIsRelaxationMode him
    (by rwa [S.abs_windingNumber_eq_one h him])

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle
