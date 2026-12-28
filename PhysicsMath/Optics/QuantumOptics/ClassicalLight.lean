module

public import PhysicsMath.Optics.QuantumOptics.PhotonStatistics

/-!
# Mixtures of coherent states have at least the fluctuations of a Poisson distribution

If light is a mixture of coherent states with a probability measure `μ` on the amplitudes, then the
photon number has `⟨n⟩ = ∫ |α|² dμ` and `⟨n(n-1)⟩ = ∫ |α|⁴ dμ`, so that the variance exceeds the
mean by the variance of `|α|²`.

## Physical input
That "classical light" is light whose distribution of Glauber and Sudarshan is a probability
measure `μ`; its photon statistics are the average of those of the coherent states
(`IsCoherentMixture`). No new postulate.

## Main results
- `IsCoherentMixture.integral_sq`, `IsCoherentMixture.integral_fourth`: the moments of `|α|²`
- `IsCoherentMixture.photonVariance_sub_mean`: `Var n - ⟨n⟩ = ∫ (|α|² - ⟨n⟩)² dμ`
- `IsCoherentMixture.one_le_secondOrderCoherence`: `g² ≥ 1`
- `IsCoherentMixture.photonVariance_eq_mean_iff`
- `not_isCoherentMixture_of_coherence_lt_one`, `not_isCoherentMixture_numberStatistics`

## Not covered
Distributions of Glauber and Sudarshan that are not measures; that every state of the mode can be
represented by such a distribution.

## References
- E. C. G. Sudarshan, *Equivalence of semiclassical and quantum mechanical descriptions of
  statistical light beams*, Phys. Rev. Lett. 10, 277 (1963)
- R. J. Glauber, *Coherent and incoherent states of the radiation field*,
  Phys. Rev. 131, 2766 (1963)
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PhysicsMath.Optics.QuantumOptics

/-- The photon statistics `P` are those of the mixture of coherent states with the distribution
`μ` of the amplitude `α`: `p n = ∫ e^{-|α|²} |α|^{2n}/n! dμ(α)`. -/
def IsCoherentMixture (P : PhotonStatistics) (μ : Measure ℂ) : Prop :=
  ∀ n, P.prob n = ∫ α, (coherentStatistics α).prob n ∂μ

namespace IsCoherentMixture

variable {P : PhotonStatistics} {μ : Measure ℂ} [IsProbabilityMeasure μ]

private theorem prob_le_one (Q : PhotonStatistics) (n : ℕ) : Q.prob n ≤ 1 :=
  le_hasSum Q.hasSum_prob n fun m _ => Q.prob_nonneg m

private theorem integrable_prob (μ : Measure ℂ) [IsFiniteMeasure μ] (n : ℕ) :
    Integrable (fun α => (coherentStatistics α).prob n) μ := by
  refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun α => ?_)
  · change AEStronglyMeasurable
      (fun α : ℂ => Real.exp (-‖α‖ ^ 2) * (‖α‖ ^ 2) ^ n / n.factorial) μ
    exact (by fun_prop : Continuous fun α : ℂ =>
      Real.exp (-‖α‖ ^ 2) * (‖α‖ ^ 2) ^ n / n.factorial).aestronglyMeasurable
  · rw [Real.norm_of_nonneg ((coherentStatistics α).prob_nonneg n)]
    exact prob_le_one _ n

/-- Averaging the moments `n(n-1)⋯(n-k+1)` of the coherent states gives `∫ |α|^{2k} dμ`. -/
private theorem lintegral_moment (h : IsCoherentMixture P μ) (k : ℕ) :
    ∫⁻ α, ENNReal.ofReal ((‖α‖ ^ 2) ^ k) ∂μ
      = ∑' n : ℕ, ENNReal.ofReal (n.descFactorial k * P.prob n) := by
  have hpt : ∀ α : ℂ, ENNReal.ofReal ((‖α‖ ^ 2) ^ k)
      = ∑' n : ℕ, ENNReal.ofReal (n.descFactorial k * (coherentStatistics α).prob n) := by
    intro α
    have hs := (Mathematics.hasSum_descFactorial_mul_pow_div_factorial (‖α‖ ^ 2) k).mul_left
      (Real.exp (-‖α‖ ^ 2))
    rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hs
    have hs' : HasSum (fun n : ℕ => (n.descFactorial k : ℝ) * (coherentStatistics α).prob n)
        ((‖α‖ ^ 2) ^ k) := by
      refine hs.congr_fun fun n => ?_
      change _ * (Real.exp (-‖α‖ ^ 2) * (‖α‖ ^ 2) ^ n / n.factorial) = _
      ring
    rw [← hs'.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (Nat.cast_nonneg _) ((coherentStatistics α).prob_nonneg n))
      hs'.summable]
  simp only [hpt]
  rw [lintegral_tsum fun n => ?_]
  · refine tsum_congr fun n => ?_
    rw [h n, ← ofReal_integral_eq_lintegral_ofReal ((integrable_prob μ n).const_mul _)
      (Filter.Eventually.of_forall fun α =>
        mul_nonneg (Nat.cast_nonneg _) ((coherentStatistics α).prob_nonneg n)),
      integral_const_mul]
  · exact (integrable_prob μ n).aemeasurable.const_mul _ |>.ennreal_ofReal

private theorem integrable_and_integral (h : IsCoherentMixture P μ) (k : ℕ) {m : ℝ}
    (hm : HasSum (fun n : ℕ => (n.descFactorial k : ℝ) * P.prob n) m) :
    Integrable (fun α : ℂ => (‖α‖ ^ 2) ^ k) μ ∧ ∫ α, (‖α‖ ^ 2) ^ k ∂μ = m := by
  have hnn : ∀ n : ℕ, 0 ≤ (n.descFactorial k : ℝ) * P.prob n :=
    fun n => mul_nonneg (Nat.cast_nonneg _) (P.prob_nonneg n)
  have hm0 : 0 ≤ m := hm.nonneg hnn
  have hl : ∫⁻ α, ENNReal.ofReal ((‖α‖ ^ 2) ^ k) ∂μ = ENNReal.ofReal m := by
    rw [lintegral_moment h, ← hm.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hm.summable]
  have hc : Continuous fun α : ℂ => (‖α‖ ^ 2) ^ k := by fun_prop
  have hpos : 0 ≤ᵐ[μ] fun α : ℂ => (‖α‖ ^ 2) ^ k :=
    Filter.Eventually.of_forall fun α => by positivity
  have hi : Integrable (fun α : ℂ => (‖α‖ ^ 2) ^ k) μ := by
    refine ⟨hc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hpos, hl]
    exact ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hpos hc.aestronglyMeasurable, hl,
    ENNReal.toReal_ofReal hm0]

/-- `⟨n⟩ = ∫ |α|² dμ`, and `|α|²` is integrable. -/
theorem integral_sq (h : IsCoherentMixture P μ) :
    Integrable (fun α : ℂ => ‖α‖ ^ 2) μ ∧ ∫ α, ‖α‖ ^ 2 ∂μ = meanPhotonNumber P := by
  have hm : HasSum (fun n : ℕ => (n.descFactorial 1 : ℝ) * P.prob n) (meanPhotonNumber P) := by
    simp only [Nat.descFactorial_one]
    exact (summable_mean P).hasSum
  simpa only [pow_one] using integrable_and_integral h 1 hm

/-- `⟨n(n-1)⟩ = ∫ |α|⁴ dμ`, and `|α|⁴` is integrable. -/
theorem integral_fourth (h : IsCoherentMixture P μ) :
    Integrable (fun α : ℂ => (‖α‖ ^ 2) ^ 2) μ ∧ ∫ α, (‖α‖ ^ 2) ^ 2 ∂μ = pairMoment P := by
  have hs : Summable fun n : ℕ => (n : ℝ) * (n - 1) * P.prob n :=
    (P.summable_sq.sub (summable_mean P)).congr fun n => by ring
  have hm : HasSum (fun n : ℕ => (n.descFactorial 2 : ℝ) * P.prob n) (pairMoment P) := by
    simp only [Nat.cast_descFactorial_two]
    exact hs.hasSum
  exact integrable_and_integral h 2 hm

/-- **The excess of the variance over the mean** is the variance of `|α|²`:
`Var n - ⟨n⟩ = ∫ (|α|² - ⟨n⟩)² dμ`. -/
theorem photonVariance_sub_mean (h : IsCoherentMixture P μ) :
    photonVariance P - meanPhotonNumber P
      = ∫ α, (‖α‖ ^ 2 - meanPhotonNumber P) ^ 2 ∂μ := by
  obtain ⟨h1, e1⟩ := h.integral_sq
  obtain ⟨h2, e2⟩ := h.integral_fourth
  set m := meanPhotonNumber P with hm
  have hpt : (fun α : ℂ => (‖α‖ ^ 2 - m) ^ 2)
      = fun α => (‖α‖ ^ 2) ^ 2 - 2 * m * ‖α‖ ^ 2 + m ^ 2 := by
    funext α
    ring
  have h1' : Integrable (fun α : ℂ => 2 * m * ‖α‖ ^ 2) μ := h1.const_mul _
  have h21 : Integrable (fun α : ℂ => (‖α‖ ^ 2) ^ 2 - 2 * m * ‖α‖ ^ 2) μ := h2.sub h1'
  rw [hpt, integral_add h21 (integrable_const _), integral_sub h2 h1', integral_const_mul,
    integral_const, probReal_univ, one_smul, e1, e2, photonVariance_eq, ← hm]
  ring

/-- **Classical light is not sub-Poissonian**: `Var n ≥ ⟨n⟩`. -/
theorem meanPhotonNumber_le_photonVariance (h : IsCoherentMixture P μ) :
    meanPhotonNumber P ≤ photonVariance P := by
  have := h.photonVariance_sub_mean
  have h0 : 0 ≤ ∫ α, (‖α‖ ^ 2 - meanPhotonNumber P) ^ 2 ∂μ :=
    integral_nonneg fun α => sq_nonneg _
  linarith

/-- **Classical light has `g² ≥ 1`**, unless it is the vacuum. -/
theorem one_le_secondOrderCoherence (h : IsCoherentMixture P μ) (hm : meanPhotonNumber P ≠ 0) :
    1 ≤ secondOrderCoherence P := by
  have hle := h.meanPhotonNumber_le_photonVariance
  rw [photonVariance_eq] at hle
  have hpos : 0 < meanPhotonNumber P ^ 2 := by positivity
  rw [secondOrderCoherence, le_div_iff₀ hpos]
  linarith

/-- **The variance equals the mean exactly if the intensity does not fluctuate**: `|α|²` is
constant almost everywhere. -/
theorem photonVariance_eq_mean_iff (h : IsCoherentMixture P μ) :
    photonVariance P = meanPhotonNumber P ↔ ∃ I : ℝ, ∀ᵐ α ∂μ, ‖α‖ ^ 2 = I := by
  obtain ⟨h1, e1⟩ := h.integral_sq
  obtain ⟨h2, -⟩ := h.integral_fourth
  set m := meanPhotonNumber P with hm
  have hint : Integrable (fun α : ℂ => (‖α‖ ^ 2 - m) ^ 2) μ := by
    refine ((h2.sub (h1.const_mul (2 * m))).add (integrable_const (m ^ 2))).congr
      (Filter.Eventually.of_forall fun α => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [← sub_eq_zero, h.photonVariance_sub_mean, ← hm,
    integral_eq_zero_iff_of_nonneg (fun α => sq_nonneg _) hint]
  constructor
  · intro h0
    refine ⟨m, h0.mono fun α hα => ?_⟩
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hα)
  · rintro ⟨I, hI⟩
    have hmI : m = I := by
      rw [← e1, integral_congr_ae hI, integral_const, probReal_univ, one_smul]
    filter_upwards [hI] with α hα
    rw [Pi.zero_apply, hα, hmI, sub_self, zero_pow two_ne_zero]

end IsCoherentMixture

/-- **A state with `g² < 1` is not a mixture of coherent states.** -/
theorem not_isCoherentMixture_of_coherence_lt_one {P : PhotonStatistics}
    (hm : meanPhotonNumber P ≠ 0) (hg : secondOrderCoherence P < 1) (μ : Measure ℂ)
    [IsProbabilityMeasure μ] : ¬IsCoherentMixture P μ :=
  fun h => not_le.mpr hg (h.one_le_secondOrderCoherence hm)

/-- **A number state is not a mixture of coherent states**; in particular a single photon is not
classical light. -/
theorem not_isCoherentMixture_numberStatistics {N : ℕ} (hN : N ≠ 0) (μ : Measure ℂ)
    [IsProbabilityMeasure μ] : ¬IsCoherentMixture (numberStatistics N) μ := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  refine not_isCoherentMixture_of_coherence_lt_one
    (by rwa [meanPhotonNumber_numberStatistics]) ?_ μ
  rw [secondOrderCoherence_numberStatistics hN, sub_lt_self_iff]
  exact one_div_pos.mpr (lt_of_le_of_ne (Nat.cast_nonneg _) hN'.symm)

end PhysicsMath.Optics.QuantumOptics
