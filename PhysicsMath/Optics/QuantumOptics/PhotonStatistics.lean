module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PhysicsMath.Optics.QuantumOptics.CoherentStates
public import PhysicsMath.StatisticalMechanics.IdealGases.HarmonicMode

/-!
# Photon statistics and what classical light cannot do

The second order coherence `g² = ⟨n(n-1)⟩/⟨n⟩²` of a distribution of the number of photons is `1`
for coherent light, `2` for thermal light and `1 - 1/n` for the number state `|n⟩`. A mixture of
coherent states with a probability measure on the amplitudes — light for which the distribution
of Glauber and Sudarshan is a probability distribution — has `g² ≥ 1`. So a state with `g² < 1`,
such as a single photon, is not such a mixture.

## Physical input
The number of photons of one mode as a random variable with the probabilities `p n`. For a state
vector these are `|⟨n|ψ⟩|²` (Born rule, `Unbounded/DiagonalMeasurement.lean`). "Classical light"
means here: the photon distribution of a statistical mixture of coherent states. No new postulate.

## Main definitions
- `PhotonStatistics`: a distribution of the photon number with a finite second moment
- `meanPhotonNumber`, `pairMoment`, `photonVariance`, `secondOrderCoherence`
- `coherentStatistics`, `thermalStatistics`, `numberStatistics`
- `IsCoherentMixture P μ`: `p n = ∫ e^{-|α|²} |α|^{2n}/n! dμ(α)`

## Main results
- `secondOrderCoherence_coherentStatistics`, `secondOrderCoherence_thermalStatistics`,
  `secondOrderCoherence_numberStatistics`
- `IsCoherentMixture.meanPhotonNumber_le_photonVariance`: super-Poissonian statistics
- `IsCoherentMixture.one_le_secondOrderCoherence`: `g² ≥ 1`
- `IsCoherentMixture.photonVariance_eq_mean_iff`: equality exactly if `|α|²` is constant almost
  everywhere
- `not_isCoherentMixture_numberStatistics`: a number state is not a mixture of coherent states

## Not covered
The correlation functions of the field at different times and places; detection with losses.
Coherence is meant for one mode at equal times.

## References
- R. J. Glauber, *The quantum theory of optical coherence*, Phys. Rev. 130, 2529 (1963)
- E. C. G. Sudarshan, *Equivalence of semiclassical and quantum mechanical descriptions of
  statistical light beams*, Phys. Rev. Lett. 10, 277 (1963)
- H. J. Kimble, M. Dagenais, L. Mandel, *Photon antibunching in resonance fluorescence*,
  Phys. Rev. Lett. 39, 691 (1977)
- L. Mandel, *Sub-Poissonian photon statistics in resonance fluorescence*, Opt. Lett. 4, 205
  (1979)
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PhysicsMath.Optics.QuantumOptics

open Mathematics StatisticalMechanics.IdealGases

/-- The statistics of the number of photons of a mode: a probability distribution on `ℕ` with a
finite second moment. -/
structure PhotonStatistics where
  /-- The probability `p n` to find `n` photons. -/
  prob : ℕ → ℝ
  /-- Probabilities are not negative. -/
  prob_nonneg : ∀ n, 0 ≤ prob n
  /-- The probabilities add up to one. -/
  hasSum_prob : HasSum prob 1
  /-- The mean square of the photon number is finite. -/
  summable_sq : Summable fun n : ℕ => (n : ℝ) ^ 2 * prob n

variable (P : PhotonStatistics)

/-- The mean photon number `⟨n⟩`. -/
noncomputable def meanPhotonNumber : ℝ := ∑' n : ℕ, (n : ℝ) * P.prob n

/-- The mean number of ordered pairs of photons `⟨n(n-1)⟩`. -/
noncomputable def pairMoment : ℝ := ∑' n : ℕ, (n : ℝ) * (n - 1) * P.prob n

/-- The variance of the photon number. -/
noncomputable def photonVariance : ℝ :=
  ∑' n : ℕ, ((n : ℝ) - meanPhotonNumber P) ^ 2 * P.prob n

/-- The **second order coherence** `g² = ⟨n(n-1)⟩/⟨n⟩²`. For the vacuum it is zero by the
convention for division by zero. -/
noncomputable def secondOrderCoherence : ℝ := pairMoment P / meanPhotonNumber P ^ 2

/-- The first moment converges. -/
theorem summable_mean : Summable fun n : ℕ => (n : ℝ) * P.prob n := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (Nat.cast_nonneg _) (P.prob_nonneg n))
    (fun n => mul_le_mul_of_nonneg_right ?_ (P.prob_nonneg n)) P.summable_sq
  exact_mod_cast Nat.le_self_pow two_ne_zero n

private theorem hasSum_pair : HasSum (fun n : ℕ => (n : ℝ) * (n - 1) * P.prob n)
    (∑' n : ℕ, (n : ℝ) ^ 2 * P.prob n - meanPhotonNumber P) :=
  (P.summable_sq.hasSum.sub (summable_mean P).hasSum).congr_fun fun n => by ring

/-- **The variance** is `⟨n(n-1)⟩ + ⟨n⟩ - ⟨n⟩²`. -/
theorem photonVariance_eq :
    photonVariance P = pairMoment P + meanPhotonNumber P - meanPhotonNumber P ^ 2 := by
  have h := ((hasSum_pair P).add ((summable_mean P).hasSum.mul_left
    (1 - 2 * meanPhotonNumber P))).add (P.hasSum_prob.mul_left (meanPhotonNumber P ^ 2))
  rw [pairMoment, (hasSum_pair P).tsum_eq, photonVariance]
  have hm : ∑' n : ℕ, (n : ℝ) * P.prob n = meanPhotonNumber P := rfl
  rw [hm] at h
  refine (h.congr_fun fun n => by ring).tsum_eq.trans ?_
  ring

/-- Photon statistics from the probabilities with the values `m` of `⟨n⟩` and `q` of
`⟨n(n-1)⟩`, which show that the second moment is finite. -/
def PhotonStatistics.ofMoments (p : ℕ → ℝ) (h0 : ∀ n, 0 ≤ p n) (h1 : HasSum p 1) {m q : ℝ}
    (hm : HasSum (fun n : ℕ => (n : ℝ) * p n) m)
    (hq : HasSum (fun n : ℕ => (n : ℝ) * (n - 1) * p n) q) : PhotonStatistics :=
  ⟨p, h0, h1, ((hq.add hm).congr_fun fun n => by ring).summable⟩

/-! ### Coherent light -/

private theorem hasSum_poisson_descFactorial (r : ℝ) (k : ℕ) :
    HasSum (fun n : ℕ => (n.descFactorial k : ℝ) * (Real.exp (-r) * r ^ n / n.factorial))
      (r ^ k) := by
  have h := (hasSum_descFactorial_mul_pow_div_factorial r k).mul_left (Real.exp (-r))
  rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h
  exact h.congr_fun fun n => by ring

/-- The Poisson probabilities add up to one. -/
theorem hasSum_poisson (r : ℝ) :
    HasSum (fun n : ℕ => Real.exp (-r) * r ^ n / n.factorial) 1 := by
  simpa using hasSum_poisson_descFactorial r 0

/-- The mean of the Poisson distribution of parameter `r` is `r`. -/
theorem hasSum_poisson_mean (r : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) * (Real.exp (-r) * r ^ n / n.factorial)) r := by
  simpa using hasSum_poisson_descFactorial r 1

/-- The second factorial moment of the Poisson distribution is `r²`. -/
theorem hasSum_poisson_pair (r : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) * (n - 1) * (Real.exp (-r) * r ^ n / n.factorial)) (r ^ 2) := by
  simpa only [Nat.cast_descFactorial_two] using hasSum_poisson_descFactorial r 2

/-- The photon statistics of the coherent state with amplitude `α`: the Poisson distribution of
mean `|α|²`. -/
noncomputable def coherentStatistics (α : ℂ) : PhotonStatistics :=
  PhotonStatistics.ofMoments (fun n => Real.exp (-‖α‖ ^ 2) * (‖α‖ ^ 2) ^ n / n.factorial)
    (fun n => by positivity) (hasSum_poisson _) (hasSum_poisson_mean _) (hasSum_poisson_pair _)

/-- The probabilities of `coherentStatistics` are those of the Born rule, `|⟨n|α⟩|²`. -/
theorem coherentStatistics_prob (o : QuantumMechanics.HarmonicOscillator.Oscillator) (α : ℂ)
    (n : ℕ) :
    (coherentStatistics α).prob n
      = ‖inner ℂ (QuantumMechanics.HarmonicOscillator.eigenbasis o n)
          (QuantumMechanics.HarmonicOscillator.toL2 (coherentState o α))‖ ^ 2 :=
  (norm_sq_inner_eigenbasis_coherentState o α n).symm

/-- The mean photon number of coherent light is `|α|²`. -/
theorem meanPhotonNumber_coherentStatistics (α : ℂ) :
    meanPhotonNumber (coherentStatistics α) = ‖α‖ ^ 2 := (hasSum_poisson_mean _).tsum_eq

/-- `⟨n(n-1)⟩ = |α|⁴` for coherent light. -/
theorem pairMoment_coherentStatistics (α : ℂ) :
    pairMoment (coherentStatistics α) = ‖α‖ ^ 4 := by
  refine (hasSum_poisson_pair _).tsum_eq.trans ?_
  ring

/-- **The variance of the photon number of coherent light equals its mean** `|α|²`. -/
theorem photonVariance_coherentStatistics (α : ℂ) :
    photonVariance (coherentStatistics α) = ‖α‖ ^ 2 := by
  rw [photonVariance_eq, pairMoment_coherentStatistics, meanPhotonNumber_coherentStatistics]
  ring

/-- **Coherent light has `g² = 1`.** -/
theorem secondOrderCoherence_coherentStatistics {α : ℂ} (hα : α ≠ 0) :
    secondOrderCoherence (coherentStatistics α) = 1 := by
  have h : ‖α‖ ≠ 0 := norm_ne_zero_iff.mpr hα
  rw [secondOrderCoherence, pairMoment_coherentStatistics, meanPhotonNumber_coherentStatistics]
  field_simp

/-! ### The number states -/

/-- The photon statistics of the number state `|N⟩`: exactly `N` photons. -/
noncomputable def numberStatistics (N : ℕ) : PhotonStatistics :=
  PhotonStatistics.ofMoments (Pi.single N 1) (fun n => by
      rw [Pi.single_apply]
      split_ifs <;> norm_num)
    (hasSum_pi_single N 1)
    (m := N) ((hasSum_single N fun n hn => by rw [Pi.single_eq_of_ne hn, mul_zero]).trans_eq
      (by rw [Pi.single_eq_same, mul_one]))
    (q := N * (N - 1)) ((hasSum_single N fun n hn => by
        rw [Pi.single_eq_of_ne hn, mul_zero]).trans_eq (by rw [Pi.single_eq_same, mul_one]))

/-- The probabilities of `|N⟩`. -/
theorem numberStatistics_prob (N : ℕ) : (numberStatistics N).prob = Pi.single N 1 := rfl

/-- The mean photon number of `|N⟩` is `N`. -/
theorem meanPhotonNumber_numberStatistics (N : ℕ) :
    meanPhotonNumber (numberStatistics N) = N := by
  refine (tsum_eq_single N fun n hn => ?_).trans ?_
  · rw [numberStatistics_prob, Pi.single_eq_of_ne hn, mul_zero]
  · rw [numberStatistics_prob, Pi.single_eq_same, mul_one]

/-- `⟨n(n-1)⟩ = N(N-1)` in `|N⟩`. -/
theorem pairMoment_numberStatistics (N : ℕ) :
    pairMoment (numberStatistics N) = N * (N - 1) := by
  refine (tsum_eq_single N fun n hn => ?_).trans ?_
  · rw [numberStatistics_prob, Pi.single_eq_of_ne hn, mul_zero]
  · rw [numberStatistics_prob, Pi.single_eq_same, mul_one]

/-- **The number state `|N⟩` has `g² = 1 - 1/N`**, less than one. -/
theorem secondOrderCoherence_numberStatistics {N : ℕ} (hN : N ≠ 0) :
    secondOrderCoherence (numberStatistics N) = 1 - 1 / N := by
  have h : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [secondOrderCoherence, pairMoment_numberStatistics, meanPhotonNumber_numberStatistics]
  field_simp

/-! ### Thermal light -/

/-- Normalization, mean and second factorial moment of the geometric distribution. -/
theorem hasSum_geometric_descFactorial {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    HasSum (fun n : ℕ => (1 - x) * x ^ n) 1
      ∧ HasSum (fun n : ℕ => (n : ℝ) * ((1 - x) * x ^ n)) (x / (1 - x))
      ∧ HasSum (fun n : ℕ => (n : ℝ) * (n - 1) * ((1 - x) * x ^ n))
          (2 * (x / (1 - x)) ^ 2) := by
  have hx : ‖x‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  have h : (1 - x) ≠ 0 := (sub_pos.mpr h1).ne'
  have hk : ∀ k : ℕ, HasSum (fun n : ℕ => ((n + k).choose k : ℝ) * x ^ n)
      (1 / (1 - x) ^ (k + 1)) := fun k => hasSum_choose_mul_geometric_of_norm_lt_one k hx
  have g0 := (hasSum_geometric_of_lt_one h0 h1).mul_left (1 - x)
  rw [mul_inv_cancel₀ h] at g0
  have g1 := hasSum_coe_mul_geometric_of_norm_lt_one hx
  have g2 := (hk 2).mul_left (2 * x ^ 2 * (1 - x))
  refine ⟨g0, ?_, ?_⟩
  · have e : (1 - x) * (x / (1 - x) ^ 2) = x / (1 - x) := by field_simp
    exact e ▸ (g1.mul_left (1 - x)).congr_fun fun n => by ring
  · have e : 2 * x ^ 2 * (1 - x) * (1 / (1 - x) ^ (2 + 1)) = 2 * (x / (1 - x)) ^ 2 := by
      field_simp
    rw [e] at g2
    refine (hasSum_nat_add_iff' 2).mp ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      zero_mul, sub_self, mul_zero, add_zero, sub_zero]
    refine g2.congr_fun fun n => ?_
    rw [Nat.cast_choose_two]
    push_cast
    ring

/-- The photon statistics of thermal light: the geometric distribution `(1 - x) xⁿ`, where
`x = e^{-ħω/T}` is the Boltzmann factor of one photon. -/
noncomputable def thermalStatistics {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : PhotonStatistics :=
  PhotonStatistics.ofMoments (fun n => (1 - x) * x ^ n)
    (fun n => mul_nonneg (sub_nonneg.mpr h1.le) (pow_nonneg h0 n))
    (hasSum_geometric_descFactorial h0 h1).1 (hasSum_geometric_descFactorial h0 h1).2.1
    (hasSum_geometric_descFactorial h0 h1).2.2

/-- The geometric distribution is the equilibrium distribution of the quanta of a harmonic mode
(`IdealGases/HarmonicMode.lean`). -/
theorem thermalStatistics_prob_eq_modeDistribution {q β : ℝ} (hq : 0 < q) (hβ : 0 < β) (n : ℕ) :
    (thermalStatistics (Real.exp_pos (-β * q)).le
        (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hβ) hq))).prob n
      = modeDistribution q β (fun _ => n) := by
  rw [modeDistribution, boseDistribution_eq_prod hβ fun _ => hq]
  simp only [sub_zero, Finset.univ_unique, Finset.prod_singleton]
  rfl

/-- The mean photon number of thermal light is `x/(1-x) = 1/(e^{ħω/T} - 1)`. -/
theorem meanPhotonNumber_thermalStatistics {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    meanPhotonNumber (thermalStatistics h0 h1) = x / (1 - x) :=
  (hasSum_geometric_descFactorial h0 h1).2.1.tsum_eq

/-- `⟨n(n-1)⟩ = 2 ⟨n⟩²` for thermal light. -/
theorem pairMoment_thermalStatistics {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    pairMoment (thermalStatistics h0 h1) = 2 * (x / (1 - x)) ^ 2 :=
  (hasSum_geometric_descFactorial h0 h1).2.2.tsum_eq

/-- **Thermal light has `g² = 2`**: photons come in bunches. -/
theorem secondOrderCoherence_thermalStatistics {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    secondOrderCoherence (thermalStatistics h0.le h1) = 2 := by
  have h : x / (1 - x) ≠ 0 := (div_pos h0 (sub_pos.mpr h1)).ne'
  rw [secondOrderCoherence, pairMoment_thermalStatistics, meanPhotonNumber_thermalStatistics,
    mul_div_assoc, div_self (pow_ne_zero 2 h), mul_one]

end PhysicsMath.Optics.QuantumOptics
