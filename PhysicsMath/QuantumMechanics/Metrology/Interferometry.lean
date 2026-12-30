module

public import PhysicsMath.Mathematics.FisherInformation
public import PhysicsMath.Mathematics.GaussianFisher
public import PhysicsMath.Optics.QuantumOptics.BeamSplitter
public import PhysicsMath.Optics.QuantumOptics.CoherentStates
public import PhysicsMath.Optics.QuantumOptics.PhotonStatistics
public import PhysicsMath.Optics.QuantumOptics.SqueezedStates

/-!
# Measuring a phase or a displacement with light

In a balanced Mach–Zehnder interferometer one photon carries the Fisher information one about the
phase, so `N` independent photons give `Δφ ≥ 1/√N`: the shot noise limit. Measuring a quadrature of
coherent light gives at the best phase the information `4 Var n = 4|α|²`. A displacement of the
squeezed vacuum is found from its position with the variance `s²ℓ²/2`, where `s = e^r`: the error is
`e^r` times that of the vacuum, smaller for `r < 0` (Caves).

## Physical assumptions
Those of the optics files used: the beam splitter and phase shifter matrices, the states of the
oscillator, and the Born rule for the photon ports and for the position. The photons in the
interferometer are independent.

## Main results
- `machZehnder_fisherInformation`, `machZehnder_inv_le_variance`
- `coherentState_fisherInformation`
- `squeezedVacuum_fisherInformation`, `squeezedVacuum_mean_and_variance`

## Not covered
Entangled photons, squeezed light in the second port of the interferometer, losses.

## References
- C. M. Caves, *Quantum-mechanical noise in an interferometer*, Phys. Rev. D 23, 1693 (1981)
- V. Giovannetti, S. Lloyd, L. Maccone, *Quantum-Enhanced Measurements: Beating the Standard
  Quantum Limit*, Science 306, 1330 (2004)
-/

@[expose] public section

open Finset Matrix MeasureTheory Real
open scoped Topology ComplexConjugate

namespace PhysicsMath.QuantumMechanics.Metrology

open Mathematics Optics.QuantumOptics HarmonicOscillator

/-! ### The interferometer -/

/-- The probabilities of the two output ports of the Mach–Zehnder interferometer with the phase `φ`
for one photon that enters port `0`. -/
noncomputable def machZehnderDistribution (φ : ℝ) (x : Fin 2) : ℝ :=
  ‖((balancedSplitter.1 * (phaseShifter φ).1 * balancedSplitter.1) *ᵥ Pi.single 0 1) x‖ ^ 2

private theorem machZehnderDistribution_zero (φ : ℝ) :
    machZehnderDistribution φ 0 = (1 - cos φ) / 2 := (machZehnder_prob φ).1

private theorem machZehnderDistribution_one (φ : ℝ) :
    machZehnderDistribution φ 1 = (1 + cos φ) / 2 := (machZehnder_prob φ).2

/-- The derivatives of the probabilities with respect to the phase. -/
noncomputable def machZehnderDeriv (φ : ℝ) : Fin 2 → ℝ := ![sin φ / 2, -sin φ / 2]

theorem hasDerivAt_machZehnderDistribution (φ : ℝ) (x : Fin 2) :
    HasDerivAt (fun t => machZehnderDistribution t x) (machZehnderDeriv φ x) φ := by
  fin_cases x
  · change HasDerivAt (fun t => machZehnderDistribution t 0) (sin φ / 2) φ
    simp only [machZehnderDistribution_zero]
    exact (((hasDerivAt_cos φ).const_sub 1).div_const 2).congr_deriv (by rw [neg_neg])
  · change HasDerivAt (fun t => machZehnderDistribution t 1) (-sin φ / 2) φ
    simp only [machZehnderDistribution_one]
    exact ((hasDerivAt_cos φ).const_add 1).div_const 2

theorem isFisherTangent_machZehnder (φ : ℝ) :
    IsFisherTangent (machZehnderDistribution φ) (machZehnderDeriv φ) :=
  isFisherTangent_of_hasDerivAt (p := machZehnderDistribution)
    (.of_forall fun _ _ => sq_nonneg _)
    (.of_forall fun t => by
      rw [Fin.sum_univ_two, machZehnderDistribution_zero, machZehnderDistribution_one]
      ring)
    (hasDerivAt_machZehnderDistribution φ)

/-- **One photon gives the information one** about the phase, at every phase with `sin φ ≠ 0`. -/
theorem machZehnder_fisherInformation {φ : ℝ} (h : sin φ ≠ 0) :
    fisherInformation (machZehnderDistribution φ) (machZehnderDeriv φ) = 1 := by
  have h1 : (1 - cos φ) * (1 + cos φ) = sin φ ^ 2 := by
    rw [sin_sq]
    ring
  have hm : 1 - cos φ ≠ 0 := fun h0 => pow_ne_zero 2 h (by rw [← h1, h0, zero_mul])
  have hp : 1 + cos φ ≠ 0 := fun h0 => pow_ne_zero 2 h (by rw [← h1, h0, mul_zero])
  rw [fisherInformation, Fin.sum_univ_two, machZehnderDistribution_zero,
    machZehnderDistribution_one]
  change (sin φ / 2) ^ 2 / ((1 - cos φ) / 2) + (-sin φ / 2) ^ 2 / ((1 + cos φ) / 2) = 1
  field_simp
  linear_combination -2 * h1

/-- **The shot noise limit**: an unbiased estimate of the phase from the counts of `N` independent
photons has a variance of at least `1/N`. -/
theorem machZehnder_inv_le_variance {N : ℕ} {φ : ℝ} (h : sin φ ≠ 0) {est : (Fin N → Fin 2) → ℝ}
    (hest : ∀ᶠ t in 𝓝 φ, ∑ x, (∏ k, machZehnderDistribution t (x k)) * est x = t) :
    (N : ℝ)⁻¹ ≤ outcomeVariance (fun x => ∏ k, machZehnderDistribution φ (x k)) est := by
  obtain ⟨_, hle⟩ := inv_sum_fisherInformation_le_variance
    (p := fun t (_ : Fin N) => machZehnderDistribution t)
    (fun _ => isFisherTangent_machZehnder φ)
    (fun _ y => hasDerivAt_machZehnderDistribution φ y) hest
  simpa [machZehnder_fisherInformation h] using hle

/-! ### Homodyne measurement of coherent light -/

variable (o : Oscillator)

private theorem norm_sq_coherentState_eq_gaussianDensity (α : ℂ) (x : ℝ) :
    ‖coherentState o α x‖ ^ 2 = gaussianDensity (√2 * o.length * α.re) o.length x :=
  norm_sq_coherentState_apply o α x

/-- **Coherent light in the phase `θ`**: the density of the quadrature has a derivative `dp` with
respect to `θ`, and `∫ dp²/p = 4 (Im α e^{-iθ})²`. This is at most `4 Var n = 4|α|²`, and equal to
it at the phase where the mean of the quadrature vanishes. -/
theorem coherentState_fisherInformation (α : ℂ) (θ : ℝ) :
    ∃ dp : ℝ → ℝ,
      (∀ x, HasDerivAt
        (fun t : ℝ => ‖coherentState o (α * Complex.exp (-(t * Complex.I))) x‖ ^ 2) (dp x) θ) ∧
      ∫ x, dp x ^ 2 / ‖coherentState o (α * Complex.exp (-(θ * Complex.I))) x‖ ^ 2
        = 4 * (α * Complex.exp (-(θ * Complex.I))).im ^ 2 ∧
      4 * (α * Complex.exp (-(θ * Complex.I))).im ^ 2
        ≤ 4 * photonVariance (coherentStatistics α) ∧
      ((α * Complex.exp (-(θ * Complex.I))).re = 0 →
        4 * (α * Complex.exp (-(θ * Complex.I))).im ^ 2
          = 4 * photonVariance (coherentStatistics α)) := by
  set β : ℝ → ℂ := fun t => α * Complex.exp (-(t * Complex.I)) with hβ
  have hnorm : (β θ).re ^ 2 + (β θ).im ^ 2 = ‖α‖ ^ 2 := by
    have h : ‖β θ‖ = ‖α‖ := by
      rw [hβ, norm_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [← h, Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hd : HasDerivAt β (β θ * -Complex.I) θ := by
    have h := (((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I).neg.cexp).const_mul α
    refine h.congr_deriv ?_
    simp only [hβ, id_eq, Pi.neg_apply, Complex.ofReal_one]
    ring
  have hre : HasDerivAt (fun t => (β t).re) (β θ).im θ := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hd
    refine h.congr_deriv ?_
    simp [Complex.mul_re]
  set μ : ℝ → ℝ := fun t => √2 * o.length * (β t).re with hμ
  have hμd : HasDerivAt μ (√2 * o.length * (β θ).im) θ := hre.const_mul _
  refine ⟨fun x => gaussianDensity (μ θ) o.length x
    * (2 * (x - μ θ) / o.length ^ 2 * (√2 * o.length * (β θ).im)), fun x => ?_, ?_, ?_, ?_⟩
  · have h : (fun t => ‖coherentState o (β t) x‖ ^ 2)
        = fun t => gaussianDensity (μ t) o.length x :=
      funext fun t => norm_sq_coherentState_eq_gaussianDensity o (β t) x
    change HasDerivAt (fun t => ‖coherentState o (β t) x‖ ^ 2) _ θ
    rw [h]
    exact hasDerivAt_gaussianDensity hμd x
  · change ∫ x, _ / ‖coherentState o (β θ) x‖ ^ 2 = 4 * (β θ).im ^ 2
    simp only [norm_sq_coherentState_eq_gaussianDensity]
    rw [integral_gaussianDensity_fisher o.length_pos, mul_pow, mul_pow, sq_sqrt zero_le_two]
    have := o.length_pos.ne'
    field_simp
    ring
  · rw [photonVariance_coherentStatistics, ← hnorm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) zero_le_four
  · intro h
    change (β θ).re = 0 at h
    rw [photonVariance_coherentStatistics, ← hnorm, h, zero_pow two_ne_zero, zero_add]

/-! ### Displacements of the squeezed vacuum -/

private theorem norm_sq_squeezedVacuum (s : ℝ) (hs : 0 < s) (x : ℝ) :
    ‖squeezedVacuum o s hs x‖ ^ 2 = gaussianDensity 0 (s * o.length) x := by
  have hpos : 0 < √π * (s * o.length) :=
    mul_pos (sqrt_pos.mpr pi_pos) (mul_pos hs o.length_pos)
  rw [squeezedVacuum, groundState_apply, length_squeezedOscillator, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _), ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le, mul_pow,
    inv_pow, sq_sqrt hpos.le, gaussianDensity, sub_zero, ← exp_natCast_mul]
  have := o.length_pos.ne'
  have := hs.ne'
  congr 2
  push_cast
  field_simp

/-- **The information about a displacement** `θ` of the squeezed vacuum with the width `s ℓ` is
`2/(sℓ)²`; for the vacuum, `s = 1`, it is `2/ℓ²`. -/
theorem squeezedVacuum_fisherInformation (s : ℝ) (hs : 0 < s) (θ : ℝ) :
    ∃ dp : ℝ → ℝ,
      (∀ x, HasDerivAt (fun t => ‖squeezedVacuum o s hs (x - t)‖ ^ 2) (dp x) θ) ∧
      ∫ x, dp x ^ 2 / ‖squeezedVacuum o s hs (x - θ)‖ ^ 2 = 2 / (s * o.length) ^ 2 := by
  have hw : 0 < s * o.length := mul_pos hs o.length_pos
  have h : ∀ x t, ‖squeezedVacuum o s hs (x - t)‖ ^ 2 = gaussianDensity t (s * o.length) x := by
    intro x t
    rw [norm_sq_squeezedVacuum, gaussianDensity, gaussianDensity, sub_zero]
  refine ⟨fun x => gaussianDensity θ (s * o.length) x * (2 * (x - θ) / (s * o.length) ^ 2 * 1),
    fun x => ?_, ?_⟩
  · simp only [h]
    exact hasDerivAt_gaussianDensity (hasDerivAt_id θ) x
  · simp only [h]
    rw [integral_gaussianDensity_fisher hw, one_pow, one_div_div]

/-- **The position reaches the bound**: after the displacement `θ` its mean is `θ` and its variance
`(sℓ)²/2`, the inverse of the information. With `s = e^r` the error of `θ` is `e^r` times that of
the vacuum. -/
theorem squeezedVacuum_mean_and_variance (s : ℝ) (hs : 0 < s) (θ : ℝ) :
    ∫ x, x * ‖squeezedVacuum o s hs (x - θ)‖ ^ 2 = θ ∧
      ∫ x, (x - θ) ^ 2 * ‖squeezedVacuum o s hs (x - θ)‖ ^ 2 = (s * o.length) ^ 2 / 2 := by
  have hw : 0 < s * o.length := mul_pos hs o.length_pos
  have h : ∀ x, ‖squeezedVacuum o s hs (x - θ)‖ ^ 2 = gaussianDensity θ (s * o.length) x := by
    intro x
    rw [norm_sq_squeezedVacuum, gaussianDensity, gaussianDensity, sub_zero]
  simp only [h]
  exact ⟨integral_mul_gaussianDensity hw θ, integral_sq_sub_mul_gaussianDensity hw θ⟩

end PhysicsMath.QuantumMechanics.Metrology
