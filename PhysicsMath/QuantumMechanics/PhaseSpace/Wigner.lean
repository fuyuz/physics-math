module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import PhysicsMath.Mathematics.SchwartzShift
public import PhysicsMath.QuantumMechanics.Spectral.Momentum

/-!
# Wigner's function of a particle on the line

For a wave function `ψ`, here a Schwartz function, Wigner's function is
`W_ψ(x, p) = (1/(πħ)) ∫ conj ψ(x+y) ψ(x−y) e^{2ipy/ħ} dy`. It is real, its integral over the
momentum is the probability density `|ψ(x)|²` of the position and its integral over the position
is the density of the momentum, so it behaves like a density in phase space, although it can be
negative (`Moyal.lean`, `Examples.lean`).

## Physical input
The description of the system: the state space of a particle on the line is `L²(ℝ)`, position is
multiplication by `x` and momentum is `-iħ d/dx`, as in `Spectral`. Wigner's function is a
definition; the probabilities come from the Born rule of the library.

## Main definitions
- `crossWigner ħ ψ φ`: the function of a pair of states
- `wigner ħ ψ`

## Main results
- `crossWigner_self`: **Wigner's function is real**
- `integral_wigner_momentum`: `∫ W dp = |ψ(x)|²`
- `integral_wigner_position`: `∫ W dx = |ψ̃(p)|² / (2πħ)`
- `isSpectralBornDistribution_position_wigner`, `isSpectralBornDistribution_momentum_wigner`:
  **the marginals are the densities of position and momentum** of the Born rule
- `abs_wigner_le`: `|W| ≤ ‖ψ‖²/(πħ)`
- `wigner_zero_of_even`, `wigner_zero_of_odd`: at the origin `W = ±‖ψ‖²/(πħ)` (Royer: the
  expectation value of a reflection)

## Not covered
States in `L²` that are not Schwartz functions, mixed states and several dimensions.

## References
- E. Wigner, *On the Quantum Correction For Thermodynamic Equilibrium*, Phys. Rev. 40, 749 (1932),
  doi 10.1103/PhysRev.40.749
- A. Royer, *Wigner function as the expectation value of a parity operator*, Phys. Rev. A 15, 449
  (1977), doi 10.1103/PhysRevA.15.449
-/

@[expose] public section

open MeasureTheory SchwartzMap FourierTransform
open scoped ComplexConjugate SchwartzMap Real ENNReal

namespace PhysicsMath.QuantumMechanics.PhaseSpace

open Mathematics HarmonicOscillator Spectral

variable {ħ : ℝ} (ψ φ : 𝓢(ℝ, ℂ))

/-- The **cross Wigner function** `(1/(πħ)) ∫ conj ψ(x+y) φ(x−y) e^{2ipy/ħ} dy`. -/
noncomputable def crossWigner (ħ : ℝ) (ψ φ : 𝓢(ℝ, ℂ)) (x p : ℝ) : ℂ :=
  ((π * ħ)⁻¹ : ℝ) * ∫ y, pairKernel ψ φ x y * Complex.exp ((2 * p * y / ħ : ℝ) * Complex.I)

/-- **Wigner's function** of the wave function `ψ`. It is real (`crossWigner_self`). -/
noncomputable def wigner (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x p : ℝ) : ℝ := (crossWigner ħ ψ ψ x p).re

/-- The wave function in momentum space, `ψ̃(p) = ∫ e^{-ipv/ħ} ψ(v) dv`, without the factor
`(2πħ)^{-1/2}`. -/
noncomputable def momentumWave (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (p : ℝ) : ℂ :=
  ∫ v, Complex.exp ((-(p * v / ħ) : ℝ) * Complex.I) * ψ v

/-- `ψ̃(p)` is Mathlib's Fourier transform at the wave number `p/(2πħ)`. -/
theorem momentumWave_eq_fourier (ħ p : ℝ) :
    momentumWave ħ ψ p = (𝓕 ψ : 𝓢(ℝ, ℂ)) (p / (2 * π * ħ)) := by
  rw [momentumWave, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  funext v
  rw [smul_eq_mul]
  congr 4
  have := Real.pi_ne_zero
  field_simp

/-- The cross Wigner function is a Fourier transform in `y`. -/
theorem crossWigner_eq_fourier (ħ x p : ℝ) :
    crossWigner ħ ψ φ x p
      = ((π * ħ)⁻¹ : ℝ) * (𝓕 (pairKernel ψ φ x) : 𝓢(ℝ, ℂ)) (-(π * ħ)⁻¹ * p) := by
  rw [crossWigner, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  congr 1
  funext y
  rw [smul_eq_mul, mul_comm]
  congr 3
  have := Real.pi_ne_zero
  field_simp

/-- Exchanging the two states conjugates the cross Wigner function. -/
theorem conj_crossWigner (ħ x p : ℝ) :
    conj (crossWigner ħ ψ φ x p) = crossWigner ħ φ ψ x p := by
  rw [crossWigner, crossWigner, map_mul, Complex.conj_ofReal, ← integral_conj,
    ← integral_neg_eq_self]
  congr 1
  congr 1
  funext y
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, pairKernel_apply,
    pairKernel_apply, map_mul, Complex.conj_conj, ← sub_eq_add_neg, sub_neg_eq_add, mul_comm
    (ψ (x - y))]
  congr 2
  push_cast
  ring

/-- **Wigner's function is real.** -/
theorem crossWigner_self (ħ x p : ℝ) : crossWigner ħ ψ ψ x p = (wigner ħ ψ x p : ℂ) :=
  (Complex.conj_eq_iff_re.mp (conj_crossWigner ψ ψ ħ x p)).symm

/-- The cross Wigner function is integrable in the momentum. -/
theorem integrable_crossWigner (hħ : ħ ≠ 0) (x : ℝ) :
    Integrable fun p => crossWigner ħ ψ φ x p := by
  simp only [crossWigner_eq_fourier]
  refine (Integrable.comp_mul_left' (𝓕 (pairKernel ψ φ x) : 𝓢(ℝ, ℂ)).integrable ?_).const_mul _
  exact neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero Real.pi_ne_zero hħ))

/-- Wigner's function is integrable in the momentum. -/
theorem integrable_wigner (hħ : ħ ≠ 0) (x : ℝ) : Integrable fun p => wigner ħ ψ x p :=
  (integrable_crossWigner ψ ψ hħ x).re

/-- The integral of the cross Wigner function over the momentum. -/
theorem integral_crossWigner_momentum (hħ : 0 < ħ) (x : ℝ) :
    ∫ p, crossWigner ħ ψ φ x p = conj (ψ x) * φ x := by
  have ha : 0 < π * ħ := mul_pos Real.pi_pos hħ
  simp only [crossWigner_eq_fourier]
  rw [integral_const_mul,
    Measure.integral_comp_mul_left (fun ξ => (𝓕 (pairKernel ψ φ x) : 𝓢(ℝ, ℂ)) ξ),
    inv_neg, inv_inv, abs_neg, abs_of_pos ha, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, inv_mul_cancel₀ ha.ne', Complex.ofReal_one, one_mul]
  have h : (𝓕⁻ (𝓕 (pairKernel ψ φ x)) : 𝓢(ℝ, ℂ)) 0 = pairKernel ψ φ x 0 := by
    rw [FourierTransform.fourierInv_fourier_eq]
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at h
  simpa using h

/-- **The marginal in the momentum**: `∫ W(x, p) dp = |ψ(x)|²`. -/
theorem integral_wigner_momentum (hħ : 0 < ħ) (x : ℝ) :
    ∫ p, wigner ħ ψ x p = ‖ψ x‖ ^ 2 := by
  have h := integral_crossWigner_momentum ψ ψ hħ x
  simp only [crossWigner_self, Complex.conj_mul'] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

/-- The integral over the position of the cross Wigner function against a plane wave: the product
of the two momentum wave functions at `p + q` and `p − q`. -/
theorem integral_crossWigner_mul_exp (ħ p q : ℝ) :
    ∫ x, crossWigner ħ ψ φ x p * Complex.exp ((2 * q * x / ħ : ℝ) * Complex.I)
      = ((2 * π * ħ)⁻¹ : ℝ) * (conj (momentumWave ħ ψ (p + q)) * momentumWave ħ φ (p - q)) := by
  set a : ℝ → ℂ := fun u => conj (ψ u) * Complex.exp (((p + q) * u / ħ : ℝ) * Complex.I) with ha
  set b : ℝ → ℂ := fun v => φ v * Complex.exp ((-((p - q) * v / ħ) : ℝ) * Complex.I) with hb
  have hint : ∀ (f : 𝓢(ℝ, ℂ)) (c : ℝ → ℝ), Continuous c →
      Integrable fun u => f u * Complex.exp ((c u : ℝ) * Complex.I) := by
    intro f c hc
    refine f.integrable.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun u => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have haI : Integrable a := hint (conjSchwartz ψ) _ (by fun_prop)
  have hbI : Integrable b := hint φ _ (by fun_prop)
  have hpt : ∀ x, crossWigner ħ ψ φ x p * Complex.exp ((2 * q * x / ħ : ℝ) * Complex.I)
      = ((π * ħ)⁻¹ : ℝ) * ∫ y, a (x + y) * b (x - y) := by
    intro x
    rw [crossWigner, mul_assoc, ← integral_mul_const]
    congr 2
    funext y
    rw [pairKernel_apply, ha, hb, mul_assoc, ← Complex.exp_add, mul_mul_mul_comm,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hA : ∫ u, a u = conj (momentumWave ħ ψ (p + q)) := by
    rw [momentumWave, ← integral_conj]
    congr 1
    funext u
    simp only [ha, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  have hB : ∫ v, b v = momentumWave ħ φ (p - q) := by
    simp only [hb, momentumWave, mul_comm]
  simp only [hpt]
  rw [integral_const_mul, integral_integral_mul_add_sub haI hbI, hA, hB]
  push_cast
  ring

/-- The cross Wigner function is integrable in the position. -/
theorem integrable_crossWigner_position (ħ p : ℝ) :
    Integrable fun x => crossWigner ħ ψ φ x p := by
  set a : ℝ → ℂ := fun u => conj (ψ u) * Complex.exp ((p * u / ħ : ℝ) * Complex.I) with ha
  set b : ℝ → ℂ := fun v => φ v * Complex.exp ((-(p * v / ħ) : ℝ) * Complex.I) with hb
  have hint : ∀ (f : 𝓢(ℝ, ℂ)) (c : ℝ → ℝ), Continuous c →
      Integrable fun u => f u * Complex.exp ((c u : ℝ) * Complex.I) := by
    intro f c hc
    refine f.integrable.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun u => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have haI : Integrable a := hint (conjSchwartz ψ) _ (by fun_prop)
  have hbI : Integrable b := hint φ _ (by fun_prop)
  refine ((integrable_integral_mul_add_sub haI hbI).const_mul ((π * ħ)⁻¹ : ℝ)).congr
    (ae_of_all _ fun x => ?_)
  dsimp only
  rw [crossWigner]
  congr 2
  funext y
  rw [pairKernel_apply, ha, hb, mul_mul_mul_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Wigner's function is integrable in the position. -/
theorem integrable_wigner_position (ħ p : ℝ) : Integrable fun x => wigner ħ ψ x p :=
  (integrable_crossWigner_position ψ ψ ħ p).re

/-- **The marginal in the position**: `∫ W(x, p) dx = |ψ̃(p)|² / (2πħ)`. -/
theorem integral_wigner_position (ħ p : ℝ) :
    ∫ x, wigner ħ ψ x p = (2 * π * ħ)⁻¹ * ‖momentumWave ħ ψ p‖ ^ 2 := by
  have h := integral_crossWigner_mul_exp ψ ψ ħ p 0
  simp only [mul_zero, zero_mul, zero_div, Complex.ofReal_zero, Complex.exp_zero, mul_one,
    add_zero, sub_zero, crossWigner_self, Complex.conj_mul'] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

/-- `‖ψ‖² = ∫ |ψ|²`. -/
theorem norm_sq_toL2 : ‖toL2 ψ‖ ^ 2 = ∫ x, ‖ψ x‖ ^ 2 := by
  have h := inner_toL2 ψ ψ
  rw [inner_self_eq_norm_sq_to_K] at h
  simp only [Complex.conj_mul'] at h
  have e : ∫ x, (‖ψ x‖ : ℂ) ^ 2 = ((∫ x, ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_pow]
  rw [e] at h
  exact Complex.ofReal_injective (by rw [Complex.ofReal_pow]; exact h)

/-- `|ψ|²` is integrable. -/
theorem integrable_norm_sq : Integrable fun x => ‖ψ x‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm ψ.continuous.aestronglyMeasurable).mp
    (ψ.memLp 2 two_ne_zero volume)

/-- **The probability of the position** of a normalized `ψ` has the density `∫ W dp`. -/
theorem isSpectralBornDistribution_position_wigner (hħ : 0 < ħ) (hψ : ‖toL2 ψ‖ = 1) :
    IsSpectralBornDistribution positionObservable ⟨toL2 ψ, hψ⟩
      (volume.withDensity fun x => ENNReal.ofReal (∫ p, wigner ħ ψ x p)) := by
  rw [isSpectralBornDistribution_position_iff]
  refine withDensity_congr_ae ?_
  have h : toL2 ψ =ᵐ[volume] ψ := ψ.coeFn_toLp two_ne_zero volume
  filter_upwards [h] with x hx
  rw [integral_wigner_momentum ψ hħ, hx, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **The probability of the momentum** of a normalized `ψ` has the density `∫ W dx`. -/
theorem isSpectralBornDistribution_momentum_wigner (hħ : 0 < ħ) (hψ : ‖toL2 ψ‖ = 1) :
    IsSpectralBornDistribution (momentumObservable ħ) ⟨toL2 ψ, hψ⟩
      (volume.withDensity fun p => ENNReal.ofReal (∫ x, wigner ħ ψ x p)) := by
  rw [isSpectralBornDistribution_momentum_iff hħ]
  refine withDensity_congr_ae ?_
  have h : fourierL2 (toL2 ψ) =ᵐ[volume] (𝓕 ψ : 𝓢(ℝ, ℂ)) := by
    have e : fourierL2 (toL2 ψ) = toL2 (𝓕 ψ) := SchwartzMap.toLp_fourier_eq ψ
    rw [e]
    exact (𝓕 ψ : 𝓢(ℝ, ℂ)).coeFn_toLp two_ne_zero volume
  have hq : QuasiMeasurePreserving (fun p : ℝ => p / (2 * π * ħ)) volume volume := by
    have ha : (2 * π * ħ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    simpa only [div_eq_inv_mul] using quasiMeasurePreserving_const_mul ha
  filter_upwards [hq.ae h] with p hp
  have h2 : 0 ≤ (2 * π * ħ)⁻¹ := by positivity
  rw [integral_wigner_position ψ ħ, momentumWave_eq_fourier, hp, ENNReal.ofReal_mul h2,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **Wigner's function is bounded**: `|W| ≤ ‖ψ‖²/(πħ)`. -/
theorem abs_wigner_le (hħ : 0 < ħ) (x p : ℝ) : |wigner ħ ψ x p| ≤ ‖toL2 ψ‖ ^ 2 / (π * ħ) := by
  have ha : 0 < π * ħ := mul_pos Real.pi_pos hħ
  have h1 : Integrable fun y => ‖ψ (x + y)‖ ^ 2 := (integrable_norm_sq ψ).comp_add_left x
  have h2 : Integrable fun y => ‖ψ (x - y)‖ ^ 2 := (integrable_norm_sq ψ).comp_sub_left x
  have hb : ‖∫ y, pairKernel ψ ψ x y * Complex.exp ((2 * p * y / ħ : ℝ) * Complex.I)‖
      ≤ ‖toL2 ψ‖ ^ 2 := by
    refine (norm_integral_le_of_norm_le (g := fun y => (‖ψ (x + y)‖ ^ 2 + ‖ψ (x - y)‖ ^ 2) / 2)
      ((h1.add h2).div_const 2) (ae_of_all _ fun y => ?_)).trans_eq ?_
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, pairKernel_apply, norm_mul,
        RCLike.norm_conj]
      linarith [two_mul_le_add_sq ‖ψ (x + y)‖ ‖ψ (x - y)‖]
    · rw [integral_div, integral_add h1 h2,
        integral_add_left_eq_self (fun y => ‖ψ y‖ ^ 2) x,
        integral_sub_left_eq_self (fun y => ‖ψ y‖ ^ 2) volume x, norm_sq_toL2]
      ring
  rw [wigner]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [crossWigner, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr ha.le)

/-- At the origin, for a function with `ψ(−y) = s ψ(y)`. -/
private theorem wigner_zero_of_parity {s : ℝ} (h : ∀ y, ψ (-y) = s * ψ y) :
    wigner ħ ψ 0 0 = s * (‖toL2 ψ‖ ^ 2 / (π * ħ)) := by
  have e : crossWigner ħ ψ ψ 0 0 = ((s * (‖toL2 ψ‖ ^ 2 / (π * ħ)) : ℝ) : ℂ) := by
    have hpt : ∀ y, pairKernel ψ ψ 0 y * Complex.exp ((2 * 0 * y / ħ : ℝ) * Complex.I)
        = (s : ℂ) * ((‖ψ y‖ ^ 2 : ℝ) : ℂ) := by
      intro y
      rw [pairKernel_apply, zero_add, zero_sub, h, mul_zero, zero_mul, zero_div,
        Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, mul_left_comm,
        Complex.conj_mul', Complex.ofReal_pow]
    rw [crossWigner]
    simp only [hpt]
    rw [integral_const_mul, integral_complex_ofReal, ← norm_sq_toL2]
    push_cast
    ring
  rw [wigner, e, Complex.ofReal_re]

/-- **The reflection at the origin, even states**: `W(0, 0) = ‖ψ‖²/(πħ)`, the largest value. -/
theorem wigner_zero_of_even (h : ∀ y, ψ (-y) = ψ y) :
    wigner ħ ψ 0 0 = ‖toL2 ψ‖ ^ 2 / (π * ħ) := by
  rw [wigner_zero_of_parity ψ (s := 1) (by simpa using h), one_mul]

/-- **The reflection at the origin, odd states**: `W(0, 0) = −‖ψ‖²/(πħ)`, the smallest value. -/
theorem wigner_zero_of_odd (h : ∀ y, ψ (-y) = -ψ y) :
    wigner ħ ψ 0 0 = -(‖toL2 ψ‖ ^ 2 / (π * ħ)) := by
  rw [wigner_zero_of_parity ψ (s := -1) (by simpa using h), neg_one_mul]

end PhysicsMath.QuantumMechanics.PhaseSpace
