module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.LpSpace
public import PhysicsMath.QuantumMechanics.Spectral.Position

/-!
# The momentum of a particle on the line

With Mathlib's Fourier transform `(𝓕ψ)(k) = ∫ e^{-2πikx} ψ(x) dx`, a wave number `k` belongs to
the momentum `p = 2πħk`. The momentum observable is `𝓕⁻¹ (multiplication by 2πħk) 𝓕`. It is
self-adjoint, equals `-iħ d/dx` on Schwartz functions, and the Born rule gives it the density
`|𝓕ψ(p/(2πħ))|² / (2πħ)`. It has no eigenvectors for `ħ ≠ 0`.

## Physical input
The description of the system: momentum is `-iħ d/dx` (the Schrödinger representation), as in
`HarmonicOscillator`. This is an input, not a postulate.

## Main results
- `momentumObservable ħ`
- `momentumObservable_apply`: it is `𝓕⁻¹ M 𝓕`
- `momentumObservable_toL2`: it is `-iħ d/dx` on Schwartz functions
- `isSpectralBornDistribution_momentum_iff`: **the distribution of the momentum**
- `not_isEigenvalue_momentum`

## Not covered
The "eigenstates" `e^{ipx/ħ}`, which are not vectors of `L²`, and particles in several dimensions.

## References
- J. J. Sakurai, *Modern Quantum Mechanics*, §1.7
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* II, §IX.7
-/

@[expose] public section

open MeasureTheory SchwartzMap FourierTransform LineDeriv
open scoped InnerProductSpace SchwartzMap ENNReal Real

namespace PhysicsMath.QuantumMechanics.Spectral

open Mathematics Unbounded HarmonicOscillator

/-- The Fourier transform on `L²(ℝ)`, a unitary operator. -/
noncomputable abbrev fourierL2 :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.fourierTransformₗᵢ ℝ ℂ

/-- The momentum `2πħk` as a function of the wave number `k` is measurable. -/
theorem measurable_momentumFun (ħ : ℝ) : Measurable fun k : ℝ => 2 * π * ħ * k :=
  measurable_const.mul measurable_id

/-- The projection-valued measure of the momentum. -/
noncomputable def momentumPVM (ħ : ℝ) :
    ProjectionValuedMeasure ℝ (Lp ℂ 2 (volume : Measure ℝ)) :=
  (multiplicationPVM (measurable_momentumFun ħ)).unitaryConj fourierL2.symm

/-- **The momentum observable** `𝓕⁻¹ (2πħk) 𝓕`. -/
noncomputable def momentumObservable (ħ : ℝ) :
    UnboundedObservable (Lp ℂ 2 (volume : Measure ℝ)) :=
  ⟨positionIntegral (momentumPVM ħ), isSelfAdjoint_positionIntegral _⟩

/-- The spectral measure of the momentum. -/
theorem observableMeasure_momentum (ħ : ℝ) :
    observableMeasure (momentumObservable ħ) = momentumPVM ħ :=
  spectralMeasure_positionIntegral _

/-- The domain of the momentum: `𝓕ψ` is in the domain of multiplication by `2πħk`. -/
theorem mem_domain_momentum_iff (ħ : ℝ) (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    ψ ∈ (momentumObservable ħ).1.domain
      ↔ fourierL2 ψ ∈ (multiplicationPMap (ν := volume) (measurable_momentumFun ħ)).domain :=
  (multiplicationPVM (measurable_momentumFun ħ)).mem_domain_unitaryConj fourierL2.symm

/-- **The momentum** is `𝓕⁻¹ (multiplication by 2πħk) 𝓕`. -/
theorem momentumObservable_apply (ħ : ℝ) (ψ : (momentumObservable ħ).1.domain) :
    (momentumObservable ħ).1 ψ
      = fourierL2.symm (multiplicationPMap (measurable_momentumFun ħ)
          ⟨fourierL2 ψ, (mem_domain_momentum_iff ħ _).mp ψ.2⟩) :=
  (multiplicationPVM (measurable_momentumFun ħ)).integralPMap_unitaryConj fourierL2.symm
    Complex.measurable_ofReal ψ

/-- The spectral measure of the momentum is the image of `|𝓕ψ(k)|² dk` under `k ↦ 2πħk`. -/
theorem measure_momentum (ħ : ℝ) (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    (observableMeasure (momentumObservable ħ)).measure ψ
      = (volume.withDensity fun k => ‖fourierL2 ψ k‖ₑ ^ 2).map (2 * π * ħ * ·) := by
  rw [observableMeasure_momentum, momentumPVM,
    ProjectionValuedMeasure.measure_unitaryConj, measure_multiplicationPVM]
  rfl

/-- **The distribution of the momentum** has the density `|𝓕ψ(p/(2πħ))|² / (2πħ)`. -/
theorem isSpectralBornDistribution_momentum_iff {ħ : ℝ} (hħ : 0 < ħ)
    {ψ : Foundations.State (Lp ℂ 2 (volume : Measure ℝ))} {P : Measure ℝ} :
    IsSpectralBornDistribution (momentumObservable ħ) ψ P
      ↔ P = volume.withDensity fun p =>
          ENNReal.ofReal (2 * π * ħ)⁻¹ * ‖fourierL2 ψ.vec (p / (2 * π * ħ))‖ₑ ^ 2 := by
  have ha : 0 < 2 * π * ħ := by positivity
  rw [isSpectralBornDistribution_iff, measure_momentum, map_mul_left_withDensity ha.ne']
  simp only [abs_of_pos (inv_pos.mpr ha), div_eq_inv_mul]

/-- **The momentum has no eigenvectors**. -/
theorem not_isEigenvalue_momentum {ħ : ℝ} (hħ : ħ ≠ 0) (l : ℂ) :
    ¬IsEigenvalue (momentumObservable ħ).1 l := by
  rintro ⟨ψ, hψ, h⟩
  refine hψ (fourierL2.injective ?_)
  rw [map_zero]
  have hm := (mem_domain_momentum_iff ħ _).mp ψ.2
  refine eq_zero_of_multiplicationPMap_eq_smul (measurable_momentumFun ħ) (l := l) (fun c => ?_)
    ⟨_, hm⟩ ?_
  · have ha : 2 * π * ħ ≠ 0 := mul_ne_zero (by positivity) hħ
    refine Set.Subsingleton.measure_zero ?_ volume
    intro x hx y hy
    exact mul_left_cancel₀ ha (Eq.trans hx (Eq.symm hy))
  · have h' := congrArg fourierL2 h
    rw [momentumObservable_apply, fourierL2.apply_symm_apply, map_smul] at h'
    exact h'

/-- The Fourier transform turns `-iħ d/dx` into multiplication by `2πħk`. -/
theorem fourier_momentumOp (o : Oscillator) (f : 𝓢(ℝ, ℂ)) (k : ℝ) :
    𝓕 (momentumOp o f) k = ((2 * π * o.hbar * k : ℝ) : ℂ) * 𝓕 f k := by
  have hd : derivOp f = ∂_{(1 : ℝ)} f := by
    ext x
    rw [derivOp_apply, lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
  have ht : (fun y : ℝ => inner ℝ y (1 : ℝ)).HasTemperateGrowth := by
    have e : (fun y : ℝ => inner ℝ y (1 : ℝ)) = fun y => y := by
      funext y
      simp
    rw [e]
    exact Function.HasTemperateGrowth.id'
  have h : 𝓕 (momentumOp o f) = (-(Complex.I * o.hbar)) • 𝓕 (derivOp f) := by
    rw [momentumOp, LinearMap.smul_apply]
    exact FourierTransform.fourier_smul _ _
  rw [h, hd, fourier_lineDerivOp_eq, smul_apply, smul_apply,
    smulLeftCLM_apply_apply ht]
  have e : inner ℝ k (1 : ℝ) = k := by simp
  rw [e]
  simp only [smul_eq_mul, Complex.real_smul]
  push_cast
  linear_combination (-(2 * π * o.hbar * k * 𝓕 f k : ℂ)) * Complex.I_sq

/-- **On Schwartz functions the momentum is `-iħ d/dx`**, the operator of `HarmonicOscillator`. -/
theorem momentumObservable_toL2 (o : Oscillator) (f : 𝓢(ℝ, ℂ)) :
    ∃ h : toL2 f ∈ (momentumObservable o.hbar).1.domain,
      (momentumObservable o.hbar).1 ⟨toL2 f, h⟩ = toL2 (momentumOp o f) := by
  have hF : ∀ g : 𝓢(ℝ, ℂ), fourierL2 (toL2 g) = toL2 (𝓕 g) := fun g =>
    SchwartzMap.toLp_fourier_eq g
  have hae : toL2 (𝓕 (momentumOp o f))
      =ᵐ[volume] fun k => ((2 * π * o.hbar * k : ℝ) : ℂ) * fourierL2 (toL2 f) k := by
    rw [hF]
    filter_upwards [(𝓕 (momentumOp o f)).coeFn_toLp two_ne_zero volume,
      (𝓕 f).coeFn_toLp two_ne_zero volume]
      with k h1 h2
    change toL2 (𝓕 (momentumOp o f)) k = _ at h1
    change toL2 (𝓕 f) k = _ at h2
    rw [h1, h2, fourier_momentumOp]
  have hm : fourierL2 (toL2 f)
      ∈ (multiplicationPMap (ν := volume) (measurable_momentumFun o.hbar)).domain :=
    (mem_domain_multiplicationPMap_iff _ _).mpr ((Lp.memLp _).ae_eq hae)
  have h := (mem_domain_momentum_iff o.hbar _).mpr hm
  refine ⟨h, ?_⟩
  rw [momentumObservable_apply]
  refine (LinearIsometryEquiv.symm_apply_eq _).mpr ?_
  rw [hF (momentumOp o f)]
  exact Lp.ext ((multiplicationPMap_ae (measurable_momentumFun o.hbar) ⟨_, hm⟩).trans hae.symm)

/-- The momentum observable extends the momentum operator on Schwartz functions. -/
theorem schwartzPMap_momentumOp_le (o : Oscillator) :
    schwartzPMap (momentumOp o) ≤ (momentumObservable o.hbar).1 := by
  have key : ∀ x : (schwartzPMap (momentumOp o)).domain,
      ∃ h : (x : Lp ℂ 2 (volume : Measure ℝ)) ∈ (momentumObservable o.hbar).1.domain,
        (momentumObservable o.hbar).1 ⟨x, h⟩ = schwartzPMap (momentumOp o) x := by
    rintro ⟨_, f, rfl⟩
    obtain ⟨h, e⟩ := momentumObservable_toL2 o f
    exact ⟨h, e.trans (schwartzPMap_apply (momentumOp o) f).symm⟩
  refine ⟨fun x hx => (key ⟨x, hx⟩).1, fun x y hxy => ?_⟩
  obtain ⟨h, e⟩ := key x
  rw [← e]
  exact congrArg _ (Subtype.ext hxy)

end PhysicsMath.QuantumMechanics.Spectral
