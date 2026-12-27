module

public import PhysicsMath.Mathematics.MultiplicationOperator
public import PhysicsMath.QuantumMechanics.HarmonicOscillator.Basic
public import PhysicsMath.QuantumMechanics.Spectral.BornRule

/-!
# The position of a particle on the line

Position is multiplication by `x` on `L²(ℝ)` with its maximal domain. It is self-adjoint, its
spectral projection `E(B)` is multiplication by the indicator function of `B`, and the Born rule
gives the density `|ψ(x)|²`. It has no eigenvectors: its spectrum is continuous.

## Physical input
The description of the system: the state space of a particle on the line is `L²(ℝ)` and position is
multiplication by `x`, as in `HarmonicOscillator`. This is an input, not a postulate.

## Main results
- `positionObservable`
- `isSpectralBornDistribution_position_iff`: **the position has the density `|ψ(x)|²`**
- `real_position_distribution`: `P(B) = ∫_B |ψ(x)|² dx`
- `not_isEigenvalue_position`
- `positionObservable_toL2`: agreement with `HarmonicOscillator.positionOp` on Schwartz functions

## Not covered
Particles in several dimensions, joint measurements of the coordinates, and the "eigenstates"
`δ(x - x₀)`, which are not vectors of `L²`.

## References
- J. J. Sakurai, *Modern Quantum Mechanics*, §1.6
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* I, §VIII.3
-/

@[expose] public section

open MeasureTheory SchwartzMap
open scoped InnerProductSpace SchwartzMap ENNReal

namespace PhysicsMath.QuantumMechanics.Spectral

open Mathematics Unbounded HarmonicOscillator

/-- The position observable: multiplication by `x` on `L²(ℝ)`. -/
noncomputable def positionObservable : UnboundedObservable (Lp ℂ 2 (volume : Measure ℝ)) :=
  ⟨multiplicationPMap measurable_id, isSelfAdjoint_multiplicationPMap _⟩

/-- The domain of the position: `x ψ(x)` is square integrable. -/
theorem mem_domain_position_iff (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    ψ ∈ positionObservable.1.domain ↔ MemLp (fun x : ℝ => (x : ℂ) * ψ x) 2 volume :=
  mem_domain_multiplicationPMap_iff measurable_id ψ

/-- The position acts as multiplication by `x`. -/
theorem positionObservable_ae (ψ : positionObservable.1.domain) :
    positionObservable.1 ψ =ᵐ[volume] fun x => (x : ℂ) * (ψ : Lp ℂ 2 (volume : Measure ℝ)) x :=
  multiplicationPMap_ae measurable_id ψ

/-- The spectral projection `E(B)` is multiplication by the indicator function of `B`. -/
theorem proj_position_ae {B : Set ℝ} (hB : MeasurableSet B) (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    (observableMeasure positionObservable).proj B ψ =ᵐ[volume] B.indicator ψ := by
  have e : observableMeasure positionObservable = multiplicationPVM measurable_id :=
    spectralMeasure_multiplicationPMap measurable_id
  rw [e]
  exact proj_multiplicationPVM_ae measurable_id hB ψ

/-- The spectral measure of the position in the state `ψ` has the density `|ψ|²`. -/
theorem measure_position (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    (observableMeasure positionObservable).measure ψ
      = volume.withDensity fun x => ‖ψ x‖ₑ ^ 2 := by
  have e : observableMeasure positionObservable = multiplicationPVM measurable_id :=
    spectralMeasure_multiplicationPMap measurable_id
  rw [e, measure_multiplicationPVM, Measure.map_id]
  rfl

/-- **The position has the probability density `|ψ(x)|²`**. -/
theorem isSpectralBornDistribution_position_iff
    {ψ : Foundations.State (Lp ℂ 2 (volume : Measure ℝ))} {P : Measure ℝ} :
    IsSpectralBornDistribution positionObservable ψ P
      ↔ P = volume.withDensity fun x => ‖ψ.vec x‖ₑ ^ 2 := by
  rw [isSpectralBornDistribution_iff, measure_position]

/-- The probability of finding the particle in `B` is `∫_B |ψ(x)|² dx`. -/
theorem real_position_distribution {ψ : Foundations.State (Lp ℂ 2 (volume : Measure ℝ))}
    {P : Measure ℝ} (h : IsSpectralBornDistribution positionObservable ψ P) {B : Set ℝ}
    (hB : MeasurableSet B) : P.real B = ∫ x in B, ‖ψ.vec x‖ ^ 2 := by
  rw [isSpectralBornDistribution_position_iff.mp h, measureReal_def, withDensity_apply _ hB,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      ((Lp.aestronglyMeasurable ψ.vec).norm.pow 2).restrict]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **The position has no eigenvectors**. -/
theorem not_isEigenvalue_position (l : ℂ) : ¬IsEigenvalue positionObservable.1 l := by
  rintro ⟨ψ, hψ, h⟩
  exact hψ (eq_zero_of_multiplicationPMap_eq_smul measurable_id
    (fun c => by rw [Set.preimage_id, Real.volume_singleton]) ψ h)

/-- On Schwartz functions the position is the operator of `HarmonicOscillator`. -/
theorem positionObservable_toL2 (f : 𝓢(ℝ, ℂ)) :
    ∃ h : toL2 f ∈ positionObservable.1.domain,
      positionObservable.1 ⟨toL2 f, h⟩ = toL2 (positionOp f) := by
  have hf : toL2 f =ᵐ[volume] f := f.coeFn_toLp two_ne_zero volume
  have hg : toL2 (positionOp f) =ᵐ[volume] positionOp f :=
    (positionOp f).coeFn_toLp two_ne_zero volume
  have hae : toL2 (positionOp f) =ᵐ[volume] fun x => (x : ℂ) * toL2 f x := by
    filter_upwards [hf, hg] with x h1 h2
    rw [h1, h2, positionOp_apply]
  have h : toL2 f ∈ positionObservable.1.domain :=
    (mem_domain_position_iff _).mpr ((Lp.memLp (toL2 (positionOp f))).ae_eq hae)
  exact ⟨h, Lp.ext ((positionObservable_ae ⟨_, h⟩).trans hae.symm)⟩

/-- The position observable extends the position operator on Schwartz functions. -/
theorem schwartzPMap_positionOp_le :
    schwartzPMap positionOp ≤ positionObservable.1 := by
  have key : ∀ x : (schwartzPMap positionOp).domain,
      ∃ h : (x : Lp ℂ 2 (volume : Measure ℝ)) ∈ positionObservable.1.domain,
        positionObservable.1 ⟨x, h⟩ = schwartzPMap positionOp x := by
    rintro ⟨_, f, rfl⟩
    obtain ⟨h, e⟩ := positionObservable_toL2 f
    exact ⟨h, e.trans (schwartzPMap_apply positionOp f).symm⟩
  refine ⟨fun x hx => (key ⟨x, hx⟩).1, fun x y hxy => ?_⟩
  obtain ⟨h, e⟩ := key x
  rw [← e]
  exact congrArg _ (Subtype.ext hxy)

end PhysicsMath.QuantumMechanics.Spectral
