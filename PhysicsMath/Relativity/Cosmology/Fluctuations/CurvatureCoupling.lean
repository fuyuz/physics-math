module

public import PhysicsMath.Relativity.Cosmology.Fluctuations.ModeEquation
public import PhysicsMath.Relativity.Cosmology.Fluctuations.WaveMetric

/-!
# Coupling to the curvature: conformal invariance

A scalar field with the Lagrangian `½ (∂φ)² - ½ m² φ² + ½ ξ R φ²` in `a² (dη² - dx²)`, where
`R = -6 a''/a³` in the sign convention of this library, is the field of `FieldEquation.lean` with
`μ = m² - ξ R`. Its modes obey

`u'' + (k² + a² m² + (6ξ - 1) a''/a) u = 0`.

For `ξ = 1/6` the term with `a''` drops out for every expansion: a massless field with this
coupling does not notice the expansion at all, and no particles are produced.

## Inputs
The action of the field in the given spacetime. No reaction on the metric. The results are exact
for this action.

## Main definitions
- `coupledMass`: `μ = m² - ξ R`

## Main results
- `fieldLagrangian_coupledMass`
- `modeCoefficient_coupledMass`, `modeCoefficient_conformalCoupling`
- `fieldOperator_conformalCoupling_standingWave_iff`: massless waves are those of flat spacetime

## References
- L. Parker, *Quantized Fields and Particle Creation in Expanding Universes. I*, Phys. Rev. 183,
  1057 (1969)
- T. S. Bunch, P. C. W. Davies, *Quantum field theory in de Sitter space: renormalization by
  point-splitting*, Proc. R. Soc. Lond. A 360, 117 (1978)
-/

@[expose] public section

open scoped ContDiff
open Set PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.Cosmology

variable (a : ScaleFactor) (m ξ : ℝ)

/-- The square of the mass with the coupling to the curvature, `μ = m² - ξ R`, with
`R = -6 a''/a³` (`scalarCurvature_conformalMetric`). -/
noncomputable def coupledMass (η : ℝ) : ℝ :=
  m ^ 2 + ξ * (6 * deriv (deriv a.toFun) η / a.toFun η ^ 3)

/-- `μ` is continuous. -/
theorem continuousOn_coupledMass : ContinuousOn (coupledMass a m ξ) a.times := by
  have h2 : ContinuousOn (deriv (deriv a.toFun)) a.times :=
    ((a.smooth.deriv_of_isOpen (m := ∞) a.isOpen_times (by simp)).deriv_of_isOpen (m := ∞)
      a.isOpen_times (by simp)).continuousOn
  exact continuousOn_const.add (continuousOn_const.mul
    ((continuousOn_const.mul h2).div (a.smooth.continuousOn.pow 3)
      fun η hη => pow_ne_zero 3 (a.ne_zero hη)))

variable {a}

/-- **The Lagrangian with the coupling** `½ ξ R φ²` is that of `FieldEquation.lean` with
`μ = m² - ξ R`. -/
theorem fieldLagrangian_coupledMass {φ : (Fin 4 → ℝ) → ℝ} {y : Fin 4 → ℝ}
    (hy : y ∈ conformalDomain a) :
    fieldLagrangian a (coupledMass a m ξ) φ y
      = (conformalMetric a).volumeDensity y
        * (scalarLagrangian (conformalMetric a) (fun s => m ^ 2 * s ^ 2 / 2) φ y
          + ξ * (conformalMetric a).scalarCurvature y * φ y ^ 2 / 2) := by
  rw [fieldLagrangian, scalarLagrangian, scalarLagrangian, scalarCurvature_conformalMetric hy,
    coupledMass]
  ring

/-- **The mode equation with the coupling**: `k² + a² m² + (6ξ - 1) a''/a`. -/
theorem modeCoefficient_coupledMass {η : ℝ} (hη : η ∈ a.times) (k : ℝ) :
    modeCoefficient a (coupledMass a m ξ) k η
      = k ^ 2 + a.toFun η ^ 2 * m ^ 2
        + (6 * ξ - 1) * (deriv (deriv a.toFun) η / a.toFun η) := by
  have h0 := a.ne_zero hη
  rw [modeCoefficient, coupledMass]
  field_simp
  ring

/-- **Conformal coupling** `ξ = 1/6`: the term with `a''` drops out for every `a`. -/
theorem modeCoefficient_conformalCoupling {η : ℝ} (hη : η ∈ a.times) (k : ℝ) :
    modeCoefficient a (coupledMass a m (1 / 6)) k η = k ^ 2 + a.toFun η ^ 2 * m ^ 2 := by
  rw [modeCoefficient_coupledMass m _ hη, mul_one_div_cancel (by norm_num : (6 : ℝ) ≠ 0),
    sub_self, zero_mul, add_zero]

/-- **The massless conformally coupled field** `χ/a`: a wave solves the field equation if and only
if `u'' + k² u = 0`, as in flat spacetime. -/
theorem fieldOperator_conformalCoupling_standingWave_iff {k : Fin 3 → ℝ} (hk : k ≠ 0) (θ : ℝ)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ ∞ u a.times) :
    (∀ y ∈ conformalDomain a, fieldOperator a (coupledMass a 0 (1 / 6))
        (fun z => u (z 0) * standingWave k θ z / a.toFun (z 0)) y = 0)
      ↔ ∀ η ∈ a.times, deriv (deriv u) η + (∑ i, k i ^ 2) * u η = 0 := by
  rw [fieldOperator_standingWave_eq_zero_iff hk θ hu]
  refine forall₂_congr fun η hη => ?_
  rw [modeCoefficient_conformalCoupling 0 hη,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (k i)), zero_pow two_ne_zero,
    mul_zero, add_zero]

end PhysicsMath.Relativity.Cosmology
