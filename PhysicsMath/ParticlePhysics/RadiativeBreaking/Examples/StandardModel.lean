module

public import Mathlib.Analysis.Real.Pi.Bounds
public import PhysicsMath.ParticlePhysics.RadiativeBreaking.ColemanWeinberg
public import PhysicsMath.ParticlePhysics.WeakBosons.Examples.MeasuredNumbers

/-!
# The mechanism of Coleman and Weinberg does not work in the Standard Model

With the masses `m_i = g_i v` the coefficient of the logarithm is
`B = (6 m_W⁴ + 3 m_Z⁴ + m_H⁴ - 12 m_t⁴)/(64π² v⁴)`. With the measured masses it is negative,
because of the top quark: the potential of Coleman and Weinberg has no lower bound.

## Physical assumptions
Those of `ColemanWeinberg.lean`. **Inputs**: the degrees of freedom of the `W` bosons (6), the `Z`
boson (3), the Higgs boson (1) and the top quark (12, a fermion, with the negative sign), the
lighter particles neglected, and the measured masses of
`WeakBosons/Examples/MeasuredNumbers.lean`.

## Main results
- `top_quark_dominates`, `standardModel_unbounded`
-/

@[expose] public section

open Real Filter PhysicsMath.ParticlePhysics.WeakBosons.Examples

namespace PhysicsMath.ParticlePhysics.RadiativeBreaking

/-- `6 m_W⁴ + 3 m_Z⁴ + m_H⁴ < 12 m_t⁴`. -/
theorem top_quark_dominates :
    6 * wBosonMass ^ 4 + 3 * zBosonMass ^ 4 + higgsBosonMass ^ 4 < 12 * topMass ^ 4 := by
  norm_num [wBosonMass, zBosonMass, higgsBosonMass, topMass]

/-- **The potential has no lower bound** for the numbers of degrees of freedom and the masses of
the Standard Model, whatever the value of `v ≠ 0` with `g_i = m_i/v`. -/
theorem standardModel_unbounded {v : ℝ} (hv : v ≠ 0) :
    Tendsto (colemanWeinberg (loopCoefficient ![6, 3, 1, -12]
      ![wBosonMass / v, zBosonMass / v, higgsBosonMass / v, topMass / v]) v) atTop atBot := by
  refine tendsto_colemanWeinberg_atBot ?_ hv
  have h : loopCoefficient ![6, 3, 1, -12]
      ![wBosonMass / v, zBosonMass / v, higgsBosonMass / v, topMass / v]
      = (6 * wBosonMass ^ 4 + 3 * zBosonMass ^ 4 + higgsBosonMass ^ 4 - 12 * topMass ^ 4)
        / (64 * π ^ 2 * v ^ 4) := by
    simp only [loopCoefficient, Fin.sum_univ_four, Matrix.cons_val]
    field_simp
    ring
  rw [h]
  have hv4 : 0 < v ^ 4 := (show Even 4 by decide).pow_pos hv
  exact div_neg_of_neg_of_pos (sub_neg.2 top_quark_dominates) (by positivity)

end PhysicsMath.ParticlePhysics.RadiativeBreaking
