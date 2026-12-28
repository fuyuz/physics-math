module

public import PhysicsMath.StatisticalMechanics.SelfOrganization.Patterns.Turing
public import PhysicsMath.StatisticalMechanics.SelfOrganization.ReactionNetworks.Brusselator

/-!
# Turing patterns of the Brusselator

The Brusselator with diffusion, linearized at its homogeneous stationary state.

## Physical assumptions
Mass action (`ReactionNetworks/Postulates.lean`) gives the Jacobian; balance of the substances and
Fick's law (`Patterns/Postulates.lean`) give the modes.

## Main results
- `brusselator_turing_iff`: for `B < 1 + A²` (stable without diffusion) a mode grows exactly if
  `B > (1 + A √(D₁/D₂))²`

## References
- I. Prigogine, R. Lefever, *Symmetry breaking instabilities in dissipative systems. II*,
  J. Chem. Phys. **48**, 1695 (1968)
-/

@[expose] public section

open Real Matrix

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

/-- **Turing instability of the Brusselator.** -/
theorem brusselator_turing_iff {A B D₁ D₂ : ℝ} (hA : 0 < A) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hB : B < 1 + A ^ 2) :
    (∃ k z, IsGrowthRate (brusselatorJacobian A B) ![D₁, D₂] k z ∧ 0 < z.re)
      ↔ (1 + A * √(D₁ / D₂)) ^ 2 < B := by
  have htr : (brusselatorJacobian A B).trace = B - 1 - A ^ 2 := by
    simp [brusselatorJacobian, trace_fin_two, sub_eq_add_neg]
  have hdet : (brusselatorJacobian A B).det = A ^ 2 := by
    simp [brusselatorJacobian, det_fin_two]
    ring
  rw [turing_iff hD₁ hD₂ (by rw [htr]; linarith) (by rw [hdet]; positivity), hdet]
  have h00 : brusselatorJacobian A B 0 0 = B - 1 := by simp [brusselatorJacobian]
  have h11 : brusselatorJacobian A B 1 1 = -A ^ 2 := by simp [brusselatorJacobian]
  rw [h00, h11]
  set p := √D₁ with hp
  set q := √D₂ with hq
  have hp2 : D₁ = p ^ 2 := (sq_sqrt hD₁.le).symm
  have hq2 : D₂ = q ^ 2 := (sq_sqrt hD₂.le).symm
  have hp0 : 0 < p := sqrt_pos.mpr hD₁
  have hq0 : 0 < q := sqrt_pos.mpr hD₂
  have h1 : √(D₁ * D₂ * A ^ 2) = p * q * A := by
    rw [sqrt_mul (mul_nonneg hD₁.le hD₂.le), sqrt_mul hD₁.le, sqrt_sq hA.le]
  have h2 : √(D₁ / D₂) = p / q := sqrt_div hD₁.le _
  have h3 : B - (1 + A * (p / q)) ^ 2
      = (D₂ * (B - 1) + D₁ * -A ^ 2 - 2 * (p * q * A)) / q ^ 2 := by
    rw [hp2, hq2]
    field_simp
    ring
  rw [h1, h2, ← sub_pos, ← sub_pos (a := B), h3, div_pos_iff_of_pos_right (pow_pos hq0 2)]

end PhysicsMath.StatisticalMechanics.SelfOrganization
