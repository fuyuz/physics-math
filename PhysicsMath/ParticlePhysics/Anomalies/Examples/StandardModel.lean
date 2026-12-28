module

public import PhysicsMath.ParticlePhysics.Anomalies.Charge

/-!
# The Standard Model satisfies the postulate

With `y_q = 1/6` the hypercharges are `1/6`, `-2/3`, `1/3`, `-1/2`, `1`, the representation is
anomaly free and the couplings to a Higgs doublet of hypercharge `1/2` are invariant.

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §20.2
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.Anomalies.Examples

/-- The hypercharges of the Standard Model. -/
noncomputable def standardModel : Hypercharges := ⟨1 / 6, -(2 / 3), 1 / 3, -(1 / 2), 1⟩

theorem standardModel_eq : standardModel = smHypercharges 3 (1 / 6) := by
  simp only [standardModel, smHypercharges, Hypercharges.mk.injEq]
  norm_num

theorem standardModel_yukawa : IsYukawaCharged standardModel (1 / 2) := by
  constructor <;> norm_num [standardModel]

/-- **The Standard Model has no anomaly.** -/
theorem standardModel_isAnomalyFree : IsAnomalyFree (smRep 3 standardModel) := by
  rw [isAnomalyFree_smRep_three_iff_equations]
  norm_num [standardModel]

/-- Its charges: `2/3`, `-1/3`, `0`, `-1`. -/
theorem standardModel_charges : StandardCharges 3 standardModel (1 / 2) :=
  charges (by norm_num) standardModel_isAnomalyFree.cubic standardModel_yukawa (by norm_num)

end PhysicsMath.ParticlePhysics.Anomalies.Examples
