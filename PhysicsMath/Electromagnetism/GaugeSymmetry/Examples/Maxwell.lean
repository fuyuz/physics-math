module

public import PhysicsMath.Electromagnetism.GaugeSymmetry.Classification

/-!
# The Maxwell density satisfies all the postulates

`-¼ F_μν F^μν` (Heaviside–Lorentz units, `c = 1`) shows that the postulates are consistent.

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §27
-/

@[expose] public section

namespace PhysicsMath.Electromagnetism.GaugeSymmetry

/-- The Lagrangian density `-¼ F_μν F^μν` of the free electromagnetic field. -/
noncomputable def maxwellDensity : LagrangianDensity := invariantDensity (-(1 / 4)) 0

/-- The Maxwell density satisfies gauge symmetry, the full Lorentz symmetry and the superposition
principle. -/
theorem maxwellDensity_postulates :
    GaugeInvariance maxwellDensity ∧ LorentzSymmetry maxwellDensity ∧
      Superposition maxwellDensity :=
  (classification_lorentz _).2 ⟨_, rfl⟩

end PhysicsMath.Electromagnetism.GaugeSymmetry
