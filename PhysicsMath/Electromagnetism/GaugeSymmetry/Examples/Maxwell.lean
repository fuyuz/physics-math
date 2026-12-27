module

public import PhysicsMath.Electromagnetism.GaugeSymmetry.StationaryAction
public import PhysicsMath.Electromagnetism.Maxwell.Examples.NotStationary

/-!
# The Maxwell density satisfies all the postulates

`-¼ F_μν F^μν` (Heaviside–Lorentz units, `c = 1`) shows that the postulates are consistent. The
principle of stationary action restricts the potential for this density: the zero potential is
stationary and `φ = x²` is not.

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

/-- The zero potential makes the action of the Maxwell density stationary. -/
theorem isStationary_maxwellDensity_zero : IsStationary maxwellDensity 0 := by
  refine (isStationary_maxwell_iff _).2
    (Maxwell.SolvesMaxwell.isStationary ⟨contDiff_const, fun x ν => ?_⟩)
  have h : ∀ μ : Fin 4, (fun y => Maxwell.fieldStrengthUp 0 y μ ν) = fun _ => 0 := fun μ => by
    funext y
    simp [Maxwell.fieldStrengthUp, Maxwell.fieldStrength, Mathematics.partialDeriv]
  simp [h]

/-- The potential `φ = x²` does not make the action of the Maxwell density stationary. -/
theorem not_isStationary_maxwellDensity_quadratic :
    ¬IsStationary maxwellDensity Maxwell.quadraticPotential := fun h =>
  Maxwell.not_isStationary_quadratic ((isStationary_maxwell_iff _).1 h)

end PhysicsMath.Electromagnetism.GaugeSymmetry
