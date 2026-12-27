module

public import PhysicsMath.ContinuumMechanics.Foundations.Postulates

/-!
# Postulates of the thermodynamics of a continuous medium

In addition to the density `ρ`, the velocity `v`, the stress `σ` and the body force `b`, a medium
has an internal energy `e` and an entropy `s` per mass, an absolute temperature `T`, a heat flux `q`
and a heat supply `r` per mass (for example from radiation; an input like `b`). That `T > 0` is
stated in the theorems that use it.

## Physical assumptions
- **Balance of energy**, the first law of thermodynamics (`IsEnergyBalanced`).
- **Second law of thermodynamics** in the form of Clausius and Duhem (`IsSecondLaw`): entropy can be
  produced but not destroyed, and heat that crosses a surface or is supplied carries the entropy
  "heat divided by temperature".
- **Fourier's law**, in the form from which it follows (`IsFourierHeatFlux`): the heat flux is a
  linear function of the temperature gradient, and the medium has no preferred direction
  (`IsIsotropicConduction`). The latter two are assumptions about particular materials.

## Not covered
- Boundaries of the medium, shock waves and other discontinuities.
- Radiation as a field with its own energy and entropy: it enters only through the supply `r`.
- Materials with memory or with further state variables (such as concentrations, internal variables
  or the strain of a solid). `IsSecondLaw` and the balance of energy apply to them, but no
  consequences for them are derived.

## References
- B. D. Coleman, W. Noll, *The thermodynamics of elastic materials with heat conduction and
  viscosity*, Arch. Rational Mech. Anal. **13** (1963) 167
- M. E. Gurtin, E. Fried, L. Anand, *The Mechanics and Thermodynamics of Continua*, Ch. 26–29
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §49
-/

@[expose] public section

open MeasureTheory Set PhysicsMath.Mathematics
open scoped Matrix

namespace PhysicsMath.ContinuumMechanics.Thermodynamics

/-- **Balance of energy** (first law): in every box, the internal and kinetic energy
`ρ (e + ½ |v|²)` changes by its flow with the matter, by the work of the stress on the surface and
by the heat flux `q`, and by the work of the body force and the heat supply `r`. -/
def IsEnergyBalanced (ρ e : ScalarField) (v : VectorField) (σ : TensorField) (q b : VectorField)
    (r : ScalarField) : Prop :=
  IsBalanced (fun x => ρ x * (e x + 1 / 2 * ∑ i, v x i ^ 2))
    (fun x j => ρ x * (e x + 1 / 2 * ∑ i, v x i ^ 2) * v x j - ∑ i, v x i * σ x i j + q x j)
    (fun x => ρ x * ∑ i, b x i * v x i + ρ x * r x)

/-- The amount of a quantity with density `ρ` grows, in every box and during every time interval, at
least by what the source `s` supplies minus what flows out with the flux `q`. This is `IsBalanced`
with `≥` in place of `=`. -/
def IsSuperbalanced (ρ : ScalarField) (q : VectorField) (s : ScalarField) : Prop :=
  ∀ (t₀ t₁ : ℝ) (a b : Fin 3 → ℝ), t₀ ≤ t₁ → a ≤ b →
    (∫ y in Icc (event t₀ a) (event t₁ b), s y) - outflow q t₀ t₁ a b
      ≤ (∫ x in Icc a b, ρ (event t₁ x)) - ∫ x in Icc a b, ρ (event t₀ x)

/-- **Second law** (Clausius–Duhem inequality): in every box and during every time interval, the
entropy `ρ s` grows at least by what flows in, with the matter (`ρ s v`) and with the heat (`q /
T`), and by what is supplied (`ρ r / T`). -/
def IsSecondLaw (ρ s : ScalarField) (v q : VectorField) (T r : ScalarField) : Prop :=
  IsSuperbalanced (fun x => ρ x * s x) (fun x j => ρ x * s x * v x j + q x j / T x)
    (fun x => ρ x * r x / T x)

/-- The spatial gradient `∂_i f` of a scalar field. -/
noncomputable def spatialGradient (f : ScalarField) (x : Event) : Fin 3 → ℝ :=
  fun i => partialDeriv i.succ f x

/-- A linear law of heat conduction `K`, which gives the heat flux from the temperature gradient,
has no preferred direction: rotating the gradient rotates the heat flux in the same way. -/
def IsIsotropicConduction (K : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) : Prop :=
  ∀ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 → R.det = 1 → ∀ g, K (R *ᵥ g) = R *ᵥ K g

/-- **Fourier's law**, as assumed: at every event the heat flux is the linear function `K x` of the
temperature gradient, and `K x` has no preferred direction. `K` may depend on the event, for example
through the temperature and the density there. That `K x g = -k g` is derived
(`IsFourierHeatFlux.exists_conductivity`). -/
structure IsFourierHeatFlux (K : Event → (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (T : ScalarField)
    (q : VectorField) : Prop where
  /-- The medium has no preferred direction. -/
  isotropic : ∀ x, IsIsotropicConduction (K x)
  /-- The heat flux is linear in the temperature gradient. -/
  flux_eq : ∀ x, q x = K x (spatialGradient T x)

end PhysicsMath.ContinuumMechanics.Thermodynamics
