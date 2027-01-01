module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import PhysicsMath.ContinuumMechanics.Foundations.Basic
public import PhysicsMath.Mathematics.SegmentAverage

/-!
# Averaged fields of a system of particles

Definitions only; nothing is assumed about nature here. Finitely many particles with masses `m k`
and trajectories `X k` are described by fields that are averages over space with a weight `w`: a
particle counts at the point `x` with the weight `w (x - X k t)`.

## Main definitions
- `Averaging`: a smooth positive weight function with integral one
- `density`, `momentumDensity`, `velocityField`, `forceDensity`, `meanBodyForce`, `numberDensity`
- `kineticStress`, `interactionStress`, `stress`: the stress of Irving and Kirkwood, in the form of
  Hardy. The forces `F k l` act on the particle `k` and come from the particle `l`; the force
  between two particles is spread over the segment between them.

## Not covered
- That the averaged fields depend little on the choice of `w`, or vary slowly. Nothing of this is
  needed for the balance laws, which hold for every weight.

## References
- J. H. Irving, J. G. Kirkwood, *The statistical mechanical theory of transport processes. IV. The
  equations of hydrodynamics*, J. Chem. Phys. **18** (1950) 817
- R. J. Hardy, *Formulas for determining local properties in molecular-dynamics simulations:
  shock waves*, J. Chem. Phys. **76** (1982) 622
-/

@[expose] public section

open MeasureTheory PhysicsMath.Mathematics
open scoped ContDiff

namespace PhysicsMath.ContinuumMechanics.FromParticles

/-- A weight function for spatial averages: smooth, positive, with integral one. -/
structure Averaging where
  /-- The weight `w(r)` of a particle at the separation `r` from the point of observation. -/
  weight : (Fin 3 → ℝ) → ℝ
  contDiff : ContDiff ℝ ∞ weight
  /-- Positivity keeps the density positive. -/
  pos : ∀ r, 0 < weight r
  integrable : Integrable weight
  integral_eq_one : ∫ r, weight r = 1

/-- The position in space of the event `p`. -/
def space (p : Event) : Fin 3 → ℝ := fun i => p i.succ

variable {ι : Type*} [Fintype ι] (w : (Fin 3 → ℝ) → ℝ) (m : ι → ℝ) (X : ι → ℝ → Fin 3 → ℝ)

/-- The weight `w(x - X k t)` of the particle `k` at the event `p = (t, x)`. -/
def kernel (k : ι) : ScalarField := fun p => w (space p - X k (p 0))

/-- The number of particles per volume, `∑ w(x - x_k)`. -/
def numberDensity : ScalarField := fun p => ∑ k, kernel w X k p

/-- The mass density `ρ = ∑ m_k w(x - x_k)`. -/
def density : ScalarField := fun p => ∑ k, m k * kernel w X k p

/-- The momentum density `ρ v = ∑ m_k v_k w(x - x_k)`. -/
noncomputable def momentumDensity : VectorField :=
  fun p i => ∑ k, m k * deriv (X k) (p 0) i * kernel w X k p

/-- The mean velocity `v = (∑ m_k v_k w) / ρ`. -/
noncomputable def velocityField : VectorField :=
  fun p i => momentumDensity w m X p i / density w m X p

/-- The body force per volume `f = ∑ m_k b(t, x_k) w(x - x_k)`, where `b` is given per mass. -/
def forceDensity (b : VectorField) : VectorField :=
  fun p i => ∑ k, m k * b (event (p 0) (X k (p 0))) i * kernel w X k p

/-- The mean body force per mass `f / ρ`. -/
noncomputable def meanBodyForce (b : VectorField) : VectorField :=
  fun p i => forceDensity w m X b p i / density w m X p

/-- The weight `∫₀¹ w(x - x_l - s (x_k - x_l)) ds` of the bond between the particles `k` and `l`. -/
noncomputable def bondWeight (k l : ι) : ScalarField :=
  fun p => segmentAverage w (X k (p 0)) (X l (p 0)) (space p)

/-- The kinetic part of the stress, `-∑ m_k (v_k - v) ⊗ (v_k - v) w`: momentum carried by the
motion of the particles relative to the mean velocity. -/
noncomputable def kineticStress : TensorField :=
  fun p => Matrix.of fun i j => -∑ k, m k * (deriv (X k) (p 0) i - velocityField w m X p i)
    * (deriv (X k) (p 0) j - velocityField w m X p j) * kernel w X k p

/-- The part of the stress from the forces between the particles,
`-½ ∑ F_kl ⊗ (x_k - x_l) ∫₀¹ w(x - x_l - s (x_k - x_l)) ds`. The terms with `k = l` vanish. -/
noncomputable def interactionStress (F : ι → ι → ℝ → Fin 3 → ℝ) : TensorField :=
  fun p => Matrix.of fun i j =>
    -(1 / 2) * ∑ k, ∑ l, F k l (p 0) i * (X k (p 0) j - X l (p 0) j) * bondWeight w X k l p

/-- The **stress of a system of particles** (Irving and Kirkwood, Hardy). -/
noncomputable def stress (F : ι → ι → ℝ → Fin 3 → ℝ) : TensorField :=
  fun p => kineticStress w m X p + interactionStress w X F p

end PhysicsMath.ContinuumMechanics.FromParticles
