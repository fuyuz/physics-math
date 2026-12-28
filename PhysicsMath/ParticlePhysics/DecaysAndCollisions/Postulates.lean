module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PhysicsMath.Mathematics.ThreeMomentumPhaseSpace

/-!
# Postulate: the rule that gives a rate from an amplitude

The only physical rule of this theory: Fermi's golden rule for relativistic particles. A particle
of mass `M` at rest decays into `n` particles with the momenta `p_i`, whose momenta add up to
zero and whose energies are `E_i = √(|p_i|² + m_i²)`. With `W` the sum of `|amplitude|²` over the
spins of the final state, averaged over the initial spin, the rate is the derivative at `E = M` of

`E ↦ (1/(2M)) (2π)^{4-3n} ∫_{∑ E_i ≤ E} W/∏ (2E_i) d³p₁ ⋯ d³p_{n-1}`.

The derivative with respect to the total energy is the precise meaning of the delta function
that conserves the energy. For the collision of two particles without mass at the energy `√s`
in the centre of momentum frame, the same expression with `1/(2s)` in the place of `1/(2M)`, at
`E = √s`, is the cross section. In the general form of the rule the prefactor is the inverse of
the flux factor: for the collision of two particles of the masses `mₐ`, `m_b` with the momenta
`a`, `b` it is `4 √((a·b)² - mₐ² m_b²)`, and for the decay of a particle that moves with the
momentum `P` it is `2 E_P`, with `E_P = √(|P|² + M²)`; the final momenta then add up to `P`, and
the derivative is taken at `E = E_P`. The units are `ħ = c = 1`.

## Inputs that are not derived
The amplitudes, which describe the interaction: they are definitions in the files where they are
used. The normalization `u† u = 2E` of the spinors (`SpinSums.lean`) belongs to this rule.

## Physical assumptions
- The golden rule, stated as `IsGoldenRate` for a measured rate or cross section.

## Main definitions
- `Momentum`, `particleEnergy`
- `IsGoldenRate`: the rule
- `IsDecayRate₂`, `IsDecayRate₃`: decays into two and into three particles
- `IsCrossSection`: a collision of two particles without mass into two particles
- `IsCrossSectionCM`: the same for incoming particles with masses, in the centre of momentum frame
- `IsMovingDecayRate₂`: the decay into two particles of a moving particle

## Not covered
The derivation of the rule and of the amplitudes from quantum field theory (for a level coupled to
a continuum of states, `QuantumMechanics/DecayingStates/` derives the golden rule from the
Schrödinger equation); higher orders of the perturbation theory. That the rule has a solution
for the amplitudes of this theory is shown by the theorems that compute the rates.

## References
- E. Fermi, *Versuch einer Theorie der β-Strahlen. I*, Z. Phys. **88**, 161 (1934)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §4.5
- J. D. Bjorken, S. D. Drell, *Relativistic Quantum Mechanics*, Ch. 7
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DecaysAndCollisions

open MeasureTheory Real PhysicsMath.Mathematics

/-- The momentum of a particle. -/
abbrev Momentum := EuclideanSpace ℝ (Fin 3)

/-- The energy `√(|p|² + m²)` of a particle of mass `m` and momentum `p`. -/
noncomputable def particleEnergy (m : ℝ) (p : Momentum) : ℝ := shellEnergy m ‖p‖

/-- **The golden rule**: `Γ` is the derivative at `E = E₀` of the integral of `density` over the
states of total energy at most `E`, divided by the flux factor `F` and by `(2π)^{3n-4}`, for `n`
particles in the final state. The integrals have to exist: the Lean integral of a function that
is not integrable is zero. -/
structure IsGoldenRate {X : Type*} [MeasureSpace X] (n : ℕ) (F E₀ : ℝ) (total density : X → ℝ)
    (Γ : ℝ) : Prop where
  /-- The density is integrable over the states below every energy. -/
  integrable : ∀ E, IntegrableOn density {x | total x ≤ E}
  /-- The rate is the derivative with respect to the total energy. -/
  hasDerivAt : HasDerivAt (fun E => F⁻¹ * ((2 * π) ^ (3 * n - 4))⁻¹
    * ∫ x in {x | total x ≤ E}, density x) Γ E₀

/-- **Decay into two particles**: `Γ` is the rate of a particle of mass `M` at rest that decays
into particles of the masses `m₁`, `m₂`; `W p q` is the squared amplitude, summed over the spins
of the final state and averaged over the initial spin. -/
def IsDecayRate₂ (M m₁ m₂ : ℝ) (W : Momentum → Momentum → ℝ) (Γ : ℝ) : Prop :=
  IsGoldenRate 2 (2 * M) M
    (fun p : Momentum => particleEnergy m₁ p + particleEnergy m₂ (-p))
    (fun p => W p (-p) / (4 * particleEnergy m₁ p * particleEnergy m₂ (-p))) Γ

/-- **Decay into three particles**; `W p q` is the squared amplitude for the momenta `p`, `q`
and `-p - q`. -/
def IsDecayRate₃ (M m₁ m₂ m₃ : ℝ) (W : Momentum → Momentum → ℝ) (Γ : ℝ) : Prop :=
  IsGoldenRate 3 (2 * M) M
    (fun x : Momentum × Momentum =>
      particleEnergy m₁ x.1 + particleEnergy m₂ x.2 + particleEnergy m₃ (-x.1 - x.2))
    (fun x => W x.1 x.2 / (8 * particleEnergy m₁ x.1 * particleEnergy m₂ x.2
      * particleEnergy m₃ (-x.1 - x.2))) Γ

/-- **Cross section** of a collision, at the squared centre of momentum energy `s`, of two
particles without mass into particles of the masses `m₁`, `m₂`. -/
def IsCrossSection (s m₁ m₂ : ℝ) (W : Momentum → Momentum → ℝ) (σ : ℝ) : Prop :=
  IsGoldenRate 2 (2 * s) (√s)
    (fun p : Momentum => particleEnergy m₁ p + particleEnergy m₂ (-p))
    (fun p => W p (-p) / (4 * particleEnergy m₁ p * particleEnergy m₂ (-p))) σ

/-- **Cross section in the centre of momentum frame** of a collision, at the squared energy `s`,
of two particles of the masses `mₐ`, `m_b` into particles of the masses `m₁`, `m₂`. The flux
factor is `4 √((a·b)² - mₐ² m_b²)` with `a·b = (s - mₐ² - m_b²)/2`, the product of the two
incoming four-momenta. -/
def IsCrossSectionCM (s mₐ m_b m₁ m₂ : ℝ) (W : Momentum → Momentum → ℝ) (σ : ℝ) : Prop :=
  IsGoldenRate 2 (4 * √(((s - mₐ ^ 2 - m_b ^ 2) / 2) ^ 2 - mₐ ^ 2 * m_b ^ 2)) (√s)
    (fun p : Momentum => particleEnergy m₁ p + particleEnergy m₂ (-p))
    (fun p => W p (-p) / (4 * particleEnergy m₁ p * particleEnergy m₂ (-p))) σ

/-- **Decay into two particles of a moving particle**: `Γ` is the rate of a particle of mass `M`
and momentum `P` that decays into particles of the masses `m₁`, `m₂`; `W p q` is the squared
amplitude for the final momenta `p`, `q`. The flux factor is `2 E_P`, the total energy is that of
the particle, `E_P = √(|P|² + M²)`, and the final momenta are `p` and `P - p`. -/
def IsMovingDecayRate₂ (M m₁ m₂ : ℝ) (P : Momentum) (W : Momentum → Momentum → ℝ) (Γ : ℝ) :
    Prop :=
  IsGoldenRate 2 (2 * particleEnergy M P) (particleEnergy M P)
    (fun p : Momentum => particleEnergy m₁ p + particleEnergy m₂ (P - p))
    (fun p => W p (P - p) / (4 * particleEnergy m₁ p * particleEnergy m₂ (P - p))) Γ

end PhysicsMath.ParticlePhysics.DecaysAndCollisions
