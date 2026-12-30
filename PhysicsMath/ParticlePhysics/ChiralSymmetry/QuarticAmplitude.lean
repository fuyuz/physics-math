module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import PhysicsMath.Mathematics.SymmetrizationDiagonal
public import PhysicsMath.SpaceTime.Minkowski.Basic

/-!
# The amplitude of a quartic interaction at tree level

A term of fourth degree in the fields and their first derivatives gives, at lowest order, the
scattering amplitude of two particles into two. The rule used here: the four particles are plane
waves `e^(-ip·x)` with all momenta incoming, so `∂_μ → -ip_μ`, and the amplitude is the sum over
all 24 ways to put the four waves into the four places of the term.

A quartic term is given by a multilinear form `Q` of four copies of the values `(φ, ∂φ)` of the
fields at one point, the Lagrangian term being `Q (w, w, w, w)`. The amplitude depends only on this
term and not on the choice of `Q` (`quarticAmplitude_eq_of_diagonal`).

## Physical assumptions
The rule is an input; it is the lowest order of perturbation theory (tree level), which this
library does not derive from a quantum field theory.

## Main definitions
- `FieldJet N`: the values of `N` fields and of their first derivatives at a point
- `incomingWave p a`: the plane wave of one particle
- `quarticAmplitude Q w`

## Main results
- `quarticAmplitude_eq_of_diagonal`: the amplitude is determined by the Lagrangian term

## References
- S. Weinberg, *Phenomenological Lagrangians*, Physica A 96, 327 (1979)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.ChiralSymmetry

open Complex PhysicsMath.SpaceTime.Minkowski PhysicsMath.Mathematics

variable {N : ℕ}

/-- The values `φ_a` and `∂_μ φ_a` of `N` fields at a point. -/
abbrev FieldJet (N : ℕ) := (Fin N → ℂ) × (Fin 4 → Fin N → ℂ)

/-- The linear form `φ_a`. -/
def valueForm (a : Fin N) : FieldJet N →ₗ[ℂ] ℂ :=
  LinearMap.proj a ∘ₗ LinearMap.fst ℂ _ _

/-- The linear form `∂_μ φ_a`. -/
def derivForm (μ : Fin 4) (a : Fin N) : FieldJet N →ₗ[ℂ] ℂ :=
  LinearMap.proj a ∘ₗ LinearMap.proj μ ∘ₗ LinearMap.snd ℂ _ _

@[simp]
theorem valueForm_apply (a : Fin N) (w : FieldJet N) : valueForm a w = w.1 a := rfl

@[simp]
theorem derivForm_apply (μ : Fin 4) (a : Fin N) (w : FieldJet N) : derivForm μ a w = w.2 μ a :=
  rfl

/-- The product of four linear forms, as a quartic form. -/
noncomputable def quarticProduct (ℓ₀ ℓ₁ ℓ₂ ℓ₃ : FieldJet N →ₗ[ℂ] ℂ) :
    (Fin 4 → FieldJet N) →ₘₗ[ℂ] ℂ :=
  (MultilinearMap.mkPiAlgebra ℂ (Fin 4) ℂ).compLinearMap ![ℓ₀, ℓ₁, ℓ₂, ℓ₃]

@[simp]
theorem quarticProduct_apply (ℓ₀ ℓ₁ ℓ₂ ℓ₃ : FieldJet N →ₗ[ℂ] ℂ) (w : Fin 4 → FieldJet N) :
    quarticProduct ℓ₀ ℓ₁ ℓ₂ ℓ₃ w = ℓ₀ (w 0) * ℓ₁ (w 1) * ℓ₂ (w 2) * ℓ₃ (w 3) := by
  simp [quarticProduct, Fin.prod_univ_four]

/-- **The plane wave** of a particle of kind `a` with the incoming momentum `p`: the field `a`
has the value `1` and the derivative `∂_μ = -i p_μ`. -/
noncomputable def incomingWave (p : FourVector) (a : Fin N) : FieldJet N :=
  (Pi.single a 1, fun μ => Pi.single a (-I * (metricSign μ * p μ : ℝ)))

/-- **The amplitude** of the quartic term `Q` for the four waves `w`: the sum over all ways to put
the waves into the four places of `Q`. -/
noncomputable def quarticAmplitude (Q : (Fin 4 → FieldJet N) →ₘₗ[ℂ] ℂ)
    (w : Fin 4 → FieldJet N) : ℂ :=
  ∑ σ : Equiv.Perm (Fin 4), Q (w ∘ σ)

/-- **The amplitude depends only on the Lagrangian term** `v ↦ Q (v, v, v, v)`. -/
theorem quarticAmplitude_eq_of_diagonal {Q Q' : (Fin 4 → FieldJet N) →ₘₗ[ℂ] ℂ}
    (h : ∀ v : FieldJet N, Q (fun _ => v) = Q' fun _ => v) (w : Fin 4 → FieldJet N) :
    quarticAmplitude Q w = quarticAmplitude Q' w := by
  simp only [quarticAmplitude, sum_perm_eq_sum_diagonal, h]

theorem quarticAmplitude_add (Q Q' : (Fin 4 → FieldJet N) →ₘₗ[ℂ] ℂ) (w : Fin 4 → FieldJet N) :
    quarticAmplitude (Q + Q') w = quarticAmplitude Q w + quarticAmplitude Q' w :=
  Finset.sum_add_distrib

theorem quarticAmplitude_smul (c : ℂ) (Q : (Fin 4 → FieldJet N) →ₘₗ[ℂ] ℂ)
    (w : Fin 4 → FieldJet N) : quarticAmplitude (c • Q) w = c * quarticAmplitude Q w :=
  (Finset.mul_sum ..).symm

end PhysicsMath.ParticlePhysics.ChiralSymmetry
