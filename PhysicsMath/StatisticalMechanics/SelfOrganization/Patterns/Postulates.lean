module

public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Postulates of reaction and diffusion

Substances `s : σ` on a line; `c t x s` is the concentration and `j t x s` the flux density of
`s` at the time `t` and the position `x`, and `R` gives the net rate at which the reactions
produce each substance.

## Physical assumptions
- **Balance of the substances** (`ObeysSpeciesBalance`): `∂ₜc + ∂ₓj = R(c)`. A substance changes
  in a volume only by flowing through its boundary or by reactions.
- **Fick's law of diffusion** (`ObeysFickLaw`): `j_s = -D_s ∂ₓc_s`, with constant diffusion
  coefficients and no coupling between the substances.

Fick's law is meant for dilute solutes in a solvent at rest, at a uniform temperature, without
electric forces. It is **not derived** here: it holds for particles that exclude each other on a
lattice (`ExclusionProcesses`), and the diffusion equation for independent Brownian particles
(`BrownianMotion`), but not for substances that react. The rates `R` may be those of mass action
(`ReactionNetworks`). Not covered: cross diffusion, flow, more than one space dimension.

Satisfiability: the modes of `Turing.lean` (`obeys_turingMode`).

## References
- A. Fick, *Ueber Diffusion*, Ann. Phys. Chem. **170**, 59 (1855)
- A. M. Turing, *The chemical basis of morphogenesis*, Philos. Trans. R. Soc. B **237**, 37 (1952)
-/

@[expose] public section

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

variable {σ : Type*}

/-- **Fick's law**: the flux is against the gradient, `j_s = -D_s ∂ₓc_s`. -/
def ObeysFickLaw (D : σ → ℝ) (c j : ℝ → ℝ → σ → ℝ) : Prop :=
  ∀ t x s, ∃ cx, HasDerivAt (fun y => c t y s) cx x ∧ j t x s = -(D s * cx)

/-- **Balance of the substances** with sources by reactions: `∂ₜc + ∂ₓj = R(c)`. -/
def ObeysSpeciesBalance (R : (σ → ℝ) → σ → ℝ) (c j : ℝ → ℝ → σ → ℝ) : Prop :=
  ∀ t x s, ∃ jx, HasDerivAt (fun y => j t y s) jx x
    ∧ HasDerivAt (fun u => c u x s) (R (c t x) s - jx) t

end PhysicsMath.StatisticalMechanics.SelfOrganization
