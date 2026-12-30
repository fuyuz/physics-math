module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Postulates: the canonical anticommutation relations

Fermions are described by operators `a(f)` on a Hilbert space `K`, one for every single-particle
state `f ∈ L`, with `a(f)` conjugate-linear in `f` and

`{a(f), a(g)} = 0`, `{a(f), a(g)†} = ⟪f, g⟫`.

## Physical assumptions
- The canonical anticommutation relations `IsCAR a`, a definition of what a system of fermionic
  modes is. Existence is shown in `Space.lean`, the consequences are drawn in `Relations.lean`.

## Main definitions
- `IsCAR a`: the relations

## References
- P. Jordan, E. Wigner, *Über das Paulische Äquivalenzverbot*, Z. Phys. **47**, 631 (1928)
-/

@[expose] public section

open ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.QuantumFieldTheory.FermionicFock

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The **canonical anticommutation relations** for the annihilation operators `a(f)`; the
creation operator is `a(f)† = star (a f)`. -/
structure IsCAR (a : L → (K →L[ℂ] K)) : Prop where
  /-- `a(f + g) = a(f) + a(g)`. -/
  map_add : ∀ f g, a (f + g) = a f + a g
  /-- `a(c f) = c̄ a(f)`. -/
  map_smul : ∀ (c : ℂ) f, a (c • f) = conj c • a f
  /-- `{a(f), a(g)} = 0`. -/
  anticomm : ∀ f g, a f * a g + a g * a f = 0
  /-- `{a(f), a(g)†} = ⟪f, g⟫`. -/
  anticomm_star : ∀ f g, a f * star (a g) + star (a g) * a f = ⟪f, g⟫_ℂ • 1

end PhysicsMath.QuantumFieldTheory.FermionicFock
