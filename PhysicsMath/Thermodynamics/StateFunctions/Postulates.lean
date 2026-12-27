module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import PhysicsMath.Thermodynamics.StateFunctions.Basic

/-!
# Postulates of the thermodynamics of a closed simple system

A closed simple system (a fixed amount of a fluid, say) has equilibrium states described by two
variables. The states form an open set `Ω` in `ℝ × ℝ`, in any coordinates, and temperature `T`,
pressure `p`, volume `V`, entropy `S` and internal energy `U` are functions on it. No assumption is
an `axiom`; each theorem lists the ones it uses.

## Physical assumptions
- **Fundamental relation** (`IsFundamentalRelation`): `dU = T dS - p dV`. This is the first and
  second law for a closed simple system in equilibrium: along a quasi-static reversible change the
  heat taken up is `T dS` and the work done by the system is `p dV`. `T`, `p`, `V`, `S` are
  continuously differentiable and `U` is differentiable (hence continuously differentiable).
- **Coexistence of two phases** (`IsCoexistence`): two phases of a substance that are in
  equilibrium with each other have equal molar Gibbs energies. It is assumed here; this theory
  treats closed systems only, and does not derive it from an exchange of matter.

## Not covered
- Open systems with varying amounts of matter, more than two degrees of freedom (mixtures,
  electric or magnetic work, ...), irreversible processes, and the third law.
- Positivity of `T` and the second law as an inequality are not part of the fundamental relation.

## Main definitions
- `IsFundamentalRelation Ω T p V S U`, `IsCoexistence g₁ g₂ pc T₀`

## References
- H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed., Ch. 2, 5, 7, 9
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, Part 1, §14–16, §82
-/

@[expose] public section

open Filter
open scoped Topology

namespace PhysicsMath.Thermodynamics.StateFunctions

/-- **Fundamental relation** `dU = T dS - p dV` on the open set of states `Ω`, as an equation
between Fréchet derivatives: the first and second law for a closed simple system in
equilibrium. -/
structure IsFundamentalRelation (Ω : Set (ℝ × ℝ)) (T p V S U : ℝ × ℝ → ℝ) : Prop where
  isOpen : IsOpen Ω
  contDiffOn_temperature : ContDiffOn ℝ 1 T Ω
  contDiffOn_pressure : ContDiffOn ℝ 1 p Ω
  contDiffOn_volume : ContDiffOn ℝ 1 V Ω
  contDiffOn_entropy : ContDiffOn ℝ 1 S Ω
  /-- `dU = T dS - p dV` at every state. -/
  fundamental : ∀ x ∈ Ω, HasFDerivAt U (T x • fderiv ℝ S x - p x • fderiv ℝ V x) x

/-- **Condition of coexistence** of two phases with molar Gibbs energies `g₁`, `g₂`, functions of
`(T, p)`: for all temperatures near `T₀`, the two are equal on the curve `p = pc T`. -/
def IsCoexistence (g₁ g₂ : ℝ × ℝ → ℝ) (pc : ℝ → ℝ) (T₀ : ℝ) : Prop :=
  ∀ᶠ τ in 𝓝 T₀, g₁ (τ, pc τ) = g₂ (τ, pc τ)

namespace IsFundamentalRelation

variable {Ω : Set (ℝ × ℝ)} {T p V S U : ℝ × ℝ → ℝ} {x : ℝ × ℝ}

theorem differentiableAt_temperature (h : IsFundamentalRelation Ω T p V S U) (hx : x ∈ Ω) :
    DifferentiableAt ℝ T x :=
  (h.contDiffOn_temperature.differentiableOn one_ne_zero).differentiableAt (h.isOpen.mem_nhds hx)

theorem differentiableAt_pressure (h : IsFundamentalRelation Ω T p V S U) (hx : x ∈ Ω) :
    DifferentiableAt ℝ p x :=
  (h.contDiffOn_pressure.differentiableOn one_ne_zero).differentiableAt (h.isOpen.mem_nhds hx)

theorem differentiableAt_volume (h : IsFundamentalRelation Ω T p V S U) (hx : x ∈ Ω) :
    DifferentiableAt ℝ V x :=
  (h.contDiffOn_volume.differentiableOn one_ne_zero).differentiableAt (h.isOpen.mem_nhds hx)

theorem differentiableAt_entropy (h : IsFundamentalRelation Ω T p V S U) (hx : x ∈ Ω) :
    DifferentiableAt ℝ S x :=
  (h.contDiffOn_entropy.differentiableOn one_ne_zero).differentiableAt (h.isOpen.mem_nhds hx)

theorem differentiableAt_energy (h : IsFundamentalRelation Ω T p V S U) (hx : x ∈ Ω) :
    DifferentiableAt ℝ U x :=
  (h.fundamental x hx).differentiableAt

/-- The fundamental relation for the first partial derivatives. -/
theorem partialFst_energy (h : IsFundamentalRelation Ω T p V S U) (hx : x ∈ Ω) :
    partialFst U x = T x * partialFst S x - p x * partialFst V x := by
  simp [partialFst, (h.fundamental x hx).fderiv]

/-- The fundamental relation for the second partial derivatives. -/
theorem partialSnd_energy (h : IsFundamentalRelation Ω T p V S U) (hx : x ∈ Ω) :
    partialSnd U x = T x * partialSnd S x - p x * partialSnd V x := by
  simp [partialSnd, (h.fundamental x hx).fderiv]

end IsFundamentalRelation

end PhysicsMath.Thermodynamics.StateFunctions
