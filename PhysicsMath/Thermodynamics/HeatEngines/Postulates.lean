module

public import PhysicsMath.Thermodynamics.HeatEngines.Basic

/-!
# Postulates on heat engines

The set `P` consists of the records of the cycles that are possible in nature. The first law and
Kelvin's statement of the second law, with three assumptions about what can be done, are separate
predicates on `P`. No assumption is an `axiom`; each theorem lists the ones it uses. A further
structure says what is assumed about the processes between the states of a system.

## Physical assumptions
- **Combination** (`IsCombinable`): two cycles can be run one after the other.
- **First law for cycles** (`SatisfiesFirstLaw`): the work delivered in a cycle is the total heat
  absorbed.
- **Dissipation** (`HasDissipation`): work can be turned entirely into heat given to any reservoir,
  for example by friction.
- **Kelvin's statement of the second law** (`SatisfiesKelvin`): no cycle that exchanges heat with
  only one reservoir delivers positive work.
- **Reversible engines** (`HasReversibleEngines`): between any two different reservoirs there are
  reversible cycles of every size, such as ideally slow Carnot cycles.
- **Processes of a system** (`IsProcessSystem`): processes can be run one after the other, a process
  from a state to itself is a cycle, and any two states are joined by a reversible process.

Scaling a cycle by a real number is not assumed, and neither is the existence of the trivial cycle:
it follows from dissipation whenever there is a reservoir.

## Not covered
- A continuum of reservoirs, and the matter of the reservoirs themselves (see `Basic.lean`).

## References
- E. Fermi, *Thermodynamics*, chapters II–IV
- H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, §4
-/

@[expose] public section

namespace PhysicsMath.Thermodynamics.HeatEngines

variable {Θ X : Type*}

/-- **Combination**: if two cycles are possible, so is running one after the other; their heats and
works add. -/
def IsCombinable (P : Set (Record Θ)) : Prop := ∀ a ∈ P, ∀ b ∈ P, a + b ∈ P

/-- **First law of thermodynamics for cycles**: since the working system returns to its initial
state, the work that it delivers equals the total heat that it absorbs. -/
def SatisfiesFirstLaw (P : Set (Record Θ)) : Prop := ∀ c ∈ P, c.2 = totalHeat c.1

/-- **Dissipation**: any amount `q` of work can be turned into heat given to any reservoir `θ`, with
no other effect. -/
def HasDissipation (P : Set (Record Θ)) : Prop :=
  ∀ θ : Θ, ∀ q : ℝ, 0 ≤ q → (Finsupp.single θ (-q), -q) ∈ P

/-- **Kelvin's statement of the second law**: a cycle that exchanges heat with only one reservoir
delivers no positive work. -/
def SatisfiesKelvin (P : Set (Record Θ)) : Prop :=
  ∀ (θ : Θ) (q W : ℝ), (Finsupp.single θ q, W) ∈ P → W ≤ 0

/-- **Reversible engines**: for any two different reservoirs `θ₁`, `θ₂` and every `q > 0` there is a
reversible cycle that exchanges heat only with these two and absorbs `q` from `θ₁`. Negative `q`
are obtained by running the cycle backwards. -/
def HasReversibleEngines (P : Set (Record Θ)) : Prop :=
  ∀ θ₁ θ₂ : Θ, θ₁ ≠ θ₂ → ∀ q : ℝ, 0 < q →
    ∃ c, IsReversible P c ∧ IsBetween θ₁ θ₂ c ∧ c.1 θ₁ = q

/-- **The processes of a system** with states `X`, where `Proc x y` consists of the records of the
processes that take the system from `x` to `y`, and `P` of the records of the possible cycles. -/
structure IsProcessSystem (P : Set (Record Θ)) (Proc : X → X → Set (Record Θ)) : Prop where
  /-- A process from `x` to `y` followed by one from `y` to `z` is a process from `x` to `z`. -/
  comp : ∀ {x y z : X} {a b : Record Θ}, a ∈ Proc x y → b ∈ Proc y z → a + b ∈ Proc x z
  /-- A process that returns the system to its initial state is a cycle. -/
  cycle : ∀ x : X, Proc x x ⊆ P
  /-- Any two states are joined by a reversible process. -/
  connected : ∀ x y : X, ∃ a ∈ Proc x y, -a ∈ Proc y x

end PhysicsMath.Thermodynamics.HeatEngines
