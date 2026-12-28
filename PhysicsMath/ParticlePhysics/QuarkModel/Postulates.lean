module

public import PhysicsMath.Mathematics.SingletTensors

/-!
# Postulates of the quark model of hadrons

A state of several quarks and antiquarks is a complex function of one label per constituent; the
label of a constituent consists of its colour and of everything else (flavour, spin, orbital
state). The kinds of quarks, their charges and their spin describe the system and are inputs. Two
physical assumptions are made.

## Physical assumptions
- `IsHadronState`: **observed hadrons are colour singlets**. The state is not zero, and it is
  invariant under `SU(n)` acting on the colour labels (quarks with `g`, antiquarks with `ḡ`).
- `IsPauliState`: **a state of several quarks is antisymmetric** under the exchange of two of them
  (the Pauli principle).

## What is not derived
Confinement, the statement that only colour singlets occur as particles, is **not** proved here or
anywhere in this library: `GaugeTheory/Lattice` has the area law of Wilson loops at strong coupling
only. The Pauli principle is not derived from a quantum field theory (no spin–statistics theorem).
Both predicates say which vectors are allowed as states; nothing is said about dynamics, so no
claim is made that a state with a given quark content exists as a bound state with a mass.

## References
- O. W. Greenberg, *Spin and unitary-spin independence in a paraquark model of baryons and
  mesons*, Phys. Rev. Lett. 13, 598 (1964)
- M. Y. Han, Y. Nambu, *Three-triplet model with double SU(3) symmetry*, Phys. Rev. 139, B1006
  (1965)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.QuarkModel

open PhysicsMath.Mathematics

variable {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- **Observed hadrons are colour singlets.** `ψ` is a state of constituents labelled by `ι`, each
with a colour in `α` and further labels in `β`; `σ i` says that `i` is an antiquark. -/
structure IsHadronState (σ : ι → Bool) (ψ : (ι → α × β) → ℂ) : Prop where
  /-- The state is not the zero vector. -/
  ne_zero : ψ ≠ 0
  /-- For all values of the other labels the dependence on the colours is invariant under
  `SU(n)`. -/
  singlet : ∀ b : ι → β, IsSingletTensor σ fun a => ψ fun i => (a i, b i)

/-- **The Pauli principle**: the state `ψ` of several quarks changes sign when the labels of two of
them are exchanged. -/
structure IsPauliState (ψ : (ι → β) → ℂ) : Prop where
  /-- Exchanging two quarks changes the sign. -/
  exchange : ∀ i j, i ≠ j → ∀ a, ψ (a ∘ Equiv.swap i j) = -ψ a

end PhysicsMath.ParticlePhysics.QuarkModel
