module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Instances.Matrix

/-!
# Topology of the groups `ℤˣ` and `U(n)`

Instances that are needed to integrate over these groups. Pure analysis; no physical assumption is
used.

## Main results
- `ℤˣ`, with its discrete σ-algebra, is a Borel space
- the unitary group of a finite dimension is a compact, second countable topological group
-/

@[expose] public section

open Matrix

namespace PhysicsMath.Mathematics

/-- The group `ℤˣ = {1, -1}` with its discrete σ-algebra is a Borel space. -/
instance : BorelSpace ℤˣ := by
  have : MeasurableSingletonClass ℤˣ :=
    ⟨fun u => ⟨{(u : ℤ)}, MeasurableSet.singleton _, by
      ext v
      exact Units.val_inj⟩⟩
  exact ⟨by rw [borel_eq_top_of_discrete]; exact (MeasurableSpace.ext fun s =>
    ⟨fun _ => trivial, fun _ => (Set.toFinite s).measurableSet⟩)⟩

variable (α : Type*) [Fintype α] [DecidableEq α]

instance : SecondCountableTopology (Matrix α α ℂ) :=
  inferInstanceAs (SecondCountableTopology (α → α → ℂ))

instance : SecondCountableTopology (unitaryGroup α ℂ) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

instance : CompactSpace (unitaryGroup α ℂ) :=
  isCompact_iff_compactSpace.mp Matrix.isCompact_unitary

instance : IsTopologicalGroup (unitaryGroup α ℂ) :=
  inferInstanceAs (IsTopologicalGroup (unitary (Matrix α α ℂ)))

end PhysicsMath.Mathematics
