module

public import Mathlib.Data.List.Rotate
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The trace of a product is invariant under rotations of the factors

For matrices over a commutative semiring the trace of an ordered product `M_0 ⋯ M_{L-1}` does not
change if the factors are shifted cyclically. Pure algebra; no physical assumption is used.

## Main results
- `trace_prod_ofFn_rotate`
-/

@[expose] public section

open Matrix

namespace PhysicsMath.Mathematics

/-- The trace of an ordered product of matrices is invariant under rotations of the factors. -/
theorem trace_prod_ofFn_rotate {m R : Type*} [Fintype m] [DecidableEq m] [CommSemiring R]
    {L : ℕ} [NeZero L] (f : Fin L → Matrix m m R) (x : Fin L) :
    trace (List.ofFn fun i => f (i + x)).prod = trace (List.ofFn f).prod := by
  have h : (List.ofFn fun i => f (i + x)) = (List.ofFn f).rotate x :=
    List.ext_getElem (by simp) fun k _ _ => by simp [List.getElem_rotate, Fin.add_def]
  rw [h, List.rotate_eq_drop_append_take (by simp), List.prod_append, trace_mul_comm,
    ← List.prod_append, List.take_append_drop]

end PhysicsMath.Mathematics
