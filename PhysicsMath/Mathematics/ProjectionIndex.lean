module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Trace

/-!
# The relative index of two orthogonal projections

For Hermitian idempotent matrices `P`, `Q` with ranges `U`, `W`,
`dim (U ∩ W^⊥) - dim (U^⊥ ∩ W) = tr P - tr Q`: the map `Q P` and its adjoint `P Q` have the same
rank.

## Main results
- `trace_eq_finrank_range_of_idempotent`
- `finrank_inf_ker_sub_finrank_inf_ker`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Module
open scoped ComplexOrder

variable {n : Type*} [Fintype n] {P Q : Matrix n n ℂ}

/-- The trace of an idempotent matrix is the dimension of its range. -/
theorem trace_eq_finrank_range_of_idempotent (hP : P * P = P) :
    P.trace = finrank ℂ (LinearMap.range P.mulVecLin) := by
  have h : IsIdempotentElem P.mulVecLin := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← mulVecLin_mul, hP]
  rw [← trace_mulVecLin_eq, (LinearMap.IsIdempotentElem.isProj_range _ h).trace]

private theorem finrank_range_inf_ker (P Q : Matrix n n ℂ) :
    finrank ℂ (LinearMap.range P.mulVecLin ⊓ LinearMap.ker Q.mulVecLin : Submodule ℂ (n → ℂ))
      + (Q * P).rank = finrank ℂ (LinearMap.range P.mulVecLin) := by
  have h := LinearMap.finrank_range_add_finrank_ker
    (Q.mulVecLin.domRestrict (LinearMap.range P.mulVecLin))
  have h1 : LinearMap.range (Q.mulVecLin.domRestrict (LinearMap.range P.mulVecLin))
      = LinearMap.range (Q * P).mulVecLin := by
    rw [LinearMap.range_domRestrict, mulVecLin_mul, LinearMap.range_comp]
  have h2 : finrank ℂ (LinearMap.ker (Q.mulVecLin.domRestrict (LinearMap.range P.mulVecLin)))
      = finrank ℂ (LinearMap.range P.mulVecLin ⊓ LinearMap.ker Q.mulVecLin :
        Submodule ℂ (n → ℂ)) := by
    rw [LinearMap.ker_domRestrict, ← Submodule.map_comap_subtype]
    exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq
  rw [h1, h2] at h
  rw [← finrank_range_mulVecLin, add_comm, h]

/-- `dim (range P ∩ ker Q) - dim (ker P ∩ range Q) = tr P - tr Q`. -/
theorem finrank_inf_ker_sub_finrank_inf_ker (hP : P.IsHermitian) (hP2 : P * P = P)
    (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q) :
    (finrank ℂ (LinearMap.range P.mulVecLin ⊓ LinearMap.ker Q.mulVecLin :
          Submodule ℂ (n → ℂ)) : ℂ)
        - finrank ℂ (LinearMap.range Q.mulVecLin ⊓ LinearMap.ker P.mulVecLin :
          Submodule ℂ (n → ℂ))
      = P.trace - Q.trace := by
  have h : (Q * P).rank = (P * Q).rank := by
    rw [← rank_conjTranspose, conjTranspose_mul, hP.eq, hQ.eq]
  rw [trace_eq_finrank_range_of_idempotent hP2, trace_eq_finrank_range_of_idempotent hQ2,
    ← finrank_range_inf_ker P Q, ← finrank_range_inf_ker Q P, h]
  push_cast
  ring

end PhysicsMath.Mathematics
