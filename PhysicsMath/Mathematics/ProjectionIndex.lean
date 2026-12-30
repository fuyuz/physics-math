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
- `finrank_sub_finrank_of_involutive`: the same for two Hermitian involutions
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

/-! ### Involutions -/

/-- For a Hermitian `S` with `S² = 1` the matrix `(1 + S)/2` is the orthogonal projection on the
eigenvectors of eigenvalue `1`; its kernel consists of those of eigenvalue `-1`. -/
private theorem half_one_add_involution [DecidableEq n] {S : Matrix n n ℂ} (hS : S.IsHermitian)
    (hS2 : S * S = 1) :
    ((1 / 2 : ℂ) • (1 + S)).IsHermitian
      ∧ (1 / 2 : ℂ) • (1 + S) * ((1 / 2 : ℂ) • (1 + S)) = (1 / 2 : ℂ) • (1 + S)
      ∧ (∀ x, x ∈ LinearMap.range ((1 / 2 : ℂ) • (1 + S)).mulVecLin ↔ S *ᵥ x = x)
      ∧ (∀ x, x ∈ LinearMap.ker ((1 / 2 : ℂ) • (1 + S)).mulVecLin ↔ S *ᵥ x = -x) := by
  have hi : (1 / 2 : ℂ) • (1 + S) * ((1 / 2 : ℂ) • (1 + S)) = (1 / 2 : ℂ) • (1 + S) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hS2]
    module
  have happ : ∀ x, ((1 / 2 : ℂ) • (1 + S)) *ᵥ x = (1 / 2 : ℂ) • (x + S *ᵥ x) := fun x => by
    rw [smul_mulVec, add_mulVec, one_mulVec]
  refine ⟨?_, hi, fun x => ?_, fun x => ?_⟩
  · rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_one, hS.eq]
    simp
  · constructor
    · rintro ⟨y, rfl⟩
      have e : S * ((1 / 2 : ℂ) • (1 + S)) = (1 / 2 : ℂ) • (1 + S) := by
        rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, hS2, add_comm]
      rw [mulVecLin_apply, mulVec_mulVec, e]
    · intro hx
      refine ⟨x, ?_⟩
      rw [mulVecLin_apply, happ, hx]
      module
  · rw [LinearMap.mem_ker, mulVecLin_apply, happ, smul_eq_zero, or_iff_right (by norm_num),
      add_comm, add_eq_zero_iff_eq_neg]

/-- **The relative index of two Hermitian involutions** `S` and `T`: if `V` consists of the `x`
with `S x = x`, `T x = -x` and `W` of those with `T x = x`, `S x = -x`, then
`dim V - dim W = (tr S - tr T)/2`. -/
theorem finrank_sub_finrank_of_involutive [DecidableEq n] {S T : Matrix n n ℂ}
    (hS : S.IsHermitian) (hS2 : S * S = 1) (hT : T.IsHermitian) (hT2 : T * T = 1)
    {V W : Submodule ℂ (n → ℂ)} (hV : ∀ x, x ∈ V ↔ S *ᵥ x = x ∧ T *ᵥ x = -x)
    (hW : ∀ x, x ∈ W ↔ T *ᵥ x = x ∧ S *ᵥ x = -x) :
    (finrank ℂ V : ℂ) - finrank ℂ W = (S.trace - T.trace) / 2 := by
  obtain ⟨hP, hP2, hPr, hPk⟩ := half_one_add_involution hS hS2
  obtain ⟨hQ, hQ2, hQr, hQk⟩ := half_one_add_involution hT hT2
  have hV' : V = LinearMap.range ((1 / 2 : ℂ) • (1 + S)).mulVecLin
      ⊓ LinearMap.ker ((1 / 2 : ℂ) • (1 + T)).mulVecLin := by
    ext x
    rw [Submodule.mem_inf, hPr, hQk, hV]
  have hW' : W = LinearMap.range ((1 / 2 : ℂ) • (1 + T)).mulVecLin
      ⊓ LinearMap.ker ((1 / 2 : ℂ) • (1 + S)).mulVecLin := by
    ext x
    rw [Submodule.mem_inf, hQr, hPk, hW]
  rw [hV', hW', finrank_inf_ker_sub_finrank_inf_ker hP hP2 hQ hQ2]
  simp only [trace_smul, trace_add, smul_eq_mul]
  ring

end PhysicsMath.Mathematics
