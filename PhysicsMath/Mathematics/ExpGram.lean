module

public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# The exponential of the inner product is a positive kernel

`(x, y) ↦ e^{⟪x, y⟫}` is positive semidefinite: it is a sum of Hadamard powers of the Gram
matrix, which are positive by the Schur product theorem. Pure mathematics; no physical
assumption is used.

## Main results
- `posSemidef_inner_pow`
- `sum_exp_inner_nonneg`
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder Nat

namespace PhysicsMath.Mathematics

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The Hadamard powers of a Gram matrix are positive semidefinite. -/
theorem posSemidef_inner_pow [Finite ι] (v : ι → E) (n : ℕ) :
    (Matrix.of fun i j => ⟪v i, v j⟫_ℂ ^ n).PosSemidef := by
  induction n with
  | zero =>
    convert Matrix.posSemidef_vecMulVec_self_star (fun _ : ι => (1 : ℂ)) using 1
    ext i j
    simp [vecMulVec_apply]
  | succ n ih =>
    convert ih.hadamard (Matrix.posSemidef_gram ℂ v) using 1
    ext i j
    simp [pow_succ, gram]

/-- **The kernel `e^{⟪x, y⟫}` is positive**: `∑ conj (c i) c j e^{⟪v i, v j⟫} ≥ 0`. -/
theorem sum_exp_inner_nonneg (s : Finset ι) (v : ι → E) (c : ι → ℂ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, conj (c i) * c j * Complex.exp ⟪v i, v j⟫_ℂ := by
  have h : HasSum (fun n : ℕ => ∑ i ∈ s, ∑ j ∈ s,
      conj (c i) * c j * (⟪v i, v j⟫_ℂ ^ n / n !))
      (∑ i ∈ s, ∑ j ∈ s, conj (c i) * c j * Complex.exp ⟪v i, v j⟫_ℂ) := by
    refine hasSum_sum fun i _ => hasSum_sum fun j _ => HasSum.mul_left _ ?_
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  refine h.nonneg fun n => ?_
  have h1 := (posSemidef_inner_pow (fun i : s => v i) n).dotProduct_mulVec_nonneg
    (fun i : s => c i)
  have h2 : ∑ i ∈ s, ∑ j ∈ s, conj (c i) * c j * (⟪v i, v j⟫_ℂ ^ n / n !)
      = (star (fun i : s => c i) ⬝ᵥ
          (Matrix.of fun i j : s => ⟪v i, v j⟫_ℂ ^ n) *ᵥ fun i : s => c i) / n ! := by
    simp only [dotProduct, mulVec, Pi.star_apply, of_apply, ← starRingEnd_apply,
      Finset.mul_sum, Finset.sum_div]
    rw [← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2, div_eq_mul_inv]
  exact mul_nonneg h1 (inv_nonneg.2 (Nat.cast_nonneg _))

end PhysicsMath.Mathematics
