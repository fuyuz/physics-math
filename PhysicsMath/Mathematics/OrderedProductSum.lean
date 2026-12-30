module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Sums of ordered products

The distributive law for products in a noncommutative ring, and the Kronecker product of two
ordered products of matrices. Both are used for matrix product states.

## Main results
- `sum_prod_ofFn`: the sum over all choices of an ordered product is the ordered product of the sums
- `prod_ofFn_kronecker`, `prod_ofFn_smul`
-/

@[expose] public section

open Matrix Finset
open scoped Kronecker

namespace PhysicsMath.Mathematics

/-- The sum over all choices of the factors of an ordered product is the product of the sums. -/
theorem sum_prod_ofFn {ι R : Type*} [Fintype ι] [Semiring R] {L : ℕ} (f : Fin L → ι → R) :
    ∑ σ : Fin L → ι, (List.ofFn fun i => f i (σ i)).prod
      = (List.ofFn fun i => ∑ a, f i a).prod := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [← (Fin.consEquiv fun _ : Fin (L + 1) => ι).sum_comp, Fintype.sum_prod_type,
      List.ofFn_succ, List.prod_cons, ← ih fun i => f i.succ, sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun σ _ => ?_
    simp only [Fin.consEquiv_apply, List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ]

/-- The ordered product of Kronecker products is the Kronecker product of the ordered products. -/
theorem prod_ofFn_kronecker {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [CommSemiring R] {L : ℕ} (f : Fin L → Matrix m m R)
    (g : Fin L → Matrix n n R) :
    (List.ofFn fun i => f i ⊗ₖ g i).prod = (List.ofFn f).prod ⊗ₖ (List.ofFn g).prod := by
  induction L with
  | zero => simp
  | succ L ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    rw [ih, mul_kronecker_mul]

/-- Scalar factors can be taken out of an ordered product. -/
theorem prod_ofFn_smul {R A : Type*} [CommMonoid R] [Monoid A] [MulAction R A]
    [IsScalarTower R A A] [SMulCommClass R A A] {L : ℕ} (c : Fin L → R) (B : Fin L → A) :
    (List.ofFn fun i => c i • B i).prod = (∏ i, c i) • (List.ofFn B).prod := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ,
      smul_mul_smul_comm]

end PhysicsMath.Mathematics
