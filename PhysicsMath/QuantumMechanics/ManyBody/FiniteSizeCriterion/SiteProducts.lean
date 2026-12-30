module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import PhysicsMath.QuantumMechanics.ManyBody.Support

/-!
# Product operators

The operator `M_x ⊗ M_y ⊗ ⋯` with one matrix at every site. Products and traces of such operators
are computed site by site, which turns the trace of a product of sums of product operators into a
sum over configurations of products of local traces. This file contains no physical assumption.

## Main definitions
- `siteProduct M`: the operator `⊗_x M x`

## Main results
- `siteProduct_mul`, `trace_siteProduct`, `prod_ofFn_siteProduct`
- `siteProduct_sum`: a product of sums is a sum of product operators
- `hasDerivAt_siteProduct`: the derivative at a point where all factors are `1`
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.ManyBody

open Matrix Finset

variable {Λ α : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype α] [DecidableEq α]

/-- The operator `⊗_x M x`: the matrix `M x` acts at the site `x`. -/
def siteProduct (M : Λ → Matrix α α ℂ) : Op fun _ : Λ => α :=
  Matrix.of fun σ τ => ∏ x, M x (σ x) (τ x)

omit [Fintype α] [DecidableEq α] [DecidableEq Λ] in
/-- The matrix elements of a product operator. -/
theorem siteProduct_apply (M : Λ → Matrix α α ℂ) (σ τ : Λ → α) :
    siteProduct M σ τ = ∏ x, M x (σ x) (τ x) := rfl

omit [DecidableEq α] in
/-- Product operators are multiplied site by site. -/
theorem siteProduct_mul (M N : Λ → Matrix α α ℂ) :
    siteProduct M * siteProduct N = siteProduct fun x => M x * N x := by
  ext σ τ
  simp only [Matrix.mul_apply, siteProduct_apply, ← prod_mul_distrib]
  exact (Fintype.prod_sum fun x a => M x (σ x) a * N x a (τ x)).symm

omit [Fintype α] [DecidableEq Λ] in
/-- The product operator of identities is the identity. -/
theorem siteProduct_one : siteProduct (fun _ : Λ => (1 : Matrix α α ℂ)) = 1 := by
  ext σ τ
  simp only [siteProduct_apply, Matrix.one_apply, Fintype.prod_boole, funext_iff]

omit [DecidableEq α] in
/-- The trace of a product operator is the product of the local traces. -/
theorem trace_siteProduct (M : Λ → Matrix α α ℂ) :
    (siteProduct M).trace = ∏ x, (M x).trace := by
  simp only [trace, diag_apply, siteProduct_apply]
  exact (Fintype.prod_sum fun x a => M x a a).symm

omit [Fintype α] [DecidableEq α] in
/-- A product operator of sums is the sum of the product operators. -/
theorem siteProduct_sum {κ : Type*} [Fintype κ] (M : Λ → κ → Matrix α α ℂ) :
    siteProduct (fun x => ∑ k, M x k) = ∑ e : Λ → κ, siteProduct fun x => M x (e x) := by
  ext σ τ
  simp only [Matrix.sum_apply, siteProduct_apply]
  exact Fintype.prod_sum fun x k => M x k (σ x) (τ x)

/-- A product of product operators is computed site by site. -/
theorem prod_ofFn_siteProduct (n : ℕ) (M : Fin n → Λ → Matrix α α ℂ) :
    (List.ofFn fun m => siteProduct (M m)).prod
      = siteProduct fun x => (List.ofFn fun m => M m x).prod := by
  induction n with
  | zero => simp only [List.ofFn_zero, List.prod_nil, siteProduct_one]
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    rw [ih, siteProduct_mul]

/-- A product operator with one factor different from `1` is an operator of one site. -/
theorem siteProduct_update_one (x : Λ) (a : Matrix α α ℂ) :
    siteProduct (Function.update (fun _ => 1) x a) = onSite (Q := fun _ => α) x a := by
  ext σ τ
  rw [onSite_apply, siteProduct_apply, ← mul_prod_erase univ _ (mem_univ x),
    Function.update_self]
  have h : ∏ y ∈ univ.erase x,
        Function.update (fun _ => (1 : Matrix α α ℂ)) x a y (σ y) (τ y)
      = if (∀ y, y ≠ x → σ y = τ y) then 1 else 0 := by
    rw [prod_congr rfl fun y hy => by
      rw [Function.update_of_ne (ne_of_mem_erase hy), Matrix.one_apply], prod_boole]
    simp only [mem_erase, mem_univ, and_true]
  rw [h, mul_ite, mul_one, mul_zero]

/-- The derivative of `⊗_x M_x(t)` at a point where all factors are `1` is the sum of the
derivatives, each acting at its site. -/
theorem hasDerivAt_siteProduct {M : ℝ → Λ → Matrix α α ℂ} {M' : Λ → Matrix α α ℂ}
    (hM : ∀ x a b, HasDerivAt (fun t => M t x a b) (M' x a b) 0) (h0 : M 0 = fun _ => 1)
    (σ τ : Λ → α) :
    HasDerivAt (fun t => siteProduct (M t) σ τ)
      ((∑ x, onSite (Q := fun _ => α) x (M' x)) σ τ) 0 := by
  have h := HasDerivAt.fun_finsetProd (u := univ) fun x _ => hM x (σ x) (τ x)
  refine h.congr_deriv ?_
  rw [Matrix.sum_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [← siteProduct_update_one, siteProduct_apply, ← mul_prod_erase univ _ (mem_univ x),
    Function.update_self, smul_eq_mul, mul_comm]
  exact congrArg _ (prod_congr rfl fun y hy => by
    rw [h0, Function.update_of_ne (ne_of_mem_erase hy)])

end PhysicsMath.QuantumMechanics.ManyBody
