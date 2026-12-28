module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Traces of powers of matrices

The trace of the `M`-th power of a matrix is the sum over all cycles of length `M` of the products
of the entries along the cycle, which is the identity behind the transfer matrix method. For a
positive semidefinite matrix it is the sum of the `M`-th powers of the eigenvalues. Pure
mathematics; no physical assumption is used.

## Main results
- `trace_pow_eq_sum_cycles`: `tr A^M = ∑_f ∏_t A (f t) (f (t + 1))`
- `trace_pow_eq_sum_eigenvalues`: `tr A^M = ∑ λ_i^M` for Hermitian `A`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Finset

variable {m R : Type*} [Fintype m] [DecidableEq m]

/-- The entries of a power, as a sum over the paths from `i` to `k`. -/
theorem pow_succ_apply_eq_sum_paths [CommSemiring R] (A : Matrix m m R) (n : ℕ) (i k : m) :
    (A ^ (n + 1)) i k
      = ∑ g : Fin n → m, ∏ t : Fin (n + 1),
          A (Fin.cons (α := fun _ => m) i g t) (Fin.snoc (α := fun _ => m) g k t) := by
  induction n generalizing i with
  | zero => simp [Fin.snoc]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply,
      ← (Fin.consEquiv fun _ : Fin (n + 1) => m).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [ih j, mul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [Fin.prod_univ_succ (n := n + 1)]
    simp only [Fin.consEquiv_apply, ← Fin.cons_snoc_eq_snoc_cons, Fin.cons_zero, Fin.cons_succ]

/-- **The trace of a power is a sum over cycles.** -/
theorem trace_pow_eq_sum_cycles [CommSemiring R] (A : Matrix m m R) (M : ℕ) [NeZero M] :
    (A ^ M).trace = ∑ f : Fin M → m, ∏ t : Fin M, A (f t) (f (t + 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  rw [trace, ← (Fin.consEquiv fun _ : Fin (n + 1) => m).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply, pow_succ_apply_eq_sum_paths]
  refine sum_congr rfl fun g _ => prod_congr rfl fun t _ => ?_
  rw [Fin.consEquiv_apply]
  congr 1
  induction t using Fin.lastCases with
  | last => rw [Fin.snoc_last, Fin.last_add_one, Fin.cons_zero]
  | cast s => rw [Fin.snoc_castSucc, Fin.coeSucc_eq_succ, Fin.cons_succ]

/-- The trace of a power of a Hermitian matrix is the sum of the powers of its eigenvalues. -/
theorem trace_pow_eq_sum_eigenvalues {A : Matrix m m ℂ} (hA : A.IsHermitian) (M : ℕ) :
    (A ^ M).trace = ∑ i, (hA.eigenvalues i : ℂ) ^ M := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [← map_pow, Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self,
    one_mul, diagonal_pow, trace_diagonal]
  simp only [Pi.pow_apply, Function.comp_apply, Complex.coe_algebraMap]

end PhysicsMath.Mathematics
