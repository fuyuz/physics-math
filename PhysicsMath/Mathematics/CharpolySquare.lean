module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Topology.Algebra.Polynomial

/-!
# The trace of the square of a matrix from its characteristic polynomial

`Tr A²` is the sum of the squares of the roots of the characteristic polynomial of `A`, also when
`A` is not diagonalizable. Pure algebra; no physical assumption is used.

## Main results
- `charpoly_mul_self_eq_prod`, `trace_mul_self_eq_sum_roots_sq`
- `norm_le_sqrt_trace_of_real_roots`: a bound of real eigenvalues by `Tr A²`
- `norm_eval_zero_charpoly_le`: `|det A| ≤ rⁿ` if all eigenvalues have `|E| ≤ r`
-/

@[expose] public section

open Matrix Polynomial

namespace PhysicsMath.Mathematics

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The characteristic polynomial of `A²` has the squares of the roots of that of `A`. -/
theorem charpoly_mul_self_eq_prod (A : Matrix m m ℂ) :
    (A * A).charpoly = (A.charpoly.roots.map fun l => X - C (l ^ 2)).prod := by
  have hA := (IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic
  have hcard : A.charpoly.roots.card = Fintype.card m :=
    (IsAlgClosed.card_roots_eq_natDegree).trans (charpoly_natDegree_eq_dim A)
  have key : ∀ x : ℂ, (A * A).charpoly.eval (x ^ 2)
      = (A.charpoly.roots.map fun l => x ^ 2 - l ^ 2).prod := fun x => by
    have hev : ∀ y : ℂ, (scalar m y - A).det = (A.charpoly.roots.map fun l => y - l).prod := by
      intro y
      rw [← eval_charpoly]
      conv_lhs => rw [hA]
      rw [eval_multiset_prod, Multiset.map_map]
      simp
    have h1 : scalar m (x ^ 2) - A * A = (scalar m x - A) * (scalar m x + A) := by
      have hc : scalar m x * A = A * scalar m x := (scalar_commute x (Commute.all x) A).eq
      rw [sub_mul, mul_add, mul_add, hc, ← map_mul, ← sq x]
      abel
    have h2 : scalar m x + A = -(scalar m (-x) - A) := by
      rw [map_neg]
      abel
    rw [eval_charpoly, h1, det_mul, h2, det_neg, hev, hev, ← hcard]
    have h3 : (-1 : ℂ) ^ A.charpoly.roots.card * (A.charpoly.roots.map fun l => -x - l).prod
        = (A.charpoly.roots.map fun l => x + l).prod := by
      rw [← Multiset.card_map (fun l => -x - l), ← Multiset.prod_map_neg, Multiset.map_map]
      exact congrArg _ (Multiset.map_congr rfl fun l _ => by simp [add_comm])
    rw [h3, ← Multiset.prod_map_mul]
    exact congrArg _ (Multiset.map_congr rfl fun l _ => by ring)
  refine Polynomial.funext fun y => ?_
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq y two_pos
  rw [← hx, key, eval_multiset_prod, Multiset.map_map]
  simp

/-- **`Tr A²` is the sum of the squares of the eigenvalues**, counted with multiplicity. -/
theorem trace_mul_self_eq_sum_roots_sq (A : Matrix m m ℂ) :
    (A * A).trace = (A.charpoly.roots.map fun l => l ^ 2).sum := by
  have h : (A * A).charpoly.roots = A.charpoly.roots.map fun l => l ^ 2 := by
    rw [charpoly_mul_self_eq_prod, ← roots_multiset_prod_X_sub_C (A.charpoly.roots.map (· ^ 2)),
      Multiset.map_map]
    rfl
  rw [trace_eq_sum_roots_charpoly, h]

/-- **Real eigenvalues are bounded by the trace of the square**: if all eigenvalues of `A` are
real, each of them satisfies `|E| ≤ √(Re Tr A²)`. -/
theorem norm_le_sqrt_trace_of_real_roots {A : Matrix m m ℂ}
    (h : ∀ E ∈ A.charpoly.roots, E.im = 0) {E : ℂ} (hE : E ∈ A.charpoly.roots) :
    ‖E‖ ≤ √(A * A).trace.re := by
  have hre : ∀ l ∈ A.charpoly.roots, l = (l.re : ℂ) := fun l hl =>
    Complex.ext rfl (by rw [Complex.ofReal_im, h l hl])
  have hsq : (A * A).trace = ((A.charpoly.roots.map fun l => l.re ^ 2).sum : ℝ) := by
    rw [trace_mul_self_eq_sum_roots_sq, ← Complex.ofRealHom_eq_coe, map_multiset_sum,
      Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun l hl => ?_)
    conv_lhs => rw [hre l hl]
    exact (Complex.ofReal_pow _ _).symm
  rw [hsq, Complex.ofReal_re, hre E hE, Complex.norm_real, Real.norm_eq_abs]
  refine Real.abs_le_sqrt (Multiset.single_le_sum (fun x hx => ?_) _
    (Multiset.mem_map_of_mem _ hE))
  obtain ⟨l, -, rfl⟩ := Multiset.mem_map.mp hx
  exact sq_nonneg _

/-- If all eigenvalues of an `n × n` matrix have `|E| ≤ r`, then `|det A| ≤ rⁿ`, in the form of
the constant term of the characteristic polynomial. -/
theorem norm_eval_zero_charpoly_le {A : Matrix m m ℂ} {r : ℝ}
    (h : ∀ E ∈ A.charpoly.roots, ‖E‖ ≤ r) : ‖A.charpoly.eval 0‖ ≤ r ^ Fintype.card m := by
  have := coeff_le_of_roots_le (f := RingHom.id ℂ) (B := r) 0 A.charpoly_monic
    (IsAlgClosed.splits _) (by simpa using h)
  simpa [coeff_zero_eq_eval_zero, charpoly_natDegree_eq_dim] using this

end PhysicsMath.Mathematics
