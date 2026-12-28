module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Weighted traces of commutators

For real weights `p i` and a diagonal matrix `D = diag d` this file computes the weighted sums of
the diagonal entries `∑ i, p i X i i` for commutators `X`, and proves a Cauchy–Schwarz inequality
between them.

## Main results
- `norm_sq_weightedTrace_commutator_le`: `‖w [C, A]‖² ≤ c w {A, A†} w [[C, D], C†]` if
  `(p i - p j)² ≤ c (p i + p j) (p i - p j) (d j - d i)`
-/

@[expose] public section

open Matrix Finset
open scoped ComplexConjugate

namespace PhysicsMath.Mathematics

variable {m : Type*} [Fintype m]

/-- The sum `∑ i, p i X i i` of the diagonal entries of `X` with the weights `p`. -/
def weightedTrace (p : m → ℝ) (X : Matrix m m ℂ) : ℂ := ∑ i, (p i : ℂ) * X i i

/-- The weighted trace of a commutator. -/
theorem weightedTrace_commutator (p : m → ℝ) (A C : Matrix m m ℂ) :
    weightedTrace p (C * A - A * C) = ∑ i, ∑ j, ((p i - p j : ℝ) : ℂ) * (C i j * A j i) := by
  have h : ∑ i, ∑ j, (p i : ℂ) * (A i j * C j i) = ∑ i, ∑ j, (p j : ℂ) * (C i j * A j i) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (A j i)]
  simp only [weightedTrace, Matrix.sub_apply, Matrix.mul_apply, mul_sub, sum_sub_distrib, mul_sum,
    h, Complex.ofReal_sub, sub_mul]

/-- The weighted trace of the anticommutator `A A† + A† A`. -/
theorem weightedTrace_anticommutator_conjTranspose (p : m → ℝ) (A : Matrix m m ℂ) :
    weightedTrace p (A * Aᴴ + Aᴴ * A)
      = ((∑ i, ∑ j, (p i + p j) * ‖A j i‖ ^ 2 : ℝ) : ℂ) := by
  have h : ∑ i, ∑ j, (p i : ℂ) * (A i j * conj (A i j))
      = ∑ i, ∑ j, (p j : ℂ) * (A j i * conj (A j i)) := sum_comm
  have h' : ∀ i j, conj (A j i) * A j i = A j i * conj (A j i) := fun _ _ => mul_comm _ _
  simp only [weightedTrace, Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, mul_add,
    sum_add_distrib, mul_sum, Complex.star_def, h', h]
  push_cast
  simp only [← Complex.mul_conj', add_mul, sum_add_distrib]
  rw [add_comm]

variable [DecidableEq m]

/-- The weighted trace of `[[C, D], C†]` for a diagonal `D`. -/
theorem weightedTrace_double_commutator (p d : m → ℝ) (C : Matrix m m ℂ) :
    weightedTrace p ((C * diagonal (fun i => (d i : ℂ)) - diagonal (fun i => (d i : ℂ)) * C) * Cᴴ
        - Cᴴ * (C * diagonal (fun i => (d i : ℂ)) - diagonal (fun i => (d i : ℂ)) * C))
      = ((∑ i, ∑ j, (p i - p j) * (d j - d i) * ‖C i j‖ ^ 2 : ℝ) : ℂ) := by
  set X := C * diagonal (fun i => (d i : ℂ)) - diagonal (fun i => (d i : ℂ)) * C with hX
  have hXe : ∀ i j, X i j = ((d j - d i : ℝ) : ℂ) * C i j := by
    intro i j
    rw [hX, Matrix.sub_apply, mul_diagonal, diagonal_mul, Complex.ofReal_sub]
    ring
  have h : ∑ i, ∑ j, (p i : ℂ) * (conj (C j i) * X j i)
      = ∑ i, ∑ j, (p j : ℂ) * (conj (C i j) * X i j) := sum_comm
  simp only [weightedTrace, Matrix.sub_apply, Matrix.mul_apply, conjTranspose_apply, mul_sub,
    sum_sub_distrib, mul_sum, Complex.star_def, h]
  rw [← sum_sub_distrib]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [hXe, ← Complex.mul_conj', Complex.ofReal_sub]
  ring

/-- A Cauchy–Schwarz inequality for the weighted traces of commutators. -/
theorem norm_sq_weightedTrace_commutator_le {p d : m → ℝ} {c : ℝ} (hc : 0 ≤ c) (hp : ∀ i, 0 ≤ p i)
    (hpd : ∀ i j, 0 ≤ (p i - p j) * (d j - d i))
    (hb : ∀ i j, (p i - p j) ^ 2 ≤ c * (p i + p j) * ((p i - p j) * (d j - d i)))
    (A C : Matrix m m ℂ) :
    ‖weightedTrace p (C * A - A * C)‖ ^ 2
      ≤ c * (weightedTrace p (A * Aᴴ + Aᴴ * A)).re
        * (weightedTrace p ((C * diagonal (fun i => (d i : ℂ))
              - diagonal (fun i => (d i : ℂ)) * C) * Cᴴ
            - Cᴴ * (C * diagonal (fun i => (d i : ℂ))
              - diagonal (fun i => (d i : ℂ)) * C))).re := by
  rw [weightedTrace_commutator, weightedTrace_anticommutator_conjTranspose,
    weightedTrace_double_commutator, Complex.ofReal_re, Complex.ofReal_re]
  simp only [← Fintype.sum_prod_type']
  have htri : ‖∑ x : m × m, ((p x.1 - p x.2 : ℝ) : ℂ) * (C x.1 x.2 * A x.2 x.1)‖
      ≤ ∑ x : m × m, |p x.1 - p x.2| * (‖C x.1 x.2‖ * ‖A x.2 x.1‖) :=
    (norm_sum_le _ _).trans_eq (sum_congr rfl fun x _ => by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs])
  refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
  rw [mul_assoc, mul_left_comm, mul_sum univ _ c]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun x _ => mul_nonneg (add_nonneg (hp _) (hp _)) (sq_nonneg _))
    (fun x _ => mul_nonneg hc (mul_nonneg (hpd _ _) (sq_nonneg _))) fun x _ => ?_
  have h := mul_le_mul_of_nonneg_right (hb x.1 x.2)
    (mul_nonneg (sq_nonneg ‖C x.1 x.2‖) (sq_nonneg ‖A x.2 x.1‖))
  rw [mul_pow, sq_abs, mul_pow]
  exact h.trans_eq (by ring)

end PhysicsMath.Mathematics
