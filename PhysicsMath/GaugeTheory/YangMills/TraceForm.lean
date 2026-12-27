module

public import Mathlib.Analysis.Complex.Basic
public import PhysicsMath.GaugeTheory.YangMills.Basic

/-!
# The trace form

The real bilinear form `⟨X, Y⟩ = Re tr (X Y)`. It is invariant under conjugation by unitary
matrices and negative definite on anti-Hermitian matrices. Pure mathematics; nothing is assumed
about nature.

## Main results
- `traceForm_conj`, `traceForm_lie`: invariance
- `neg_traceForm_self`: `-⟨X, X⟩ = ∑ |X_ij|²` for anti-Hermitian `X`
- `eq_zero_of_traceForm_self`: nondegeneracy on anti-Hermitian matrices

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §15.4
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics
open scoped ContDiff Matrix.Norms.Operator

namespace PhysicsMath.GaugeTheory.YangMills

variable {n : ℕ} {X Y Z : CMatrix n}

/-- The trace form `⟨X, Y⟩ = Re tr (X Y)`. -/
noncomputable def traceForm (n : ℕ) : LinearMap.BilinForm ℝ (CMatrix n) :=
  LinearMap.mk₂ ℝ (fun X Y => (trace (X * Y)).re)
    (fun X X' Y => by rw [Matrix.add_mul, trace_add, Complex.add_re])
    (fun c X Y => by rw [Matrix.smul_mul, trace_smul, Complex.smul_re])
    (fun X Y Y' => by rw [Matrix.mul_add, trace_add, Complex.add_re])
    (fun c X Y => by rw [Matrix.mul_smul, trace_smul, Complex.smul_re])

theorem traceForm_apply (X Y : CMatrix n) : traceForm n X Y = (trace (X * Y)).re := rfl

theorem traceForm_comm (X Y : CMatrix n) : traceForm n X Y = traceForm n Y X := by
  rw [traceForm_apply, traceForm_apply, trace_mul_comm]

/-- The trace form is invariant under conjugation by a unitary matrix. -/
theorem traceForm_conj {g : CMatrix n} (hg : star g * g = 1) (X Y : CMatrix n) :
    traceForm n (g * X * star g) (g * Y * star g) = traceForm n X Y := by
  have h : g * X * star g * (g * Y * star g) = g * (X * Y) * star g := by
    calc _ = g * X * (star g * g) * Y * star g := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hg, Matrix.mul_one, Matrix.mul_assoc g]
  rw [traceForm_apply, traceForm_apply, h, trace_mul_cycle, hg, Matrix.one_mul]

/-- Infinitesimal invariance: `⟨X, [Z, Y]⟩ = -⟨[Z, X], Y⟩`. -/
theorem traceForm_lie (X Y Z : CMatrix n) : traceForm n X ⁅Z, Y⁆ = -traceForm n ⁅Z, X⁆ Y := by
  have h : trace (X * (Y * Z)) = trace (Z * X * Y) := by
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  simp only [traceForm_apply, Ring.lie_def, Matrix.mul_sub, Matrix.sub_mul, trace_sub, h,
    Matrix.mul_assoc, Complex.sub_re]
  ring

/-- For an anti-Hermitian matrix, `-⟨X, X⟩` is the sum of the squared moduli of its entries. -/
theorem neg_traceForm_self (hX : star X = -X) :
    -traceForm n X X = ∑ i, ∑ j, Complex.normSq (X i j) := by
  have h : ∀ i j, X j i = -star (X i j) := fun i j => by
    have := congrFun (congrFun hX j) i
    rw [star_apply, Matrix.neg_apply] at this
    rw [this, neg_neg]
  rw [traceForm_apply, trace, Complex.re_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h i j, mul_neg, Complex.neg_re, neg_neg, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re]

theorem neg_traceForm_self_nonneg (hX : star X = -X) : 0 ≤ -traceForm n X X := by
  rw [neg_traceForm_self hX]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _

/-- The trace form is nondegenerate, indeed definite, on anti-Hermitian matrices. -/
theorem eq_zero_of_traceForm_self (hX : star X = -X) (h : traceForm n X X = 0) : X = 0 := by
  have h0 : ∑ i, ∑ j, Complex.normSq (X i j) = 0 := by
    rw [← neg_traceForm_self hX, h, neg_zero]
  refine Matrix.ext fun i j => Complex.normSq_eq_zero.1 ?_
  have h1 : ∑ j, Complex.normSq (X i j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (X i j)).1 h0 i (Finset.mem_univ i)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg (X i j)).1 h1 j
    (Finset.mem_univ j)

variable {d : ℕ} {m : ℕ∞ω} {f g : (Fin d → ℝ) → CMatrix n} {x : Fin d → ℝ}

theorem contDiff_traceForm (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) :
    ContDiff ℝ m fun y => traceForm n (f y) (g y) :=
  contDiff_bilinearMap (traceForm n) hf hg

theorem continuous_traceForm (hf : Continuous f) (hg : Continuous g) :
    Continuous fun y => traceForm n (f y) (g y) :=
  contDiff_zero.1 (contDiff_traceForm (contDiff_zero.2 hf) (contDiff_zero.2 hg))

theorem partialDeriv_traceForm (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : Fin d) :
    partialDeriv i (fun y => traceForm n (f y) (g y)) x
      = traceForm n (partialDeriv i f x) (g x) + traceForm n (f x) (partialDeriv i g x) :=
  partialDeriv_bilinearMap (traceForm n) hf hg

end PhysicsMath.GaugeTheory.YangMills
