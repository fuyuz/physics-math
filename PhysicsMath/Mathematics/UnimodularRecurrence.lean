module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Unimodular `2 × 2` matrices and the recurrence `z (n+1) + z (n-1) = T z n`

A `2 × 2` matrix `M` satisfies `M² + det M = (tr M) M`. For `det M = 1` the sequence `Mⁿ y`
therefore obeys `z (n+1) + z (n-1) = T z n` with `T = tr M`. All solutions of this recurrence on
`ℤ` are bounded if `|T| < 2`. Pure algebra; no physical assumption is used.

## Main results
- `mul_self_add_det_smul_one`: Cayley–Hamilton for `2 × 2` matrices
- `sin_smul_of_recurrence`: the solution for `T = 2 cos θ`
- `exists_norm_le_of_recurrence`: all solutions are bounded if `|T| < 2`
- `exists_mulVec_eq_smul_of_two_lt_abs_trace`: for `|T| > 2` a real eigenvalue of modulus larger
  than one, with an eigenvector
-/

@[expose] public section

open Matrix Real

namespace PhysicsMath.Mathematics

/-- **Cayley–Hamilton** for `2 × 2` matrices: `M² + det M = (tr M) M`. -/
theorem mul_self_add_det_smul_one {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M * M + M.det • 1 = M.trace • M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, det_fin_two, trace_fin_two] <;> ring

/-- The solutions of `z (n+1) + z (n-1) = 2 cos θ z n` are
`sin θ z n = sin nθ z 1 - sin (n-1)θ z 0`. -/
theorem sin_smul_of_recurrence {E : Type*} [AddCommGroup E] [Module ℝ E] {z : ℤ → E} {θ : ℝ}
    (h : ∀ n, z (n + 1) + z (n - 1) = (2 * cos θ) • z n) (n : ℤ) :
    sin θ • z n = sin (n * θ) • z 1 - sin ((n - 1) * θ) • z 0 := by
  have htrig : ∀ a : ℝ, sin (a + θ) + sin (a - θ) = 2 * cos θ * sin a := fun a => by
    rw [sin_add, sin_sub]
    ring
  -- the formula at two successive integers
  suffices H : sin θ • z n = sin (n * θ) • z 1 - sin ((n - 1) * θ) • z 0 ∧
      sin θ • z (n + 1) = sin ((n + 1) * θ) • z 1 - sin (n * θ) • z 0 from H.1
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    refine ⟨by simpa using ih.2, ?_⟩
    have e := h (n + 1)
    rw [add_sub_cancel_right, ← eq_sub_iff_add_eq] at e
    have e1 := htrig ((n + 1) * θ)
    have e0 := htrig (n * θ)
    rw [show (n + 1) * θ - θ = n * θ by ring, ← eq_sub_iff_add_eq] at e1
    rw [show n * θ + θ = (n + 1) * θ by ring, show n * θ - θ = (n - 1) * θ by ring,
      ← eq_sub_iff_add_eq] at e0
    rw [e, smul_sub, smul_comm, ih.2, ih.1,
      show ((n : ℝ) + 1 + 1) * θ = (n + 1) * θ + θ by ring, e1]
    conv_rhs => arg 2; rw [e0]
    module
  | pred n ih =>
    push_cast at ih ⊢
    refine ⟨?_, by simpa using ih.1⟩
    have e := h (-n)
    rw [add_comm, ← eq_sub_iff_add_eq] at e
    have e1 := htrig (-n * θ)
    have e0 := htrig ((-n - 1) * θ)
    rw [show -(n : ℝ) * θ + θ = (-n + 1) * θ by ring,
      show -(n : ℝ) * θ - θ = (-n - 1) * θ by ring, add_comm, ← eq_sub_iff_add_eq] at e1
    rw [show (-(n : ℝ) - 1) * θ + θ = -n * θ by ring,
      show (-(n : ℝ) - 1) * θ - θ = (-n - 1 - 1) * θ by ring, add_comm,
      ← eq_sub_iff_add_eq] at e0
    rw [e, smul_sub, smul_comm, ih.1, ih.2, e0]
    conv_rhs => arg 1; rw [e1]
    module

/-- **All solutions are bounded if `|T| < 2`.** -/
theorem exists_norm_le_of_recurrence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : ℤ → E} {T : ℝ} (hT : |T| < 2) (h : ∀ n, z (n + 1) + z (n - 1) = T • z n) :
    ∃ C, ∀ n, ‖z n‖ ≤ C := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hT
  set θ := arccos (T / 2) with hθ
  have hcos : 2 * cos θ = T := by
    rw [hθ, cos_arccos (by linarith) (by linarith)]
    ring
  have hsin : 0 < |sin θ| := by
    refine abs_pos.2 (ne_of_gt ?_)
    rw [hθ, sin_arccos]
    exact sqrt_pos.2 (by nlinarith)
  refine ⟨(‖z 1‖ + ‖z 0‖) / |sin θ|, fun n => ?_⟩
  rw [le_div_iff₀' hsin, ← Real.norm_eq_abs, ← norm_smul,
    sin_smul_of_recurrence (θ := θ) (fun m => by rw [hcos, h]) n]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;>
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _)

/-- For `|T| > 2` the polynomial `l² - T l + 1` has a real root of modulus larger than one. -/
theorem exists_root_one_lt_abs {T : ℝ} (hT : 2 < |T|) :
    ∃ l : ℝ, 1 < |l| ∧ l ^ 2 - T * l + 1 = 0 := by
  have hsq : 0 ≤ T ^ 2 - 4 := by
    have h := pow_lt_pow_left₀ hT zero_le_two two_ne_zero
    rw [sq_abs] at h
    linarith
  have hs := sq_sqrt hsq
  have hs0 := sqrt_nonneg (T ^ 2 - 4)
  rcases le_or_gt 0 T with h | h
  · refine ⟨(T + √(T ^ 2 - 4)) / 2, ?_, by linear_combination hs / 4⟩
    rw [abs_of_nonneg h] at hT
    rw [abs_of_nonneg (by positivity)]
    linarith
  · refine ⟨(T - √(T ^ 2 - 4)) / 2, ?_, by linear_combination hs / 4⟩
    rw [abs_of_neg h] at hT
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- **A unimodular matrix with `|tr M| > 2` has a real eigenvalue of modulus larger than one.** -/
theorem exists_mulVec_eq_smul_of_two_lt_abs_trace {M : Matrix (Fin 2) (Fin 2) ℝ} (hd : M.det = 1)
    (ht : 2 < |M.trace|) : ∃ l : ℝ, 1 < |l| ∧ ∃ y ≠ 0, M *ᵥ y = l • y := by
  obtain ⟨l, hl, hroot⟩ := exists_root_one_lt_abs ht
  have hdet : (M - l • 1).det = 0 := by
    rw [det_fin_two] at hd ⊢
    rw [trace_fin_two] at hroot
    simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one,
      one_apply_ne (zero_ne_one : (0 : Fin 2) ≠ 1),
      one_apply_ne (one_ne_zero : (1 : Fin 2) ≠ 0), mul_zero, sub_zero]
    linear_combination hd + hroot
  obtain ⟨y, hy, hMy⟩ := exists_mulVec_eq_zero_iff.2 hdet
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hMy
  exact ⟨l, hl, y, hy, hMy⟩

end PhysicsMath.Mathematics
