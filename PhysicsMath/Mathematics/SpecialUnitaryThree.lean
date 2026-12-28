module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Tactic.LinearCombination

/-!
# Special unitary `3 × 3` matrices

A unitary `3 × 3` matrix with determinant one is determined by its first row and two entries of its
last column, unless the first row lies along the last coordinate.

## Main results
- `conj_apply_eq_adjugate`: the complex conjugate of an entry is its cofactor
- `specialUnitary_three_ext`: the determination by five entries
- `exists_angle`: polar coordinates of a point of the first quadrant
-/

@[expose] public section

open Matrix Complex
open scoped ComplexConjugate

namespace PhysicsMath.Mathematics

/-- For a unitary matrix with determinant one, `U*_ij` is the cofactor of `U_ij`. -/
theorem conj_apply_eq_adjugate {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) (hd : U.det = 1) (i j : ι) : conj (U i j) = U.adjugate j i := by
  have h : U.adjugate = star U := by
    have e := congrArg (star U * ·) (mul_adjugate U)
    simpa only [← Matrix.mul_assoc, mem_unitaryGroup_iff'.1 hU, Matrix.one_mul, hd, one_smul,
      Matrix.mul_one] using e
  rw [h, star_apply, star_def]

/-- Two special unitary `3 × 3` matrices with the same first row and the same entries `(1, 2)` and
`(2, 2)` are equal, if the first row has a component among the first two. -/
theorem specialUnitary_three_ext {U V : Matrix (Fin 3) (Fin 3) ℂ}
    (hU : U ∈ unitaryGroup (Fin 3) ℂ) (hV : V ∈ unitaryGroup (Fin 3) ℂ) (hUd : U.det = 1)
    (hVd : V.det = 1) (h0 : ∀ j, U 0 j = V 0 j) (h12 : U 1 2 = V 1 2) (h22 : U 2 2 = V 2 2)
    (hne : U 0 0 ≠ 0 ∨ U 0 1 ≠ 0) : U = V := by
  have hN : U 0 0 * conj (U 0 0) + U 0 1 * conj (U 0 1) ≠ 0 := by
    rw [mul_conj, mul_conj, ← ofReal_add, ofReal_ne_zero]
    rcases hne with h | h
    · exact (add_pos_of_pos_of_nonneg (normSq_pos.2 h) (normSq_nonneg _)).ne'
    · exact (add_pos_of_nonneg_of_pos (normSq_nonneg _) (normSq_pos.2 h)).ne'
  -- Two linear equations for two unknowns.
  have key : ∀ x y : ℂ, U 0 0 * y = U 0 1 * x →
      x * conj (U 0 0) + y * conj (U 0 1) = 0 → x = 0 ∧ y = 0 := by
    intro x y h₁ h₂
    constructor
    · refine (mul_eq_zero.1 (?_ : x * (U 0 0 * conj (U 0 0) + U 0 1 * conj (U 0 1)) = 0))
        |>.resolve_right hN
      linear_combination U 0 0 * h₂ - conj (U 0 1) * h₁
    · refine (mul_eq_zero.1 (?_ : y * (U 0 0 * conj (U 0 0) + U 0 1 * conj (U 0 1)) = 0))
        |>.resolve_right hN
      linear_combination U 0 1 * h₂ + conj (U 0 0) * h₁
  have orth : ∀ (W : Matrix (Fin 3) (Fin 3) ℂ), W ∈ unitaryGroup (Fin 3) ℂ → ∀ i, i ≠ 0 →
      W i 0 * conj (W 0 0) + W i 1 * conj (W 0 1) + W i 2 * conj (W 0 2) = 0 := by
    intro W hW i hi
    have h := congrFun (congrFun (mem_unitaryGroup_iff.1 hW) i) 0
    rw [Matrix.mul_apply, one_apply_ne hi, Fin.sum_univ_three] at h
    exact h
  have cof : ∀ (W : Matrix (Fin 3) (Fin 3) ℂ), W ∈ unitaryGroup (Fin 3) ℂ → W.det = 1 →
      conj (W 2 2) = W 0 0 * W 1 1 - W 0 1 * W 1 0 ∧
        conj (W 1 2) = -(W 0 0 * W 2 1 - W 0 1 * W 2 0) := by
    intro W hW hd
    rw [conj_apply_eq_adjugate hW hd, conj_apply_eq_adjugate hW hd]
    rw [adjugate_fin_three]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val, cons_val_fin_one]
    exact ⟨trivial, by ring⟩
  obtain ⟨c22, c12⟩ := cof U hU hUd
  obtain ⟨d22, d12⟩ := cof V hV hVd
  rw [← h22, ← h0, ← h0] at d22
  rw [← h12, ← h0, ← h0] at d12
  have r1 : U 1 0 - V 1 0 = 0 ∧ U 1 1 - V 1 1 = 0 := by
    refine key _ _ (by linear_combination d22 - c22) ?_
    have hv := orth V hV 1 one_ne_zero
    rw [← h12, ← h0, ← h0, ← h0] at hv
    linear_combination orth U hU 1 one_ne_zero - hv
  have r2 : U 2 0 - V 2 0 = 0 ∧ U 2 1 - V 2 1 = 0 := by
    refine key _ _ (by linear_combination c12 - d12) ?_
    have hv := orth V hV 2 (by decide)
    rw [← h22, ← h0, ← h0, ← h0] at hv
    linear_combination orth U hU 2 (by decide) - hv
  ext i j
  fin_cases i
  · exact h0 j
  · fin_cases j
    exacts [sub_eq_zero.1 r1.1, sub_eq_zero.1 r1.2, h12]
  · fin_cases j
    exacts [sub_eq_zero.1 r2.1, sub_eq_zero.1 r2.2, h22]

/-- A point of the first quadrant at the distance `r` from the origin has an angle in `[0, π/2]`. -/
theorem exists_angle {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 < r)
    (h : x ^ 2 + y ^ 2 = r ^ 2) :
    ∃ θ ∈ Set.Icc 0 (Real.pi / 2), x = r * Real.cos θ ∧ y = r * Real.sin θ := by
  have hxr : x ≤ r := (pow_le_pow_iff_left₀ hx hr.le two_ne_zero).1 (by nlinarith [sq_nonneg y])
  have h0 : 0 ≤ x / r := div_nonneg hx hr.le
  have h1 : x / r ≤ 1 := (div_le_one hr).2 hxr
  refine ⟨Real.arccos (x / r), ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.2 h0⟩, ?_, ?_⟩
  · rw [Real.cos_arccos (le_trans (by norm_num) h0) h1, mul_div_cancel₀ x hr.ne']
  · have e : 1 - (x / r) ^ 2 = (y / r) ^ 2 := by
      field_simp
      linear_combination h.symm
    rw [Real.sin_arccos, e, Real.sqrt_sq (div_nonneg hy hr.le), mul_div_cancel₀ y hr.ne']

end PhysicsMath.Mathematics
