module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
# Right-handed orthonormal frames of `ℝ³`

Every unit vector of `ℝ³` is the third vector of a right-handed orthonormal frame. Pure linear
algebra; no physical assumption is used.

## Main results
- `exists_rightHandedFrame`
- `sum_mul_of_orthonormal`: the columns of an orthonormal frame are orthonormal as well
-/

@[expose] public section

open Matrix

namespace PhysicsMath.Mathematics

/-- **A unit vector can be completed to a right-handed orthonormal frame** `e 0, e 1, e 2 = n`. -/
theorem exists_rightHandedFrame (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) :
    ∃ e : Fin 3 → Fin 3 → ℝ, e 2 = n ∧ e 0 ⨯₃ e 1 = e 2 ∧ e 1 ⨯₃ e 2 = e 0 ∧
      e 2 ⨯₃ e 0 = e 1 ∧ ∀ k l, e k ⬝ᵥ e l = if k = l then 1 else 0 := by
  obtain ⟨a, haa, han⟩ : ∃ a : Fin 3 → ℝ, a ⬝ᵥ a = 1 ∧ a ⬝ᵥ n = 0 := by
    by_cases h : n 0 ^ 2 + n 1 ^ 2 = 0
    · have h0 : n 0 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
      exact ⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three],
        by simp [dotProduct, Fin.sum_univ_three, h0]⟩
    · have hpos : 0 < n 0 ^ 2 + n 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
      set r := √(n 0 ^ 2 + n 1 ^ 2) with hr
      have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hr2 : r ^ 2 = n 0 ^ 2 + n 1 ^ 2 := Real.sq_sqrt hpos.le
      refine ⟨![-n 1 / r, n 0 / r, 0], ?_, ?_⟩
      · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        field_simp
        linear_combination -hr2
      · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        ring
  have h1 : a ⨯₃ (n ⨯₃ a) = n := by
    rw [cross_cross_eq_smul_sub_smul', haa, dotProduct_comm n a, han, one_smul, zero_smul, sub_zero]
  have h2 : (n ⨯₃ a) ⨯₃ n = a := by
    rw [cross_cross_eq_smul_sub_smul, hn, han, one_smul, zero_smul, sub_zero]
  have hbb : (n ⨯₃ a) ⬝ᵥ (n ⨯₃ a) = 1 := by
    rw [cross_dot_cross, hn, haa, dotProduct_comm n a, han]
    ring
  have hab : a ⬝ᵥ (n ⨯₃ a) = 0 := dot_cross_self n a
  have hnb : n ⬝ᵥ (n ⨯₃ a) = 0 := dot_self_cross n a
  refine ⟨![a, n ⨯₃ a, n], rfl, h1, h2, rfl, fun k l => ?_⟩
  fin_cases k <;> fin_cases l <;> simp [haa, han, hbb, hab, hnb, hn, dotProduct_comm _ a,
    dotProduct_comm _ n]

/-- The columns of an orthonormal frame of `ℝ³` are orthonormal. -/
theorem sum_mul_of_orthonormal (e : Fin 3 → Fin 3 → ℝ)
    (h : ∀ k l, e k ⬝ᵥ e l = if k = l then 1 else 0) (a b : Fin 3) :
    ∑ k, e k a * e k b = if a = b then 1 else 0 := by
  have h1 : Matrix.of e * (Matrix.of e)ᵀ = 1 := by
    ext k l
    rw [Matrix.one_apply, ← h k l]
    rfl
  have h2 : (Matrix.of e)ᵀ * Matrix.of e = 1 := _root_.mul_eq_one_comm.mp h1
  have h3 := congrFun (congrFun h2 a) b
  rw [Matrix.one_apply] at h3
  exact h3

end PhysicsMath.Mathematics
