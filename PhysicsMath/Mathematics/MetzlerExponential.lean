module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The exponential of a matrix with nonnegative entries off the diagonal

If the entries of a real matrix off the diagonal are not negative, those of its exponential are
not negative; if moreover the rows add up to zero, the rows of the exponential add up to one.
Pure mathematics; no physical assumption is used.

## Main results
- `exp_apply_nonneg_of_offDiag_nonneg`
- `exp_mulVec_eq_self_of_mulVec_eq_zero`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix NormedSpace
open scoped Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem hasSum_exp_matrix (A : Matrix n n ℝ) :
    HasSum (fun k => (k.factorial : ℝ)⁻¹ • A ^ k) (exp A) := by
  have : NormedAlgebra ℚ (Matrix n n ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  exact exp_series_hasSum_exp' (𝕂 := ℝ) A

/-- **The exponential of a matrix with nonnegative entries off the diagonal has nonnegative
entries.** -/
theorem exp_apply_nonneg_of_offDiag_nonneg {A : Matrix n n ℝ} (h : ∀ i j, i ≠ j → 0 ≤ A i j)
    (i j : n) : 0 ≤ exp A i j := by
  set c : ℝ := ∑ i, |A i i| with hc
  set B : Matrix n n ℝ := A + c • 1 with hB
  have hB0 : ∀ i j, 0 ≤ B i j := fun i j => by
    rw [hB, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with hij
    · subst hij
      have h1 : |A i i| ≤ c :=
        Finset.single_le_sum (f := fun i => |A i i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      linarith [neg_abs_le (A i i)]
    · simpa using h i j hij
  have hpow : ∀ (k : ℕ) (i j : n), 0 ≤ (B ^ k) i j := by
    intro k
    induction k with
    | zero =>
      intro i j
      rw [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hB0 l j)
  have hexpB : 0 ≤ exp B i j := by
    have hs : HasSum (fun k => (k.factorial : ℝ)⁻¹ * (B ^ k) i j) (exp B i j) :=
      (hasSum_exp_matrix B).map (entryAddMonoidHom ℝ i j)
        (continuous_id.matrix_elem i j)
    exact hs.nonneg fun k => mul_nonneg (by positivity) (hpow k i j)
  have hA : A = (-c) • 1 + B := by rw [hB, neg_smul]; abel
  have hexp : exp A = Real.exp (-c) • exp B := by
    have : NormedAlgebra ℚ (Matrix n n ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
    have h1 : exp ((-c) • (1 : Matrix n n ℝ)) = Real.exp (-c) • 1 := by
      rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one, Real.exp_eq_exp_ℝ]
      exact (algebraMap_exp_comm (-c)).symm
    conv_lhs => rw [hA]
    rw [Matrix.exp_add_of_commute _ B ((Commute.one_left B).smul_left _), h1, smul_one_mul]
  rw [hexp, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (Real.exp_pos _).le hexpB

/-- The exponential of `A` leaves a vector fixed that `A` annihilates. -/
theorem exp_mulVec_eq_self_of_mulVec_eq_zero {A : Matrix n n ℝ} {v : n → ℝ} (h : A *ᵥ v = 0) :
    exp A *ᵥ v = v := by
  funext i
  have hs : HasSum (fun k => (((k.factorial : ℝ)⁻¹ • A ^ k) *ᵥ v) i) ((exp A *ᵥ v) i) := by
    let f : Matrix n n ℝ →+ ℝ :=
      { toFun := fun M => (M *ᵥ v) i
        map_zero' := by simp
        map_add' := fun M N => by simp [add_mulVec] }
    have hf : Continuous f :=
      (continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const)
    exact (hasSum_exp_matrix A).map f hf
  have h0 : ∀ k ≠ 0, (((k.factorial : ℝ)⁻¹ • A ^ k) *ᵥ v) i = 0 := fun k hk => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [smul_mulVec, pow_succ, ← mulVec_mulVec, h, mulVec_zero, smul_zero, Pi.zero_apply]
  have h1 := hasSum_single (0 : ℕ) h0
  rw [hs.unique h1]
  simp

end PhysicsMath.Mathematics
