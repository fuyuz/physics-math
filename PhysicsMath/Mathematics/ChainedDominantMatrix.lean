module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Weakly chained diagonally dominant matrices

A real square matrix whose off-diagonal entries are nonpositive, whose rows have nonnegative sums,
and in which from every index a chain of negative entries leads to a row with a positive sum. Such
a matrix satisfies a minimum principle, is invertible with a nonnegative inverse, and has a
positive determinant. Pure mathematics; no physical assumption is used.

## Main definitions
- `IsChainedDominant A`

## Main results
- `IsChainedDominant.nonneg_of_mulVec_nonneg`: the minimum principle
- `IsChainedDominant.det_pos`, `IsChainedDominant.inv_nonneg`

## References
- R. S. Varga, *Matrix Iterative Analysis*, Springer (2000), Ch. 3
-/

@[expose] public section

open Finset Matrix

namespace PhysicsMath.Mathematics

variable {V : Type*} [Fintype V]

/-- A **weakly chained diagonally dominant** matrix with nonpositive off-diagonal entries. -/
structure IsChainedDominant (A : Matrix V V ℝ) : Prop where
  offDiag_nonpos : ∀ x y, x ≠ y → A x y ≤ 0
  rowSum_nonneg : ∀ x, 0 ≤ ∑ y, A x y
  chain : ∀ x, ∃ y, Relation.ReflTransGen (fun a b => A a b < 0) x y ∧ 0 < ∑ z, A y z

namespace IsChainedDominant

variable {A : Matrix V V ℝ}

/-- **The minimum principle**: if `A f ≥ 0` then `f ≥ 0`. -/
theorem nonneg_of_mulVec_nonneg (hA : IsChainedDominant A) {f : V → ℝ}
    (hf : ∀ x, 0 ≤ (A *ᵥ f) x) (x : V) : 0 ≤ f x := by
  have : Nonempty V := ⟨x⟩
  obtain ⟨x₀, -, hmin⟩ := exists_min_image univ f univ_nonempty
  refine le_trans ?_ (hmin x (mem_univ x))
  by_contra hneg
  rw [not_le] at hneg
  -- at a negative minimum the row sum vanishes and the minimum spreads along the chain
  have key : ∀ a, f a = f x₀ → (∑ z, A a z = 0) ∧ ∀ b, A a b < 0 → f b = f x₀ := by
    intro a ha
    have hterm : ∀ b ∈ univ, A a b * (f b - f x₀) ≤ 0 := fun b _ => by
      rcases eq_or_ne a b with rfl | hab
      · simp [ha]
      · exact mul_nonpos_of_nonpos_of_nonneg (hA.offDiag_nonpos a b hab)
          (sub_nonneg.2 (hmin b (mem_univ b)))
    have hsplit : (A *ᵥ f) a = ∑ b, A a b * (f b - f x₀) + f x₀ * ∑ b, A a b := by
      simp only [mulVec, dotProduct, mul_sub, sum_sub_distrib, ← sum_mul]
      ring
    have h1 := sum_nonpos hterm
    have h2 := mul_nonpos_of_nonpos_of_nonneg hneg.le (hA.rowSum_nonneg a)
    have h3 := hf a
    rw [hsplit] at h3
    have h4 : ∑ b, A a b * (f b - f x₀) = 0 := by linarith
    have h5 : f x₀ * ∑ b, A a b = 0 := by linarith
    refine ⟨(mul_eq_zero.1 h5).resolve_left hneg.ne, fun b hb => ?_⟩
    have := (sum_eq_zero_iff_of_nonpos hterm).1 h4 b (mem_univ b)
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hb.ne)
  obtain ⟨y, hxy, hy⟩ := hA.chain x₀
  have : f y = f x₀ := by
    clear hy
    induction hxy with
    | refl => rfl
    | tail _ hab ih => exact (key _ ih).2 _ hab
  exact hy.ne' (key y this).1

theorem eq_zero_of_mulVec_eq_zero (hA : IsChainedDominant A) {f : V → ℝ} (hf : A *ᵥ f = 0) :
    f = 0 := by
  funext x
  refine le_antisymm ?_ (hA.nonneg_of_mulVec_nonneg (fun y => by simp [hf]) x)
  have h := hA.nonneg_of_mulVec_nonneg (f := -f) (fun y => by simp [mulVec_neg, hf]) x
  simpa using h

theorem diag_pos [DecidableEq V] (hA : IsChainedDominant A) (x : V) : 0 < A x x := by
  have hrow : ∑ y, A x y = A x x + ∑ y ∈ univ.erase x, A x y :=
    (add_sum_erase _ _ (mem_univ x)).symm
  have hoff : ∀ y ∈ univ.erase x, A x y ≤ 0 := fun y hy =>
    hA.offDiag_nonpos x y (ne_of_mem_erase hy).symm
  have h1 := sum_nonpos hoff
  by_contra h
  rw [not_lt] at h
  have h0 := hA.rowSum_nonneg x
  have hz : ∑ y ∈ univ.erase x, A x y = 0 := by linarith
  have hxx : A x x = 0 := by linarith
  have hrow0 : ∀ y, A x y = 0 := fun y => by
    rcases eq_or_ne y x with rfl | hy
    · exact hxx
    · exact (sum_eq_zero_iff_of_nonpos hoff).1 hz y (mem_erase.2 ⟨hy, mem_univ y⟩)
  obtain ⟨y, hxy, hy⟩ := hA.chain x
  rcases hxy.cases_head with rfl | ⟨b, hb, -⟩
  · simp [hrow0] at hy
  · simp [hrow0] at hb

/-- **The determinant is positive**: the path from the diagonal to the matrix stays
invertible. -/
theorem det_pos [DecidableEq V] (hA : IsChainedDominant A) : 0 < A.det := by
  set D : Matrix V V ℝ := diagonal fun x => A x x with hD
  set B : ℝ → Matrix V V ℝ := fun t => D + t • (A - D) with hB
  have hoff : ∀ t x y, x ≠ y → B t x y = t * A x y := fun t x y h => by
    simp [hB, hD, h]
  have hdiag : ∀ t x, B t x x = A x x := fun t x => by simp [hB, hD]
  have hsum : ∀ t x, ∑ y, B t x y = (1 - t) * A x x + t * ∑ y, A x y := fun t x => by
    have h : ∀ y, B t x y = (1 - t) * D x y + t * A x y := fun y => by
      simp only [hB, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    have hDs : ∑ y, D x y = A x x := by simp [hD, diagonal_apply]
    simp only [h, sum_add_distrib, ← mul_sum, hDs]
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (B t).det ≠ 0 := by
    intro t ⟨ht0, ht1⟩ hdet
    have hBt : IsChainedDominant (B t) := by
      have hrow : ∀ x, 0 ≤ (1 - t) * A x x := fun x =>
        mul_nonneg (sub_nonneg.2 ht1) (hA.diag_pos x).le
      refine ⟨fun x y h => ?_, fun x => ?_, fun x => ?_⟩
      · rw [hoff t x y h]
        exact mul_nonpos_of_nonneg_of_nonpos ht0 (hA.offDiag_nonpos x y h)
      · rw [hsum]
        exact add_nonneg (hrow x) (mul_nonneg ht0 (hA.rowSum_nonneg x))
      · rcases ht1.lt_or_eq with h | rfl
        · refine ⟨x, .refl, ?_⟩
          rw [hsum]
          exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) (hA.diag_pos x))
            (mul_nonneg ht0 (hA.rowSum_nonneg x))
        · have : B 1 = A := by simp [hB]
          rw [this]
          exact hA.chain x
    obtain ⟨v, hv, h0⟩ := exists_mulVec_eq_zero_iff.2 hdet
    exact hv (hBt.eq_zero_of_mulVec_eq_zero h0)
  have hcont : Continuous fun t => (B t).det :=
    (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  have h0 : 0 < (B 0).det := by
    have : B 0 = D := by simp [hB]
    rw [this, hD, det_diagonal]
    exact prod_pos fun x _ => hA.diag_pos x
  have h1 : B 1 = A := by simp [hB]
  by_contra h
  rw [not_lt, ← h1] at h
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (α := ℝ) zero_le_one hcont.continuousOn
    ⟨h, h0.le⟩
  exact hne t ht ht0

theorem isUnit_det [DecidableEq V] (hA : IsChainedDominant A) : IsUnit A.det :=
  isUnit_iff_ne_zero.2 hA.det_pos.ne'

/-- **The inverse is nonnegative**, entry by entry. -/
theorem inv_nonneg [DecidableEq V] (hA : IsChainedDominant A) (x y : V) : 0 ≤ A⁻¹ x y := by
  refine hA.nonneg_of_mulVec_nonneg (f := fun a => A⁻¹ a y) (fun a => ?_) x
  have h : (A *ᵥ fun b => A⁻¹ b y) a = (A * A⁻¹) a y := by
    simp only [mulVec, dotProduct, Matrix.mul_apply]
  rw [h, mul_nonsing_inv _ hA.isUnit_det, Matrix.one_apply]
  split_ifs <;> norm_num

end IsChainedDominant

end PhysicsMath.Mathematics
