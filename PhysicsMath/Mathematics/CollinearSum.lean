module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
# The equality case of the triangle inequality in `ℝⁿ`

If the length of a sum of vectors is the sum of their lengths, all of them point in the same
direction. Pure linear algebra; no physical assumption is used.

## Main results
- `exists_unit_eq_smul_of_sum`
-/

@[expose] public section

open Matrix

namespace PhysicsMath.Mathematics

variable {ι κ : Type*} [Fintype κ]

/-- **All summands are parallel**: if `|kᵢ| = ωᵢ > 0` and `|∑ kᵢ| = ∑ ωᵢ`, there is a unit
vector `n` with `kᵢ = ωᵢ n` for all `i`. -/
theorem exists_unit_eq_smul_of_sum {s : Finset ι} (hs : s.Nonempty) {k : ι → κ → ℝ} {ω : ι → ℝ}
    (hω : ∀ i ∈ s, 0 < ω i) (hk : ∀ i ∈ s, k i ⬝ᵥ k i = ω i ^ 2)
    (hsum : (∑ i ∈ s, k i) ⬝ᵥ (∑ i ∈ s, k i) = (∑ i ∈ s, ω i) ^ 2) :
    ∃ n : κ → ℝ, n ⬝ᵥ n = 1 ∧ ∀ i ∈ s, k i = ω i • n := by
  have hW : 0 < ∑ i ∈ s, ω i := Finset.sum_pos hω hs
  set n : κ → ℝ := (∑ i ∈ s, ω i)⁻¹ • ∑ i ∈ s, k i with hn
  have hnn : n ⬝ᵥ n = 1 := by
    rw [hn, smul_dotProduct, dotProduct_smul, hsum, smul_eq_mul, smul_eq_mul]
    field_simp
  have hsq : ∀ i ∈ s, (k i - ω i • n) ⬝ᵥ (k i - ω i • n) = 2 * ω i * (ω i - n ⬝ᵥ k i) :=
    fun i hi => by
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hk i hi, hnn, dotProduct_comm (k i) n]
      ring
  have h0 : ∀ v : κ → ℝ, 0 ≤ v ⬝ᵥ v := fun v =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg (v j)
  have hle : ∀ i ∈ s, n ⬝ᵥ k i ≤ ω i := fun i hi => by
    have h1 := h0 (k i - ω i • n)
    rw [hsq i hi] at h1
    have := nonneg_of_mul_nonneg_right h1 (mul_pos two_pos (hω i hi))
    linarith
  have htot : ∑ i ∈ s, n ⬝ᵥ k i = ∑ i ∈ s, ω i := by
    rw [← dotProduct_sum, hn, smul_dotProduct, hsum, smul_eq_mul]
    field_simp
  refine ⟨n, hnn, fun i hi => ?_⟩
  have h1 := (Finset.sum_eq_sum_iff_of_le hle).1 htot i hi
  have h2 := hsq i hi
  rw [h1, sub_self, mul_zero, dotProduct_self_eq_zero, sub_eq_zero] at h2
  exact h2

end PhysicsMath.Mathematics
