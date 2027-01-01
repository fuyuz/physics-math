module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The diagonal of the inverse of a covariance matrix

For a positive definite real matrix `C`, thought of as the covariance of a random vector `z`, the
product `cᵢ = Cᵢᵢ (C⁻¹)ᵢᵢ` is at least `1`, and `cᵢ - 1` measures how strongly `zᵢ` is
correlated with the other coordinates: for a linear function `w · z` of the other coordinates,
`⟨zᵢ (w·z)⟩² ≤ ⟨(w·z)²⟩ (Cᵢᵢ - 1/(C⁻¹)ᵢᵢ)`.

## Main results
- `sq_dotProduct_mulVec_le`: the inequality of Cauchy and Schwarz for a positive semidefinite
  matrix
- `sq_mulVec_apply_le`, `one_le_apply_mul_inv_apply`
- `two_mul_trace_add_sum_inv_eq_zero`: the trace identity of `A C + C Aᵀ + diag d = 0`
-/

@[expose] public section

open Matrix Finset

namespace PhysicsMath.Mathematics

variable {n : Type*} [Fintype n]

/-- The inequality of Cauchy and Schwarz for a positive semidefinite matrix. -/
theorem sq_dotProduct_mulVec_le {C : Matrix n n ℝ} (hC : C.PosSemidef) (u v : n → ℝ) :
    (u ⬝ᵥ C *ᵥ v) ^ 2 ≤ (u ⬝ᵥ C *ᵥ u) * (v ⬝ᵥ C *ᵥ v) := by
  have hsymm : v ⬝ᵥ C *ᵥ u = u ⬝ᵥ C *ᵥ v := by
    have hT : Cᵀ = C := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact hC.isHermitian.eq
    rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]
  have hq : ∀ t : ℝ, 0 ≤ (v ⬝ᵥ C *ᵥ v) * (t * t) + 2 * (u ⬝ᵥ C *ᵥ v) * t
      + u ⬝ᵥ C *ᵥ u := fun t => by
    have h := hC.dotProduct_mulVec_nonneg (u + t • v)
    rw [star_trivial, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
      dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct, hsymm] at h
    simp only [smul_eq_mul] at h
    linear_combination h
  have := discrim_le_zero hq
  rw [discrim] at this
  linear_combination this / 4

variable [DecidableEq n] {C : Matrix n n ℝ}

private theorem sq_mulVec_apply_le_and (hC : C.PosDef) (i : n) {w : n → ℝ} (hw : w i = 0) :
    ((C *ᵥ w) i) ^ 2 ≤ (w ⬝ᵥ C *ᵥ w) * (C i i - (C⁻¹ i i)⁻¹) ∧ 0 ≤ C i i - (C⁻¹ i i)⁻¹ := by
  have hdet : IsUnit C.det := (isUnit_iff_isUnit_det _).1 hC.isUnit
  have hs : 0 < C⁻¹ i i := hC.inv.diag_pos
  set g : n → ℝ := C⁻¹ *ᵥ Pi.single i 1 with hg
  have hCg : C *ᵥ g = Pi.single i 1 := by
    rw [hg, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hgi : g i = C⁻¹ i i := by rw [hg, mulVec_single_one, col_apply]
  have hT : Cᵀ = C := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hC.isHermitian.eq
  have hswap : ∀ v : n → ℝ, g ⬝ᵥ C *ᵥ v = v i := fun v => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hT, hCg, single_one_dotProduct]
  set u : n → ℝ := Pi.single i 1 - (C⁻¹ i i)⁻¹ • g with hu
  have huv : ∀ v : n → ℝ, u ⬝ᵥ C *ᵥ v = (C *ᵥ v) i - (C⁻¹ i i)⁻¹ * v i := fun v => by
    rw [hu, sub_dotProduct, smul_dotProduct, hswap, single_one_dotProduct, smul_eq_mul]
  have huu : u ⬝ᵥ C *ᵥ u = C i i - (C⁻¹ i i)⁻¹ := by
    have hui : u i = 0 := by
      rw [hu, Pi.sub_apply, Pi.single_eq_same, Pi.smul_apply, hgi, smul_eq_mul,
        inv_mul_cancel₀ hs.ne', sub_self]
    rw [huv, hui, mul_zero, sub_zero, hu, mulVec_sub, mulVec_smul, hCg, Pi.sub_apply,
      Pi.smul_apply, Pi.single_eq_same, mulVec_single_one, col_apply, smul_eq_mul, mul_one]
  have hcs := sq_dotProduct_mulVec_le hC.posSemidef u w
  rw [huv w, hw, mul_zero, sub_zero, huu, mul_comm] at hcs
  refine ⟨hcs, ?_⟩
  have h := hC.posSemidef.dotProduct_mulVec_nonneg u
  rwa [star_trivial, huu] at h

/-- The correlation of `zᵢ` with a linear function of the other coordinates is controlled by the
`i`-th diagonal entry of the inverse. -/
theorem sq_mulVec_apply_le (hC : C.PosDef) (i : n) {w : n → ℝ} (hw : w i = 0) :
    ((C *ᵥ w) i) ^ 2 ≤ (w ⬝ᵥ C *ᵥ w) * (C i i - (C⁻¹ i i)⁻¹) :=
  (sq_mulVec_apply_le_and hC i hw).1

/-- `1 ≤ Cᵢᵢ (C⁻¹)ᵢᵢ`. -/
theorem one_le_apply_mul_inv_apply (hC : C.PosDef) (i : n) : 1 ≤ C i i * C⁻¹ i i := by
  have hs : 0 < C⁻¹ i i := hC.inv.diag_pos
  have h := (sq_mulVec_apply_le_and hC i (w := 0) rfl).2
  rw [sub_nonneg, inv_le_iff_one_le_mul₀ hs] at h
  exact h

/-- If `A C + C Aᵀ + diag d = 0` with `C` invertible, then `2 tr A + ∑ (C⁻¹)ₐₐ dₐ = 0`. -/
theorem two_mul_trace_add_sum_inv_eq_zero {A : Matrix n n ℝ} {d : n → ℝ} (hC : IsUnit C.det)
    (h : A * C + C * Aᵀ + diagonal d = 0) : 2 * A.trace + ∑ a, C⁻¹ a a * d a = 0 := by
  have h' := congrArg (fun M => (C⁻¹ * M).trace) h
  have h1 : (C⁻¹ * (A * C)).trace = A.trace := by
    rw [trace_mul_comm, Matrix.mul_assoc, mul_nonsing_inv _ hC, Matrix.mul_one]
  have h2 : (C⁻¹ * (C * Aᵀ)).trace = A.trace := by
    rw [← Matrix.mul_assoc, nonsing_inv_mul _ hC, Matrix.one_mul, trace_transpose]
  have h3 : (C⁻¹ * diagonal d).trace = ∑ a, C⁻¹ a a * d a := by
    simp only [trace, Matrix.diag, mul_diagonal]
  simp only [Matrix.mul_add, trace_add, Matrix.mul_zero, trace_zero, h1, h2, h3] at h'
  rw [two_mul]
  exact h'

end PhysicsMath.Mathematics
