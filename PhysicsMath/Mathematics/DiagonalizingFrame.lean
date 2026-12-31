module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import PhysicsMath.Mathematics.OrthonormalFrame

/-!
# A frame that diagonalizes a symmetric form on a plane

For a symmetric `3 × 3` matrix `η` and a unit vector `s` there is an orthonormal pair orthogonal
to `s` on which the form of `η` has no mixed term. A complex vector that is orthogonal to the
rows of a real matrix vanishes, if the rows are nonzero and orthogonal to each other.
-/

@[expose] public section

open Complex Matrix

namespace PhysicsMath.Mathematics

variable {s : Fin 3 → ℝ}

/-- There is an orthonormal pair orthogonal to `s` on which a symmetric form is diagonal. -/
theorem exists_diagonalizing_frame {η : Matrix (Fin 3) (Fin 3) ℝ} (hη : η.IsSymm)
    (hs : s ⬝ᵥ s = 1) :
    ∃ d₁ d₂ : Fin 3 → ℝ, d₁ ⬝ᵥ d₁ = 1 ∧ d₂ ⬝ᵥ d₂ = 1 ∧ d₁ ⬝ᵥ d₂ = 0 ∧ d₁ ⬝ᵥ s = 0 ∧
      d₂ ⬝ᵥ s = 0 ∧ d₁ ⬝ᵥ (η *ᵥ d₂) = 0 ∧
      ∀ v : Fin 3 → ℝ, v = (d₁ ⬝ᵥ v) • d₁ + (d₂ ⬝ᵥ v) • d₂ + (s ⬝ᵥ v) • s := by
  obtain ⟨f, hf2, -, -, -, hf⟩ := exists_rightHandedFrame s hs
  have uu : f 0 ⬝ᵥ f 0 = 1 := by simp [hf]
  have vv : f 1 ⬝ᵥ f 1 = 1 := by simp [hf]
  have uv : f 0 ⬝ᵥ f 1 = 0 := by simp [hf]
  have us : f 0 ⬝ᵥ s = 0 := by simp [← hf2, hf]
  have vs : f 1 ⬝ᵥ s = 0 := by simp [← hf2, hf]
  have vu : f 1 ⬝ᵥ f 0 = 0 := by rw [dotProduct_comm, uv]
  set a := f 0 ⬝ᵥ (η *ᵥ f 0) - f 1 ⬝ᵥ (η *ᵥ f 1) with ha
  set c := f 0 ⬝ᵥ (η *ᵥ f 1) with hc
  have hc' : f 1 ⬝ᵥ (η *ᵥ f 0) = c := by
    rw [hc, dotProduct_mulVec, ← mulVec_transpose, hη.eq, dotProduct_comm]
  set z : ℂ := (a : ℂ) + ((2 * c : ℝ) : ℂ) * I with hz
  set θ := z.arg / 2 with hθ
  -- the angle at which the mixed component vanishes
  have key : c * Real.cos (2 * θ) - a / 2 * Real.sin (2 * θ) = 0 := by
    have h2 : 2 * θ = z.arg := by rw [hθ]; ring
    have h1 : ‖z‖ * Real.cos z.arg = a := by rw [norm_mul_cos_arg]; simp [hz]
    have h3 : ‖z‖ * Real.sin z.arg = 2 * c := by rw [norm_mul_sin_arg]; simp [hz]
    rw [h2]
    by_cases h0 : ‖z‖ = 0
    · rw [h0, zero_mul] at h1 h3
      have hc0 : c = 0 := by linarith
      simp [hc0, ← h1]
    refine mul_left_cancel₀ h0 ?_
    rw [mul_zero]
    linear_combination c * h1 - a / 2 * h3
  set C := Real.cos θ with hC
  set S := Real.sin θ with hS
  have hCS : C ^ 2 + S ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  refine ⟨C • f 0 + S • f 1, (-S) • f 0 + C • f 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, uu, vv, uv, vu,
      smul_eq_mul]
    linear_combination hCS
  · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, uu, vv, uv, vu,
      smul_eq_mul]
    linear_combination hCS
  · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, uu, vv, uv, vu,
      smul_eq_mul]
    ring
  · simp [add_dotProduct, smul_dotProduct, us, vs]
  · simp [add_dotProduct, smul_dotProduct, us, vs]
  · simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, ← hc, hc', smul_eq_mul]
    rw [Real.cos_two_mul', Real.sin_two_mul, ← hC, ← hS] at key
    rw [ha] at key
    linear_combination key
  · intro v
    have h : v = (f 0 ⬝ᵥ v) • f 0 + (f 1 ⬝ᵥ v) • f 1 + (s ⬝ᵥ v) • s := by
      funext i
      have h := fun j => sum_mul_of_orthonormal f hf i j
      have e : ∑ k, (f k ⬝ᵥ v) * f k i = v i := by
        have : ∑ k, (f k ⬝ᵥ v) * f k i = ∑ j, (∑ k, f k i * f k j) * v j := by
          simp only [dotProduct, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
        rw [this]
        simp [h]
      rw [Fin.sum_univ_three, hf2] at e
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e]
    conv_lhs => rw [h]
    funext i
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
    linear_combination (-((f 0 ⬝ᵥ v) * f 0 i + (f 1 ⬝ᵥ v) * f 1 i)) * hCS

/-- **Orthogonality to a full orthogonal family**: a complex vector that is orthogonal to the rows
of a real square matrix vanishes, if the rows are nonzero and orthogonal to each other. -/
theorem eq_zero_of_mulVec_eq_zero_of_pairwise_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (h : Pairwise fun i j => M i ⬝ᵥ M j = 0) (h0 : ∀ i, M i ≠ 0) {z : n → ℂ}
    (hz : M.map ofReal *ᵥ z = 0) : z = 0 := by
  have hMM : M * Mᵀ = diagonal fun i => M i ⬝ᵥ M i := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · rw [diagonal_apply_eq]
      rfl
    · rw [diagonal_apply_ne _ hij]
      exact h hij
  have hM : M.det ≠ 0 := by
    intro hd
    have e := congrArg det hMM
    rw [det_mul, hd, zero_mul, det_diagonal] at e
    exact Finset.prod_ne_zero_iff.2 (fun i _ => mt dotProduct_self_eq_zero.1 (h0 i)) e.symm
  refine Matrix.eq_zero_of_mulVec_eq_zero ?_ hz
  rw [show (M.map ofReal).det = (M.det : ℂ) from (RingHom.map_det ofRealHom M).symm]
  exact ofReal_ne_zero.2 hM

end PhysicsMath.Mathematics
