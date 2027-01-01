module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import PhysicsMath.Mathematics.CircularVectors

/-!
# Right-handed frames and the rotations between them

For two orthonormal frames of `ℝ³` there is an orthogonal matrix that takes one into the other; it
is a rotation if both are right-handed. Pure linear algebra; no physical assumption is used.

## Main results
- `exists_isRightFrame`, `exists_orthogonal_of_frames`, `exists_rotation_of_frames`
- `eq_sum_frame`: a complex vector is the sum of its components along a frame
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Complex

/-- A right-handed orthonormal frame of `ℝ³`. -/
structure IsRightFrame (f : Fin 3 → Fin 3 → ℝ) : Prop where
  orth : ∀ k l, f k ⬝ᵥ f l = if k = l then 1 else 0
  right : f 0 ⬝ᵥ (f 1 ⨯₃ f 2) = 1

/-- A unit vector is the third vector of a right-handed frame. -/
theorem exists_isRightFrame {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) :
    ∃ f, IsRightFrame f ∧ f 2 = n := by
  obtain ⟨f, h2, -, h12, -, horth⟩ := exists_rightHandedFrame n hn
  exact ⟨f, ⟨horth, by rw [h12, horth, ite_eq_left rfl]⟩, h2⟩

/-- The rotation (or reflection) that takes an orthonormal frame into another one. -/
theorem exists_orthogonal_of_frames {f g : Fin 3 → Fin 3 → ℝ}
    (hf : ∀ k l, f k ⬝ᵥ f l = if k = l then 1 else 0)
    (hg : ∀ k l, g k ⬝ᵥ g l = if k = l then 1 else 0) :
    ∃ R ∈ orthogonalGroup (Fin 3) ℝ, (∀ k, R *ᵥ f k = g k) ∧
      R.det = (f 0 ⬝ᵥ (f 1 ⨯₃ f 2)) * (g 0 ⬝ᵥ (g 1 ⨯₃ g 2)) := by
  have horth : ∀ h : Fin 3 → Fin 3 → ℝ, (∀ k l, h k ⬝ᵥ h l = if k = l then 1 else 0) →
      Matrix.of h * (Matrix.of h)ᵀ = 1 := by
    intro h hh
    ext k l
    rw [Matrix.one_apply, ← hh k l]
    rfl
  have hdet : ∀ h : Fin 3 → Fin 3 → ℝ, (Matrix.of h).det = h 0 ⬝ᵥ (h 1 ⨯₃ h 2) := by
    intro h
    rw [triple_product_eq_det]
    congr 1
    ext i j
    fin_cases i <;> rfl
  have hf' := mul_eq_one_comm.1 (horth f hf)
  refine ⟨(Matrix.of g)ᵀ * Matrix.of f, ?_, fun k => ?_, ?_⟩
  · rw [mem_orthogonalGroup_iff, transpose_mul, transpose_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.of f),
      horth f hf, Matrix.one_mul, mul_eq_one_comm.1 (horth g hg)]
  · have e : Matrix.of f *ᵥ f k = Pi.single k 1 := by
      funext l
      rw [Pi.single_apply]
      exact hf l k
    rw [← mulVec_mulVec, e, mulVec_single_one]
    rfl
  · rw [det_mul, det_transpose, hdet, hdet, mul_comm]

theorem exists_rotation_of_frames {f g : Fin 3 → Fin 3 → ℝ} (hf : IsRightFrame f)
    (hg : IsRightFrame g) :
    ∃ R ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ k, R *ᵥ f k = g k := by
  obtain ⟨R, hR, hk, hd⟩ := exists_orthogonal_of_frames hf.orth hg.orth
  rw [hf.right, hg.right, one_mul] at hd
  exact ⟨R, mem_specialOrthogonalGroup_iff.2 ⟨hR, hd⟩, hk⟩

/-- A vector is the sum of its components along a frame. -/
theorem eq_sum_frame {f : Fin 3 → Fin 3 → ℝ}
    (hf : ∀ k l, f k ⬝ᵥ f l = if k = l then 1 else 0) (e : Fin 3 → ℂ) :
    e = (ofRealVec (f 0) ⬝ᵥ e) • ofRealVec (f 0) + (ofRealVec (f 1) ⬝ᵥ e) • ofRealVec (f 1)
      + (ofRealVec (f 2) ⬝ᵥ e) • ofRealVec (f 2) := by
  funext i
  have h : ∀ j : Fin 3, (∑ k, (f k i : ℂ) * f k j) = if i = j then 1 else 0 := fun j => by
    have := congrArg ofRealHom (sum_mul_of_orthonormal f hf i j)
    simpa only [map_sum, map_mul, apply_ite ofRealHom, map_one, map_zero,
      ofRealHom_eq_coe] using this
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [Fin.sum_univ_three] at h0 h1 h2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_three, ofRealVec]
  have hi : e i = (if i = 0 then 1 else 0) * e 0 + (if i = 1 then 1 else 0) * e 1
      + (if i = 2 then 1 else 0) * e 2 := by
    fin_cases i <;> simp
  rw [hi, ← h0, ← h1, ← h2]
  ring

end PhysicsMath.Mathematics
