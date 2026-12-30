module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Rotations in a coordinate plane

The rotation of `ℝⁿ` by the angle `α` in the plane of two coordinates `i ≠ j`. Pure mathematics;
no physical assumption is used.

## Main definitions
- `rotateCoords`, `coordinateRotation hij α`

## Main results
- `inner_coordinateRotation`: the inner product of two vectors rotated by different angles
-/

@[expose] public section

open Real Finset
open scoped InnerProductSpace

namespace PhysicsMath.Mathematics

variable {n : ℕ} {i j : Fin n}

/-- The rotation by `α` in the plane of the coordinates `i` and `j`, as a function. -/
noncomputable def rotateCoords (i j : Fin n) (α : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k => if k = i then cos α * v i - sin α * v j
    else if k = j then sin α * v i + cos α * v j else v k

/-- A sum that differs from another only in the coordinates `i` and `j`. -/
private theorem sum_split (hij : i ≠ j) (f g : Fin n → ℝ) (h : ∀ k, k ≠ i → k ≠ j → f k = g k) :
    ∑ k, f k = ∑ k, g k + (f i - g i) + (f j - g j) := by
  have h' : ∑ k, (f k - g k) = (f i - g i) + (f j - g j) :=
    Fintype.sum_eq_add i j hij fun k hk => sub_eq_zero.2 (h k hk.1 hk.2)
  rw [sum_sub_distrib] at h'
  linarith

private theorem inner_rotateCoords (hij : i ≠ j) (α α' : ℝ) (v w : EuclideanSpace ℝ (Fin n)) :
    ⟪rotateCoords i j α v, rotateCoords i j α' w⟫_ℝ
      = ⟪v, w⟫_ℝ - (v i * w i + v j * w j)
        + (cos (α - α') * (v i * w i + v j * w j)
          + sin (α - α') * (v i * w j - v j * w i)) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [sum_split hij (fun k => rotateCoords i j α' w k * rotateCoords i j α v k)
    (fun k => w k * v k) fun k hi hj => by simp [rotateCoords, hi, hj]]
  simp only [rotateCoords, ite_true, hij.symm, ite_false]
  rw [cos_sub, sin_sub]
  ring

/-- **The rotation** by the angle `α` in the plane of the coordinates `i ≠ j`. -/
noncomputable def coordinateRotation (hij : i ≠ j) (α : ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearIsometry.toLinearIsometryEquiv
    (LinearMap.isometryOfInner
      { toFun := rotateCoords i j α
        map_add' := fun v w => by
          ext k
          simp only [rotateCoords, PiLp.add_apply]
          split_ifs <;> ring
        map_smul' := fun c v => by
          ext k
          simp only [rotateCoords, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> ring }
      fun v w => by
        change ⟪rotateCoords i j α v, rotateCoords i j α w⟫_ℝ = ⟪v, w⟫_ℝ
        rw [inner_rotateCoords hij, sub_self, cos_zero, sin_zero]
        ring)
    rfl

/-- The coordinate `i` of a rotated vector. -/
theorem coordinateRotation_apply_left (hij : i ≠ j) (α : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    coordinateRotation hij α v i = cos α * v i - sin α * v j :=
  ite_eq_left rfl

/-- The coordinate `j` of a rotated vector. -/
theorem coordinateRotation_apply_right (hij : i ≠ j) (α : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    coordinateRotation hij α v j = sin α * v i + cos α * v j :=
  (ite_eq_right hij.symm).trans (ite_eq_left rfl)

/-- The inner product of two vectors rotated by the angles `α` and `α'` in the same plane. -/
theorem inner_coordinateRotation (hij : i ≠ j) (α α' : ℝ) (v w : EuclideanSpace ℝ (Fin n)) :
    ⟪coordinateRotation hij α v, coordinateRotation hij α' w⟫_ℝ
      = ⟪v, w⟫_ℝ - (v i * w i + v j * w j)
        + (cos (α - α') * (v i * w i + v j * w j)
          + sin (α - α') * (v i * w j - v j * w i)) :=
  inner_rotateCoords hij α α' v w

/-- The part of the inner product in the plane of the rotation. -/
theorem plane_coordinateRotation (hij : i ≠ j) (α α' : ℝ) (v w : EuclideanSpace ℝ (Fin n)) :
    coordinateRotation hij α v i * coordinateRotation hij α' w i
        + coordinateRotation hij α v j * coordinateRotation hij α' w j
      = cos (α - α') * (v i * w i + v j * w j) + sin (α - α') * (v i * w j - v j * w i) := by
  simp only [coordinateRotation_apply_left, coordinateRotation_apply_right]
  rw [cos_sub, sin_sub]
  ring

/-- A rotated vector depends continuously on the angle and on the vector. -/
theorem continuous_coordinateRotation (hij : i ≠ j) {X : Type*} [TopologicalSpace X] {α : X → ℝ}
    {v : X → EuclideanSpace ℝ (Fin n)} (hα : Continuous α) (hv : Continuous v) :
    Continuous fun x => coordinateRotation hij (α x) (v x) := by
  change Continuous fun x => rotateCoords i j (α x) (v x)
  unfold rotateCoords
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  have h : ∀ l : Fin n, Continuous fun x => v x l := fun l =>
    (PiLp.continuous_apply 2 _ l).comp hv
  split_ifs
  · exact ((continuous_cos.comp hα).mul (h i)).sub ((continuous_sin.comp hα).mul (h j))
  · exact ((continuous_sin.comp hα).mul (h i)).add ((continuous_cos.comp hα).mul (h j))
  · exact h k

end PhysicsMath.Mathematics
