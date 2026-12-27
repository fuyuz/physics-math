module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Order.IntermediateValue
public import PhysicsMath.ClassicalMechanics.Kepler.CentralForce

/-!
# Rotations of three-dimensional space

The cross product `×` of three-dimensional Euclidean space (`Kepler.cross`) as a continuous bilinear
map, rotations, the vector of an antisymmetric operator and rotations about an axis. No physics is
used in this file.

## Main results
- `IsRotation.map_cross`: rotations preserve the cross product
- `cross_axial`: every antisymmetric operator is `a ↦ ω × a` with `ω = axial S`
- `isRotation_axisRotation`: the rotation about a unit vector by an angle `θ`

## References
- H. Goldstein, C. Poole, J. Safko, *Classical Mechanics*, ch. 4
-/

@[expose] public section

open Real
open scoped InnerProductSpace

namespace PhysicsMath.ClassicalMechanics.RigidBodies

open Kepler

/-- Three-dimensional Euclidean space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The `k`-th vector of the standard orthonormal basis. -/
noncomputable abbrev unit (k : Fin 3) : Space := EuclideanSpace.single k 1

/-- The coordinates of a cross product. -/
theorem cross_apply_zero (a b : Space) : cross a b 0 = a 1 * b 2 - a 2 * b 1 := by
  simp [cross, cross_apply]

theorem cross_apply_one (a b : Space) : cross a b 1 = a 2 * b 0 - a 0 * b 2 := by
  simp [cross, cross_apply]

theorem cross_apply_two (a b : Space) : cross a b 2 = a 0 * b 1 - a 1 * b 0 := by
  simp [cross, cross_apply]

/-- The inner product in coordinates. -/
theorem inner_eq (a b : Space) : ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- The cross product as a continuous bilinear map. -/
noncomputable def crossL : Space →L[ℝ] Space →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => LinearMap.toContinuousLinearMap
        { toFun := fun b => cross a b
          map_add' := fun b c => by
            ext i
            fin_cases i <;> simp [cross, cross_apply] <;> ring
          map_smul' := fun r b => by
            ext i
            fin_cases i <;> simp [cross, cross_apply] }
      map_add' := fun a b => by
        refine ContinuousLinearMap.ext fun c => ?_
        change cross (a + b) c = cross a c + cross b c
        ext i
        fin_cases i <;> simp [cross, cross_apply]
      map_smul' := fun r a => by
        refine ContinuousLinearMap.ext fun c => ?_
        change cross (r • a) c = r • cross a c
        ext i
        fin_cases i <;> simp [cross, cross_apply] }

@[simp]
theorem crossL_apply (a b : Space) : crossL a b = cross a b := rfl

theorem cross_add_left (a b c : Space) : cross (a + b) c = cross a c + cross b c := by
  simp [← crossL_apply]

theorem cross_add_right (a b c : Space) : cross a (b + c) = cross a b + cross a c := by
  simp [← crossL_apply]

theorem cross_smul_left (r : ℝ) (a b : Space) : cross (r • a) b = r • cross a b := by
  simp [← crossL_apply]

theorem cross_smul_right (r : ℝ) (a b : Space) : cross a (r • b) = r • cross a b := by
  simp [← crossL_apply]

@[simp]
theorem cross_zero_left (a : Space) : cross 0 a = 0 := by
  simp [← crossL_apply]

@[simp]
theorem cross_zero_right (a : Space) : cross a 0 = 0 := by
  simp [← crossL_apply]

theorem cross_sum_right {ι : Type*} (s : Finset ι) (a : Space) (f : ι → Space) :
    cross a (∑ i ∈ s, f i) = ∑ i ∈ s, cross a (f i) := by
  simp only [← crossL_apply, map_sum]

theorem cross_sum_left {ι : Type*} (s : Finset ι) (a : Space) (f : ι → Space) :
    cross (∑ i ∈ s, f i) a = ∑ i ∈ s, cross (f i) a := by
  simp only [← crossL_apply, map_sum, FunLike.coe_sum, Finset.sum_apply]

@[simp]
theorem cross_self (a : Space) : cross a a = 0 := by
  ext i
  fin_cases i <;> simp [cross]

theorem cross_anticomm (a b : Space) : cross a b = -cross b a := by
  ext i
  fin_cases i <;> simp [cross, cross_apply] <;> ring

/-- `a × (b × c) = ⟪a, c⟫ b - ⟪a, b⟫ c`. -/
theorem cross_cross (a b c : Space) :
    cross a (cross b c) = ⟪a, c⟫_ℝ • b - ⟪a, b⟫_ℝ • c := by
  ext i
  fin_cases i <;> simp [cross, cross_apply, inner_eq] <;> ring

/-- The triple product is invariant under cyclic permutations: `⟪a × b, c⟫ = ⟪a, b × c⟫`. -/
theorem inner_cross_left (a b c : Space) : ⟪cross a b, c⟫_ℝ = ⟪a, cross b c⟫_ℝ := by
  simp only [inner_eq, cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-- `⟪a, b × c⟫ = ⟪b, c × a⟫`. -/
theorem inner_cross_cycle (a b c : Space) : ⟪a, cross b c⟫_ℝ = ⟪b, cross c a⟫_ℝ := by
  simp only [inner_eq, cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-- `⟪a × b, c × d⟫ = ⟪a, c⟫⟪b, d⟫ - ⟪a, d⟫⟪b, c⟫`. -/
theorem inner_cross_cross (a b c d : Space) :
    ⟪cross a b, cross c d⟫_ℝ = ⟪a, c⟫_ℝ * ⟪b, d⟫_ℝ - ⟪a, d⟫_ℝ * ⟪b, c⟫_ℝ := by
  simp only [inner_eq, cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-- A **rotation**: a linear map that preserves inner products and orientation. -/
structure IsRotation (A : Space →L[ℝ] Space) : Prop where
  inner_map : ∀ a b, ⟪A a, A b⟫_ℝ = ⟪a, b⟫_ℝ
  det_eq_one : LinearMap.det (A : Space →ₗ[ℝ] Space) = 1

/-- The determinant of three vectors in the standard basis is their triple product. -/
theorem det_eq_inner_cross (a b c : Space) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![a, b, c] = ⟪cross a b, c⟫_ℝ := by
  rw [Module.Basis.det_apply, Matrix.det_fin_three, inner_eq, cross_apply_zero, cross_apply_one,
    cross_apply_two]
  simp [Module.Basis.toMatrix_apply]
  ring

namespace IsRotation

variable {A : Space →L[ℝ] Space} (hA : IsRotation A)
include hA

theorem injective : Function.Injective A := fun a b h => by
  refine ext_inner_right ℝ fun c => ?_
  rw [← hA.inner_map a, ← hA.inner_map b, h]

theorem surjective : Function.Surjective A :=
  LinearMap.surjective_of_injective (f := (A : Space →ₗ[ℝ] Space)) hA.injective

theorem adjoint_apply_apply (a : Space) : ContinuousLinearMap.adjoint A (A a) = a := by
  refine ext_inner_right ℝ fun c => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, hA.inner_map]

theorem apply_adjoint_apply (a : Space) : A (ContinuousLinearMap.adjoint A a) = a := by
  obtain ⟨b, rfl⟩ := hA.surjective a
  rw [hA.adjoint_apply_apply]

theorem norm_map (a : Space) : ‖A a‖ = ‖a‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, hA.inner_map]

/-- **Rotations preserve the cross product.** -/
theorem map_cross (a b : Space) : A (cross a b) = cross (A a) (A b) := by
  refine ext_inner_right ℝ fun c => ?_
  obtain ⟨d, rfl⟩ := hA.surjective c
  rw [hA.inner_map, ← det_eq_inner_cross, ← det_eq_inner_cross]
  have h : ![A a, A b, A d] = (A : Space →ₗ[ℝ] Space) ∘ ![a, b, d] := by
    ext i : 1
    fin_cases i <;> rfl
  rw [h, Module.Basis.det_comp, hA.det_eq_one, one_mul]

end IsRotation

/-- The vector `ω` of an operator `S`, such that `S a = ω × a` if `S` is antisymmetric. -/
noncomputable def axial (S : Space →L[ℝ] Space) : Space :=
  WithLp.toLp 2 ![S (unit 1) 2, S (unit 2) 0, S (unit 0) 1]

/-- `axial` as a continuous linear map. -/
noncomputable def axialL : (Space →L[ℝ] Space) →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := axial
      map_add' := fun S T => by
        ext i
        fin_cases i <;> simp [axial]
      map_smul' := fun r S => by
        ext i
        fin_cases i <;> simp [axial] }

@[simp]
theorem axialL_apply (S : Space →L[ℝ] Space) : axialL S = axial S := rfl

/-- **Every antisymmetric operator is a cross product**: `S a = (axial S) × a`. -/
theorem cross_axial {S : Space →L[ℝ] Space} (hS : ∀ a b, ⟪S a, b⟫_ℝ = -⟪a, S b⟫_ℝ) (a : Space) :
    cross (axial S) a = S a := by
  have h : ∀ i j : Fin 3, S (unit i) j = -S (unit j) i := by
    intro i j
    have h := hS (unit i) (unit j)
    rw [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left] at h
    simpa using h
  have hd : ∀ i : Fin 3, S (unit i) i = 0 := fun i => by linarith [h i i]
  have ha : a = a 0 • unit 0 + a 1 • unit 1 + a 2 • unit 2 := by
    ext i
    fin_cases i <;> simp
  have hSa : S a = a 0 • S (unit 0) + a 1 • S (unit 1) + a 2 • S (unit 2) := by
    conv_lhs => rw [ha]
    simp only [map_add, map_smul]
  rw [hSa]
  ext i
  fin_cases i
  · change cross (axial S) a 0 = _
    simp [cross_apply_zero, axial, hd, h 1 0]
    ring
  · change cross (axial S) a 1 = _
    simp [cross_apply_one, axial, hd, h 2 1]
    ring
  · change cross (axial S) a 2 = _
    simp [cross_apply_two, axial, hd, h 0 2]
    ring

/-- A vector is determined by the cross products with it. -/
theorem eq_of_cross_eq {w w' : Space} (h : ∀ a, cross w a = cross w' a) : w = w' := by
  have h0 := congrArg (fun y : Space => y 2) (h (unit 1))
  have h1 := congrArg (fun y : Space => y 0) (h (unit 2))
  have h2 := congrArg (fun y : Space => y 1) (h (unit 0))
  simp [cross_apply_zero, cross_apply_one, cross_apply_two] at h0 h1 h2
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The rotation by the angle `θ` about the unit vector `n` (Rodrigues' formula). -/
noncomputable def axisRotation (n : Space) (θ : ℝ) : Space →L[ℝ] Space :=
  cos θ • ContinuousLinearMap.id ℝ Space + sin θ • crossL n
    + (1 - cos θ) • (innerSL ℝ n).smulRight n

theorem axisRotation_apply (n : Space) (θ : ℝ) (a : Space) :
    axisRotation n θ a = cos θ • a + sin θ • cross n a + ((1 - cos θ) * ⟪n, a⟫_ℝ) • n := by
  simp [axisRotation, smul_smul]

@[simp]
theorem axisRotation_zero (n : Space) : axisRotation n 0 = ContinuousLinearMap.id ℝ Space := by
  refine ContinuousLinearMap.ext fun a => ?_
  simp [axisRotation_apply]

/-- A rotation leaves its axis fixed. -/
theorem axisRotation_axis {n : Space} (hn : ‖n‖ = 1) (θ : ℝ) : axisRotation n θ n = n := by
  rw [axisRotation_apply, cross_self, real_inner_self_eq_norm_sq, hn]
  module

/-- The rotation about an axis depends smoothly on the angle. -/
theorem contDiff_axisRotation (n : Space) {k : WithTop ℕ∞} : ContDiff ℝ k (axisRotation n) :=
  ((contDiff_cos.smul contDiff_const).add (contDiff_sin.smul contDiff_const)).add
    ((contDiff_const.sub contDiff_cos).smul contDiff_const)

/-- The derivative of the rotation with respect to the angle. -/
theorem hasDerivAt_axisRotation (n : Space) (θ : ℝ) :
    HasDerivAt (axisRotation n) ((-sin θ) • ContinuousLinearMap.id ℝ Space + cos θ • crossL n
      + sin θ • (innerSL ℝ n).smulRight n) θ := by
  have h := (((hasDerivAt_cos θ).smul_const (ContinuousLinearMap.id ℝ Space)).add
    ((hasDerivAt_sin θ).smul_const (crossL n))).add
    (((hasDerivAt_cos θ).const_sub 1).smul_const ((innerSL ℝ n).smulRight n))
  rw [neg_neg] at h
  exact h

theorem isRotation_axisRotation {n : Space} (hn : ‖n‖ = 1) (θ : ℝ) :
    IsRotation (axisRotation n θ) := by
  have hnn : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hinner : ∀ θ a b, ⟪axisRotation n θ a, axisRotation n θ b⟫_ℝ = ⟪a, b⟫_ℝ := by
    intro θ a b
    have h1 : ⟪n, cross n a⟫_ℝ = 0 := by
      rw [← inner_cross_left, cross_self, inner_zero_left]
    have h2 : ⟪n, cross n b⟫_ℝ = 0 := by
      rw [← inner_cross_left, cross_self, inner_zero_left]
    have h3 : ⟪a, cross n b⟫_ℝ = -⟪cross n a, b⟫_ℝ := by
      rw [cross_anticomm n a, inner_neg_left, neg_neg, inner_cross_left]
    have h4 : ⟪cross n a, cross n b⟫_ℝ = ⟪a, b⟫_ℝ - ⟪n, a⟫_ℝ * ⟪n, b⟫_ℝ := by
      rw [inner_cross_cross, hnn, one_mul, real_inner_comm n a]
      ring
    simp only [axisRotation_apply, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, h1, h2, h3, h4, hnn, real_inner_comm n a,
      real_inner_comm n (cross n a)]
    linear_combination (⟪a, b⟫_ℝ - ⟪n, a⟫_ℝ * ⟪n, b⟫_ℝ) * sin_sq_add_cos_sq θ
  refine ⟨hinner θ, ?_⟩
  -- the determinant is `1` or `-1`, depends continuously on the angle and is `1` at `0`
  set b := EuclideanSpace.basisFun (Fin 3) ℝ with hb
  have hpm : ∀ θ, LinearMap.det (axisRotation n θ : Space →ₗ[ℝ] Space) = 1
      ∨ LinearMap.det (axisRotation n θ : Space →ₗ[ℝ] Space) = -1 := by
    intro θ
    let f : Space →ₗᵢ[ℝ] Space :=
      (axisRotation n θ : Space →ₗ[ℝ] Space).isometryOfInner (hinner θ)
    have h := b.det_to_matrix_orthonormalBasis_real
      (b.map (f.toLinearIsometryEquiv rfl))
    have hcomp : (b.map (f.toLinearIsometryEquiv rfl) : Fin 3 → Space)
        = (axisRotation n θ : Space →ₗ[ℝ] Space) ∘ b.toBasis := by
      ext i : 1
      rw [b.coe_toBasis]
      rfl
    rw [hcomp, Module.Basis.det_comp, Module.Basis.det_self, mul_one] at h
    exact h
  have hcont : Continuous fun θ => LinearMap.det (axisRotation n θ : Space →ₗ[ℝ] Space) :=
    ContinuousLinearMap.continuous_det.comp (contDiff_axisRotation n (k := 0)).continuous
  refine (hpm θ).resolve_right fun hneg => ?_
  have h0 : (0 : ℝ) ∈ Set.uIcc (LinearMap.det (axisRotation n 0 : Space →ₗ[ℝ] Space))
      (LinearMap.det (axisRotation n θ : Space →ₗ[ℝ] Space)) := by
    rw [hneg, axisRotation_zero, ContinuousLinearMap.coe_id, LinearMap.det_id]
    exact Set.mem_uIcc.2 (Or.inr ⟨by norm_num, zero_le_one⟩)
  obtain ⟨c, -, hc⟩ := intermediate_value_uIcc (a := 0) (b := θ) hcont.continuousOn h0
  change LinearMap.det (axisRotation n c : Space →ₗ[ℝ] Space) = 0 at hc
  rcases hpm c with h | h <;> rw [hc] at h <;> norm_num at h

end PhysicsMath.ClassicalMechanics.RigidBodies
