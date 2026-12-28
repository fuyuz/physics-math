module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import PhysicsMath.ClassicalMechanics.RigidBodies.Rotation

/-!
# The inertia tensor

A rigid body of finitely many particles with masses `m i > 0` at the positions `X i` in the body.
Its inertia tensor about the origin of the body coordinates is
`I a = ∑ i, m i (‖X i‖² a - ⟪X i, a⟫ X i) = ∑ i, m i X i × (a × X i)`.

If the origin is the centre of mass, the kinetic energy and the angular momentum of the motion
`x i = c + R (X i)` separate into the motion of the centre of mass and the rotation about it.

## Physical assumptions
None: the formulas are identities for the positions and velocities of a rigid motion.

## Main results
- `inertia_isSymmetric`, `inner_inertia_nonneg`: symmetric and positive semidefinite
- `inertia_posDef_iff`: positive definite exactly if the particles are not on a line through the
  origin
- `exists_principal_axes`: principal axes
- `inertia_shift`: the parallel axis theorem
- `kineticEnergy_eq`, `angularMomentum_eq`: separation of translation and rotation

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §32, §33
-/

@[expose] public section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace PhysicsMath.ClassicalMechanics.RigidBodies

open Mathematics

open Kepler

/-- A body of finitely many particles that keep fixed positions relative to each other. -/
structure Body (ι : Type*) where
  /-- The mass of the particle `i`. -/
  mass : ι → ℝ
  mass_pos : ∀ i, 0 < mass i
  /-- The position `X i` of the particle `i` in the body coordinates. -/
  pos : ι → Space

namespace Body

variable {ι : Type*} [Fintype ι] (B : Body ι)

/-- The total mass `M`. -/
noncomputable def totalMass : ℝ := ∑ i, B.mass i

/-- The origin of the body coordinates is the centre of mass. -/
def IsCentered : Prop := ∑ i, B.mass i • B.pos i = 0

/-- The **inertia tensor** about the origin of the body coordinates. -/
noncomputable def inertia : Space →L[ℝ] Space :=
  ∑ i, B.mass i • (‖B.pos i‖ ^ 2 • ContinuousLinearMap.id ℝ Space
    - (innerSL ℝ (B.pos i)).smulRight (B.pos i))

/-- `I a = ∑ m X × (a × X)`. -/
theorem inertia_apply (a : Space) :
    B.inertia a = ∑ i, B.mass i • cross (B.pos i) (cross a (B.pos i)) := by
  simp only [inertia, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cross_cross, real_inner_self_eq_norm_sq]
  simp

/-- `⟪a, I b⟫ = ∑ m ⟪a × X, b × X⟫`. -/
theorem inner_inertia (a b : Space) :
    ⟪a, B.inertia b⟫_ℝ = ∑ i, B.mass i * ⟪cross a (B.pos i), cross b (B.pos i)⟫_ℝ := by
  rw [inertia_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right, inner_cross_left a]

/-- The inertia tensor is symmetric. -/
theorem inertia_isSymmetric : (B.inertia : Space →ₗ[ℝ] Space).IsSymmetric := fun a b => by
  change ⟪B.inertia a, b⟫_ℝ = ⟪a, B.inertia b⟫_ℝ
  rw [real_inner_comm, inner_inertia, inner_inertia]
  simp only [real_inner_comm]

/-- The inertia tensor is positive semidefinite. -/
theorem inner_inertia_nonneg (a : Space) : 0 ≤ ⟪a, B.inertia a⟫_ℝ := by
  rw [inner_inertia]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (B.mass_pos i).le real_inner_self_nonneg

/-- `⟪a, I a⟫` vanishes exactly if every particle is on the axis `a`. -/
theorem inner_inertia_eq_zero_iff (a : Space) :
    ⟪a, B.inertia a⟫_ℝ = 0 ↔ ∀ i, cross a (B.pos i) = 0 := by
  rw [inner_inertia, Finset.sum_eq_zero_iff_of_nonneg
    fun i _ => mul_nonneg (B.mass_pos i).le real_inner_self_nonneg]
  simp [(B.mass_pos _).ne']

/-- A vector with `a × X = 0` and `a ≠ 0` has `X` on its line. -/
theorem _root_.PhysicsMath.ClassicalMechanics.RigidBodies.cross_eq_zero_iff_mem_span {a X : Space}
    (ha : a ≠ 0) : cross a X = 0 ↔ X ∈ Submodule.span ℝ {a} := by
  constructor
  · intro h
    have h' := cross_cross a a X
    rw [h, cross_zero_right] at h'
    have hn : ⟪a, a⟫_ℝ ≠ 0 := inner_self_ne_zero.2 ha
    refine Submodule.mem_span_singleton.2 ⟨(⟪a, a⟫_ℝ)⁻¹ * ⟪a, X⟫_ℝ, ?_⟩
    rw [mul_smul, sub_eq_zero.1 h'.symm, inv_smul_smul₀ hn]
  · intro h
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 h
    rw [cross_smul_right, cross_self, smul_zero]

/-- **The inertia tensor is positive definite** exactly if the particles do not lie on one line
through the origin of the body coordinates. -/
theorem inertia_posDef_iff :
    (∀ a ≠ 0, 0 < ⟪a, B.inertia a⟫_ℝ) ↔ ¬∃ u : Space, ∀ i, B.pos i ∈ Submodule.span ℝ {u} := by
  constructor
  · rintro h ⟨u, hu⟩
    obtain ⟨a, ha, hcross⟩ : ∃ a : Space, a ≠ 0 ∧ ∀ i, cross a (B.pos i) = 0 := by
      by_cases hu0 : u = 0
      · refine ⟨unitVec 0, fun h0 => ?_, fun i => ?_⟩
        · simpa using congrArg (fun y : Space => y 0) h0
        · have h0 : B.pos i = 0 := by simpa [hu0] using hu i
          rw [h0, cross_zero_right]
      · exact ⟨u, hu0, fun i => (cross_eq_zero_iff_mem_span hu0).2 (hu i)⟩
    exact (h a ha).ne' ((B.inner_inertia_eq_zero_iff a).2 hcross)
  · intro h a ha
    refine (B.inner_inertia_nonneg a).lt_of_ne fun h0 => h ⟨a, fun i => ?_⟩
    exact (cross_eq_zero_iff_mem_span ha).1 ((B.inner_inertia_eq_zero_iff a).1 h0.symm i)

/-- **Principal axes**: there is an orthonormal basis of eigenvectors of the inertia tensor, with
nonnegative principal moments of inertia. -/
theorem exists_principal_axes :
    ∃ (e : OrthonormalBasis (Fin 3) ℝ Space) (J : Fin 3 → ℝ),
      (∀ k, B.inertia (e k) = J k • e k) ∧ ∀ k, 0 ≤ J k := by
  have h := B.inertia_isSymmetric
  have hn : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin
  have heig : ∀ k, B.inertia (h.eigenvectorBasis hn k)
      = h.eigenvalues hn k • h.eigenvectorBasis hn k := fun k => h.apply_eigenvectorBasis hn k
  refine ⟨h.eigenvectorBasis hn, h.eigenvalues hn, heig, fun k => ?_⟩
  have h0 := B.inner_inertia_nonneg (h.eigenvectorBasis hn k)
  rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq,
    (h.eigenvectorBasis hn).orthonormal.norm_eq_one, one_pow, mul_one] at h0
  exact h0

/-- The same particles with the origin of the body coordinates moved by `-d`. -/
def shift (d : Space) : Body ι := ⟨B.mass, B.mass_pos, fun i => B.pos i + d⟩

/-- **The parallel axis theorem** (Steiner): about a point at the distance vector `d` from the
centre of mass, `I' a = I a + M (‖d‖² a - ⟪d, a⟫ d)`. -/
theorem inertia_shift (hB : B.IsCentered) (d a : Space) :
    (B.shift d).inertia a = B.inertia a + B.totalMass • (‖d‖ ^ 2 • a - ⟪d, a⟫_ℝ • d) := by
  have hd : ‖d‖ ^ 2 • a - ⟪d, a⟫_ℝ • d = cross d (cross a d) := by
    rw [cross_cross, real_inner_self_eq_norm_sq]
  have h1 : ∑ i, B.mass i • cross (B.pos i) (cross a d) = 0 := by
    have : ∑ i, B.mass i • cross (B.pos i) (cross a d)
        = cross (∑ i, B.mass i • B.pos i) (cross a d) := by
      simp only [cross_sum_left, cross_smul_left]
    rw [this, hB, cross_zero_left]
  have h2 : ∑ i, B.mass i • cross d (cross a (B.pos i)) = 0 := by
    have : ∑ i, B.mass i • cross d (cross a (B.pos i))
        = cross d (cross a (∑ i, B.mass i • B.pos i)) := by
      simp only [cross_sum_right, cross_smul_right]
    rw [this, hB, cross_zero_right, cross_zero_right]
  have h3 : ∑ i, B.mass i • cross d (cross a d) = B.totalMass • cross d (cross a d) := by
    rw [totalMass, Finset.sum_smul]
  rw [hd, inertia_apply, inertia_apply]
  change ∑ i, B.mass i • cross (B.pos i + d) (cross a (B.pos i + d)) = _
  simp only [cross_add_left, cross_add_right, smul_add, Finset.sum_add_distrib]
  rw [h1, h2, h3, add_zero, zero_add]

/-- **Kinetic energy** of a rigid motion about the centre of mass:
`T = M‖ċ‖²/2 + ⟪Ω, I Ω⟫/2`, with `Ω` the angular velocity in the body frame. -/
theorem kineticEnergy_eq (hB : B.IsCentered) {A : Space →L[ℝ] Space} (hA : IsRotation A)
    (v Ω : Space) :
    ∑ i, B.mass i / 2 * ‖v + A (cross Ω (B.pos i))‖ ^ 2
      = B.totalMass / 2 * ‖v‖ ^ 2 + ⟪Ω, B.inertia Ω⟫_ℝ / 2 := by
  have hcross : ∑ i, B.mass i * ⟪v, A (cross Ω (B.pos i))⟫_ℝ = 0 := by
    have : ∑ i, B.mass i * ⟪v, A (cross Ω (B.pos i))⟫_ℝ
        = ⟪v, A (cross Ω (∑ i, B.mass i • B.pos i))⟫_ℝ := by
      simp only [cross_sum_right, cross_smul_right, map_sum, map_smul, inner_sum,
        real_inner_smul_right]
    rw [this, hB, cross_zero_right, map_zero, inner_zero_right]
  have h : ∀ i, B.mass i / 2 * ‖v + A (cross Ω (B.pos i))‖ ^ 2
      = B.mass i * (‖v‖ ^ 2 / 2) + B.mass i * ⟪v, A (cross Ω (B.pos i))⟫_ℝ
        + B.mass i * ⟪cross Ω (B.pos i), cross Ω (B.pos i)⟫_ℝ / 2 := fun i => by
    rw [norm_add_sq_real, hA.norm_map, real_inner_self_eq_norm_sq]
    ring
  simp only [h, Finset.sum_add_distrib]
  rw [hcross, ← Finset.sum_mul, ← Finset.sum_div, ← inner_inertia, totalMass]
  ring

/-- The inertia tensor in space, `R I R⁻¹`, for a body turned by `R`. -/
noncomputable def spaceInertia (A : Space →L[ℝ] Space) : Space →L[ℝ] Space :=
  A ∘L B.inertia ∘L adjoint A

/-- In terms of the angular velocity `ω = R Ω` in space the rotational energy is `⟪ω, I ω⟫/2`. -/
theorem inner_spaceInertia {A : Space →L[ℝ] Space} (hA : IsRotation A) (Ω : Space) :
    ⟪A Ω, B.spaceInertia A (A Ω)⟫_ℝ = ⟪Ω, B.inertia Ω⟫_ℝ := by
  rw [spaceInertia, comp_apply, comp_apply, hA.adjoint_apply_apply, hA.inner_map]

/-- `∑ m X × (Ω × X) = I Ω`, turned into space. -/
theorem sum_cross_velocity {A : Space →L[ℝ] Space} (hA : IsRotation A) (Ω : Space) :
    ∑ i, B.mass i • cross (A (B.pos i)) (A (cross Ω (B.pos i))) = A (B.inertia Ω) := by
  simp only [inertia_apply, map_sum, map_smul, ← hA.map_cross]

/-- **Angular momentum** of a rigid motion about the centre of mass:
`∑ m x × ẋ = M c × ċ + R (I Ω) = M c × ċ + I_space ω`. -/
theorem angularMomentum_eq (hB : B.IsCentered) {A : Space →L[ℝ] Space} (hA : IsRotation A)
    (c v Ω : Space) :
    ∑ i, B.mass i • cross (c + A (B.pos i)) (v + A (cross Ω (B.pos i)))
      = B.totalMass • cross c v + B.spaceInertia A (A Ω) := by
  have h1 : ∑ i, B.mass i • cross c (A (cross Ω (B.pos i))) = 0 := by
    have : ∑ i, B.mass i • cross c (A (cross Ω (B.pos i)))
        = cross c (A (cross Ω (∑ i, B.mass i • B.pos i))) := by
      simp only [cross_sum_right, cross_smul_right, map_sum, map_smul]
    rw [this, hB, cross_zero_right, map_zero, cross_zero_right]
  have h2 : ∑ i, B.mass i • cross (A (B.pos i)) v = 0 := by
    have : ∑ i, B.mass i • cross (A (B.pos i)) v
        = cross (A (∑ i, B.mass i • B.pos i)) v := by
      simp only [map_sum, map_smul, cross_sum_left, cross_smul_left]
    rw [this, hB, map_zero, cross_zero_left]
  have h3 : ∑ i, B.mass i • cross c v = B.totalMass • cross c v := by
    rw [totalMass, Finset.sum_smul]
  simp only [cross_add_left, cross_add_right, smul_add, Finset.sum_add_distrib]
  rw [h1, h2, h3, B.sum_cross_velocity hA, spaceInertia, comp_apply, comp_apply,
    hA.adjoint_apply_apply, add_zero, zero_add]

end Body

end PhysicsMath.ClassicalMechanics.RigidBodies
