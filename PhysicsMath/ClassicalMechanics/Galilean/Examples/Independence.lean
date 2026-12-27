module

public import PhysicsMath.ClassicalMechanics.Galilean.FreeParticle

/-!
# Consistency and independence of the free-particle postulates

The postulates of `Galilean/Postulates.lean` can be satisfied, and none of the three follows from
the other two. Each counterexample satisfies two of them and violates the third:

| Lagrangian | homogeneity | isotropy | Galilean relativity |
|---|---|---|---|
| `‖v‖²/2` | yes | yes | yes |
| `t` | no | yes | yes |
| `a‖v‖² + ⟪w, v⟫`, `w ≠ 0` | yes | no | yes |
| `‖v‖⁴`, `E` nontrivial | yes | yes | no |

The term `⟪w, v⟫` is itself the total time derivative of `⟪w, x⟫`, so it does not change the
equations of motion. Isotropy is a condition on the Lagrangian itself, not only on the equations
of motion.

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §3, §4
-/

@[expose] public section

open Function
open scoped InnerProductSpace

namespace PhysicsMath.ClassicalMechanics.Galilean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The postulates are consistent: the unit-mass kinetic energy `‖v‖²/2` satisfies them. -/
example : IsFreeParticle fun (_ : ℝ) (_ : E) (v : E) => ‖v‖ ^ 2 / 2 :=
  (isFreeParticle_iff _).2 ⟨1 / 2, 0, fun _ _ _ => by ring⟩

/-- **Homogeneity is independent**: the Lagrangian `L = t` is isotropic and Galilean invariant,
but depends on time. -/
theorem independent_homogeneous :
    let L : ℝ → E → E → ℝ := fun t _ _ => t
    IsIsotropic L ∧ IsGalileanInvariant L ∧ ¬IsHomogeneous L := by
  refine ⟨fun _ _ _ _ => rfl, fun _ => ⟨0, differentiable_const 0, fun _ _ _ => ?_⟩,
    fun h => zero_ne_one (h 0 1 0 0 0)⟩
  rw [show uncurry (0 : ℝ → E → ℝ) = fun _ => 0 from rfl, fderiv_fun_const]
  simp

/-- **Isotropy is independent**: `a‖v‖² + ⟪w, v⟫` with `w ≠ 0` is homogeneous and Galilean
invariant, but prefers the direction `w`. -/
theorem independent_isotropic (a : ℝ) {w : E} (hw : w ≠ 0) :
    let L : ℝ → E → E → ℝ := fun _ _ v => a * ‖v‖ ^ 2 + ⟪w, v⟫_ℝ
    IsHomogeneous L ∧ IsGalileanInvariant L ∧ ¬IsIsotropic L := by
  refine ⟨fun _ _ _ _ _ => rfl, fun u => ?_, fun h => ?_⟩
  · -- `K = 2a⟪u, x⟫ + ⟪w, u⟫ t + a‖u‖² t`
    refine ⟨fun t x => boostBoundary a u t x + ⟪w, u⟫_ℝ * t,
      (differentiable_boostBoundary a u).add (differentiable_fst.const_mul _), fun t x v => ?_⟩
    have hK : HasFDerivAt (uncurry fun t x => boostBoundary a u t x + ⟪w, u⟫_ℝ * t)
        (fderiv ℝ (uncurry (boostBoundary a u)) (t, x)
          + ⟪w, u⟫_ℝ • ContinuousLinearMap.fst ℝ ℝ E) (t, x) :=
      (differentiable_boostBoundary a u (t, x)).hasFDerivAt.add
        ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := E)).const_mul _)
    rw [hK.fderiv, add_apply, ← boost_sub_eq_fderiv a 0]
    simp only [smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul,
      inner_add_right]
    ring
  · have h' := h (LinearIsometryEquiv.neg ℝ) 0 0 w
    simp only [LinearIsometryEquiv.coe_neg, norm_neg, inner_neg_right] at h'
    have : ⟪w, w⟫_ℝ = 0 := by linarith
    exact hw (inner_self_eq_zero.1 this)

/-- **Galilean relativity is independent**: in a nontrivial space, `‖v‖⁴` is homogeneous and
isotropic, but not Galilean invariant. -/
theorem independent_galilean [Nontrivial E] :
    let L : ℝ → E → E → ℝ := fun _ _ v => ‖v‖ ^ 4
    IsHomogeneous L ∧ IsIsotropic L ∧ ¬IsGalileanInvariant L := by
  intro L
  have hhom : IsHomogeneous L := fun _ _ _ _ _ => rfl
  have hiso : IsIsotropic L := fun R _ _ v => by simp only [L, R.norm_map]
  refine ⟨hhom, hiso, fun hgal => ?_⟩
  obtain ⟨a, b, h⟩ := IsFreeParticle.exists_eq_norm_sq ⟨hhom, hiso, hgal⟩
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have h0 := h 0 0 0
  have h1 := h 0 0 e
  have h2 := h 0 0 ((2 : ℝ) • e)
  simp only [L, norm_zero, norm_smul, Real.norm_ofNat, he] at h0 h1 h2
  norm_num at h0 h1 h2
  linarith

end PhysicsMath.ClassicalMechanics.Galilean
