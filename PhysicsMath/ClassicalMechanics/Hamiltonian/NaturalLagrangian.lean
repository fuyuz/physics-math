module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import PhysicsMath.ClassicalMechanics.Hamiltonian.Legendre
public import PhysicsMath.ClassicalMechanics.Lagrangian.NaturalLagrangian

/-!
# The Hamiltonian of natural Lagrangians is `H = T + V`

Two forms of `L = T - V` are treated.

- A particle of mass `m` in an inner product space, `L = m‖v‖²/2 - V(q)` (the Lagrangian
  `Lagrangian.natural`). Its momentum `p = m⟪v, ·⟫` is inverted by `v = R p / m`, where `R` is the
  Riesz representative, and `H = ‖p‖²/2m + V(q)`.
- Several degrees of freedom with a constant mass matrix, `L = ½ M(v, v) - V(q)`, where
  `M : E → E*` is symmetric and invertible. This covers any number of particles with different
  positive masses. Then `v = M⁻¹ p` and `H = ½ p(M⁻¹ p) + V(q)`.

## Physical assumptions
- The principle of stationary action, `IsStationary` (from `Lagrangian/Postulates.lean`), for the
  equivalence with Hamilton's equations.

## Not covered
Mass matrices that depend on the position, as in generalized coordinates, and velocity-dependent
potentials such as that of a magnetic field.

## Main results
- `Lagrangian.naturalInverseMomentum`, `hamiltonian_natural`: `H = ‖p‖²/2m + V`
- `Lagrangian.massLagrangian`, `Lagrangian.massInverseMomentum`, `hamiltonian_mass`:
  `H = ½ p(M⁻¹ p) + V`

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §40
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.ClassicalMechanics.Lagrangian

open Newtonian

section Natural

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Riesz representative `R p` of a covector: `p w = ⟪R p, w⟫`. -/
noncomputable def rieszInverse : StrongDual ℝ E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun p => (InnerProductSpace.toDual ℝ E).symm p
      map_add' := fun p r => map_add _ p r
      map_smul' := fun c p => by simp }
    1 fun p => by simp

@[simp]
theorem inner_rieszInverse (p : StrongDual ℝ E) (w : E) : ⟪rieszInverse p, w⟫_ℝ = p w :=
  InnerProductSpace.toDual_symm_apply

@[simp]
theorem rieszInverse_innerSL (v : E) : rieszInverse (innerSL ℝ v) = v :=
  ext_inner_right ℝ fun w => by rw [inner_rieszInverse, innerSL_apply_apply]

@[simp]
theorem innerSL_rieszInverse (p : StrongDual ℝ E) : innerSL ℝ (rieszInverse p) = p := by
  ext w
  rw [innerSL_apply_apply, inner_rieszInverse]

theorem norm_rieszInverse (p : StrongDual ℝ E) : ‖rieszInverse p‖ = ‖p‖ :=
  (InnerProductSpace.toDual ℝ E).symm.norm_map p

variable (S : ConservativeSystem E) (hV : ContDiffOn ℝ 2 S.potential S.domain)

/-- The momentum map of the natural Lagrangian is inverted by `v = R p / m`. -/
noncomputable def naturalInverseMomentum : (natural S hV).InverseMomentum where
  velocity := fun _ _ p => S.mass⁻¹ • rieszInverse p
  domain := {z | z.2.1 ∈ S.domain}
  isOpen_domain := S.isOpen_domain.preimage (continuous_fst.comp continuous_snd)
  momentum_mem := fun _ _ _ h => h
  velocity_mem := fun _ _ _ h => h
  velocity_momentum := fun t q v _ => by
    rw [momentum_natural, map_smul, rieszInverse_innerSL, smul_smul,
      inv_mul_cancel₀ S.mass_pos.ne', one_smul]
  momentum_velocity := fun t q p _ => by
    rw [momentum_natural, map_smul, innerSL_rieszInverse, smul_smul,
      mul_inv_cancel₀ S.mass_pos.ne', one_smul]
  contDiffOn := ((rieszInverse.contDiff.comp contDiff_snd.snd).const_smul _).contDiffOn

/-- **`H = T + V`**: the Hamiltonian of a particle in a potential is `‖p‖²/2m + V(q)`. -/
theorem hamiltonian_natural (t : ℝ) (q : E) (p : StrongDual ℝ E) :
    (naturalInverseMomentum S hV).hamiltonian.toFun t q p
      = ‖p‖ ^ 2 / (2 * S.mass) + S.potential q := by
  have hm := S.mass_pos.ne'
  change p (S.mass⁻¹ • rieszInverse p)
    - (S.mass / 2 * ‖S.mass⁻¹ • rieszInverse p‖ ^ 2 - S.potential q) = _
  have hp : p (rieszInverse p) = ‖p‖ ^ 2 := by
    rw [← inner_rieszInverse, real_inner_self_eq_norm_sq, norm_rieszInverse]
  rw [map_smul, smul_eq_mul, hp, norm_smul, mul_pow, norm_rieszInverse, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

end Natural

section MassMatrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `L = ½ M(v, v) - V(q)`: kinetic energy with a constant symmetric mass matrix `M`, minus a
potential energy `V` that is `C²` on the open set `U`. -/
noncomputable def massLagrangian (M : E →L[ℝ] StrongDual ℝ E) (V : E → ℝ) (U : Set E)
    (hU : IsOpen U) (hV : ContDiffOn ℝ 2 V U) : Lagrangian E where
  toFun := fun _ q v => M v v / 2 - V q
  domain := {p | p.2.1 ∈ U}
  isOpen_domain := hU.preimage (continuous_fst.comp continuous_snd)
  contDiffOn :=
    (((M.contDiff.comp contDiff_snd.snd).clm_apply contDiff_snd.snd).div_const 2).contDiffOn.sub
      (hV.comp contDiff_snd.fst.contDiffOn fun _ hp => hp)

variable {V : E → ℝ} {U : Set E} {hU : IsOpen U} {hV : ContDiffOn ℝ 2 V U}

/-- The momentum of `L = ½ M(v, v) - V(q)` is `p = M v`. -/
theorem momentum_massLagrangian {M : E →L[ℝ] StrongDual ℝ E} (hM : ∀ v w, M v w = M w v)
    (t : ℝ) (q v : E) : (massLagrangian M V U hU hV).momentum t q v = M v := by
  have h := ((M.hasFDerivAt (x := v)).clm_apply (hasFDerivAt_id v)).mul_const (2 : ℝ)⁻¹
  change fderiv ℝ (fun w => M w w / 2 - V q) v = _
  rw [fderiv_sub_const]
  simp only [div_eq_mul_inv]
  refine h.fderiv.trans (ContinuousLinearMap.ext fun w => ?_)
  simp [hM w v]
  ring

/-- The force of `L = ½ M(v, v) - V(q)` is `-dV`. -/
theorem force_massLagrangian (M : E →L[ℝ] StrongDual ℝ E) (t : ℝ) (q v : E) :
    (massLagrangian M V U hU hV).force t q v = -fderiv ℝ V q := by
  change fderiv ℝ (fun y => M v v / 2 - V y) q = _
  rw [fderiv_const_sub]

/-- The momentum map `p = M v` of an invertible mass matrix is inverted by `v = M⁻¹ p`. -/
noncomputable def massInverseMomentum (M : E ≃L[ℝ] StrongDual ℝ E) (hM : ∀ v w, M v w = M w v) :
    (massLagrangian (M : E →L[ℝ] StrongDual ℝ E) V U hU hV).InverseMomentum where
  velocity := fun _ _ p => M.symm p
  domain := {z | z.2.1 ∈ U}
  isOpen_domain := hU.preimage (continuous_fst.comp continuous_snd)
  momentum_mem := fun _ _ _ h => h
  velocity_mem := fun _ _ _ h => h
  velocity_momentum := fun t q v _ => by
    rw [momentum_massLagrangian (M := (M : E →L[ℝ] StrongDual ℝ E)) hM]
    exact M.symm_apply_apply v
  momentum_velocity := fun t q p _ => by
    rw [momentum_massLagrangian (M := (M : E →L[ℝ] StrongDual ℝ E)) hM]
    exact M.apply_symm_apply p
  contDiffOn := (M.symm.contDiff.comp contDiff_snd.snd).contDiffOn

/-- **`H = T + V`** for a mass matrix: `H = ½ p(M⁻¹ p) + V(q)`. -/
theorem hamiltonian_mass (M : E ≃L[ℝ] StrongDual ℝ E) (hM : ∀ v w, M v w = M w v) (t : ℝ)
    (q : E) (p : StrongDual ℝ E) :
    (massInverseMomentum (hU := hU) (hV := hV) M hM).hamiltonian.toFun t q p
      = p (M.symm p) / 2 + V q := by
  change p (M.symm p) - (M (M.symm p) (M.symm p) / 2 - V q) = _
  rw [M.apply_symm_apply]
  ring

end MassMatrix

end PhysicsMath.ClassicalMechanics.Lagrangian
