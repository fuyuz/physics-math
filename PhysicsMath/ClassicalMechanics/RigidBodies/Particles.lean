module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Dual
public import PhysicsMath.ClassicalMechanics.Lagrangian.Basic
public import PhysicsMath.ClassicalMechanics.RigidBodies.Inertia

/-!
# The Lagrangian of the particles of a body and rigid paths

The particles of a body, considered without the constraint of rigidity, have the Lagrangian
`L = ∑ i, m i ‖v i‖²/2 - U(x)` on the configuration space `ι → Space`. A **rigid path** is one of
the form `x i (t) = c(t) + R(t) (X i)`.

## Physical assumptions
None here; the law of motion is in `RigidBodies/Postulates.lean`. The Lagrangian is an input:
kinetic minus potential energy, with a potential `U` of class `C²` on an open set `D` of configurations.

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §31–§34
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.ClassicalMechanics.RigidBodies

open Kepler

variable {ι : Type*} [Fintype ι]

/-- The Lagrangian `∑ i, m i ‖v i‖²/2 - U(x)` of the particles of the body `B` in the potential
energy `U`, defined for configurations in the open set `D`. -/
noncomputable def particleLagrangian (B : Body ι) (U : (ι → Space) → ℝ) (D : Set (ι → Space))
    (hD : IsOpen D) (hU : ContDiffOn ℝ 2 U D) : Lagrangian (ι → Space) where
  toFun := fun _ x v => ∑ i, B.mass i / 2 * ‖v i‖ ^ 2 - U x
  domain := {p | p.2.1 ∈ D}
  isOpen_domain := hD.preimage (continuous_fst.comp continuous_snd)
  contDiffOn :=
    (ContDiff.sum fun i _ => contDiff_const.mul
        ((contDiff_pi.1 contDiff_snd.snd i).norm_sq ℝ)).contDiffOn.sub
      (hU.comp contDiff_snd.fst.contDiffOn fun _ hp => hp)

/-- The force `F i = -∇_i U` on the particle `i` in the configuration `x`. -/
noncomputable def particleForce [DecidableEq ι] (U : (ι → Space) → ℝ) (x : ι → Space) (i : ι) :
    Space :=
  (InnerProductSpace.toDual ℝ Space).symm
    (-(fderiv ℝ U x ∘L ContinuousLinearMap.single ℝ (fun _ : ι => Space) i))

/-- The work of the forces in a displacement `ξ` is `-dU(ξ)`. -/
theorem sum_inner_particleForce [DecidableEq ι] (U : (ι → Space) → ℝ) (x ξ : ι → Space) :
    ∑ i, ⟪particleForce U x i, ξ i⟫_ℝ = -(fderiv ℝ U x ξ) := by
  have h : ∀ i, ⟪particleForce U x i, ξ i⟫_ℝ = -(fderiv ℝ U x (Pi.single i (ξ i))) := fun i => by
    rw [particleForce, InnerProductSpace.toDual_symm_apply]
    rfl
  simp only [h]
  rw [Finset.sum_neg_distrib, ← map_sum, Finset.univ_sum_single]

variable {B : Body ι} {U : (ι → Space) → ℝ} {D : Set (ι → Space)} {hD : IsOpen D}
  {hU : ContDiffOn ℝ 2 U D}

/-- The momentum of the particles: `p(w) = ∑ i, m i ⟪v i, w i⟫`. -/
theorem momentum_particle (t : ℝ) (x v w : ι → Space) :
    (particleLagrangian B U D hD hU).momentum t x v w = ∑ i, B.mass i * ⟪v i, w i⟫_ℝ := by
  have h : HasFDerivAt (fun v : ι → Space => ∑ i, B.mass i / 2 * ‖v i‖ ^ 2 - U x)
      (∑ i, (B.mass i / 2) • (2 • (innerSL ℝ (v i)).comp (ContinuousLinearMap.proj i))) v :=
    (HasFDerivAt.fun_sum fun i _ =>
      ((hasFDerivAt_apply i v).norm_sq).const_mul (B.mass i / 2)).sub_const (U x)
  change fderiv ℝ (fun v : ι → Space => ∑ i, B.mass i / 2 * ‖v i‖ ^ 2 - U x) v w = _
  rw [h.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change B.mass i / 2 * (2 • ⟪v i, w i⟫_ℝ) = _
  rw [nsmul_eq_mul]
  push_cast
  ring

/-- The force of the Lagrangian of the particles. -/
theorem force_particle [DecidableEq ι] (t : ℝ) (x v w : ι → Space) :
    (particleLagrangian B U D hD hU).force t x v w = ∑ i, ⟪particleForce U x i, w i⟫_ℝ := by
  rw [sum_inner_particleForce]
  change fderiv ℝ (fun x => ∑ i, B.mass i / 2 * ‖v i‖ ^ 2 - U x) x w = _
  rw [fderiv_const_sub]
  rfl

/-- The configuration `x i = c + R (X i)` of the rigid motion `(c, R)` at the time `t`. -/
def rigidPath (B : Body ι) (c : ℝ → Space) (R : ℝ → Space →L[ℝ] Space) (t : ℝ) : ι → Space :=
  fun i => c t + R t (B.pos i)

end PhysicsMath.ClassicalMechanics.RigidBodies
