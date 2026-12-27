module

public import PhysicsMath.ClassicalMechanics.Hamiltonian.Basic
public import PhysicsMath.ClassicalMechanics.Lagrangian.StationaryAction

/-!
# The variational principle in phase space

The action `∫ (p(q̇) - H(t, q, p)) dt`, with `q` and `p` varied independently, is stationary if and
only if `(q, p)` solves Hamilton's equations. It is the action of the Lagrangian
`L((q, p), (v, w)) = p(v) - H(t, q, p)` on the configuration space `E × E*`, so the principle of
stationary action of `Lagrangian/Postulates.lean` applies to it: no new assumption is used. As
there, the variations are smooth and vanish at both end points; here both `q` and `p` are held
fixed there.

Holding `p` fixed at the end points is more than is needed, but it follows the convention of the
Lagrangian files and does not change the resulting equations.

## Physical assumptions
- The principle of stationary action, `IsStationary` (from `Lagrangian/Postulates.lean`).

## Not covered
Variations that fix only `q` at the end points, and boundary terms of generating functions.

## Main results
- `Hamiltonian.phaseLagrangian`
- `isStationary_phaseLagrangian_iff`: stationary `∫ (p q̇ - H) dt` ↔ Hamilton's equations

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §43
-/

@[expose] public section

open PhysicsMath.ClassicalMechanics.Lagrangian
open scoped ContDiff

namespace PhysicsMath.ClassicalMechanics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Lagrangian `p(q̇) - H(t, q, p)` on the configuration space `E × E*`. -/
noncomputable def Hamiltonian.phaseLagrangian (H : Hamiltonian E) :
    Lagrangian (E × StrongDual ℝ E) where
  toFun := fun t x v => x.2 v.1 - H.toFun t x.1 x.2
  domain := {z | (z.1, z.2.1) ∈ H.domain}
  isOpen_domain := H.isOpen_domain.preimage (continuous_fst.prodMk
    (continuous_fst.comp continuous_snd))
  contDiffOn :=
    (contDiff_snd.fst.snd.clm_apply contDiff_snd.snd.fst).contDiffOn.sub
      (H.contDiffOn.comp (contDiff_fst.prodMk contDiff_snd.fst).contDiffOn fun _ hz => hz)

namespace Hamiltonian

variable (H : Hamiltonian E)

/-- The momentum conjugate to `(q, p)` is `(p, 0)`. -/
theorem momentum_phaseLagrangian (t : ℝ) (x v : E × StrongDual ℝ E) :
    H.phaseLagrangian.momentum t x v = x.2.comp (.fst ℝ E (StrongDual ℝ E)) := by
  change fderiv ℝ (fun w : E × StrongDual ℝ E => x.2 w.1 - H.toFun t x.1 x.2) v = _
  exact ((x.2.comp (.fst ℝ E (StrongDual ℝ E))).hasFDerivAt.sub_const _).fderiv

/-- The force: `∂L/∂q = -∂H/∂q` and `∂L/∂p = q̇ - ∂H/∂p`. -/
theorem force_phaseLagrangian {t : ℝ} {x : E × StrongDual ℝ E} (h : (t, x) ∈ H.domain)
    (v y : E × StrongDual ℝ E) :
    H.phaseLagrangian.force t x v y
      = y.2 v.1 - H.positionDeriv t x.1 x.2 y.1 - H.momentumDeriv t x.1 x.2 y.2 := by
  set D := fderiv ℝ (fun z : ℝ × E × StrongDual ℝ E => H.toFun z.1 z.2.1 z.2.2) (t, x)
  have hH : HasFDerivAt (fun x : E × StrongDual ℝ E => H.toFun t x.1 x.2)
      (D.comp (.inr ℝ ℝ (E × StrongDual ℝ E))) x :=
    HasFDerivAt.comp (g := fun z : ℝ × E × StrongDual ℝ E => H.toFun z.1 z.2.1 z.2.2)
      (f := fun x : E × StrongDual ℝ E => (t, x)) x
      ((H.contDiffAt h).differentiableAt two_ne_zero).hasFDerivAt (hasFDerivAt_prodMk_right t x)
  have hp : HasFDerivAt (fun x : E × StrongDual ℝ E => x.2 v.1)
      ((ContinuousLinearMap.apply ℝ ℝ v.1).comp (.snd ℝ E (StrongDual ℝ E))) x :=
    ((ContinuousLinearMap.apply ℝ ℝ v.1).comp (.snd ℝ E (StrongDual ℝ E))).hasFDerivAt
  have hF : H.phaseLagrangian.force t x v
      = (ContinuousLinearMap.apply ℝ ℝ v.1).comp (.snd ℝ E (StrongDual ℝ E))
        - D.comp (.inr ℝ ℝ (E × StrongDual ℝ E)) := (hp.sub hH).fderiv
  rw [hF, H.positionDeriv_eq_fderiv_comp h, H.momentumDeriv_eq_fderiv_comp h]
  change y.2 v.1 - D (0, y.1, y.2) = y.2 v.1 - D (0, y.1, 0) - D (0, 0, y.2)
  rw [sub_sub, ← map_add, Prod.mk_add_mk, Prod.mk_add_mk, add_zero, add_zero, zero_add]

/-- The Euler–Lagrange equation of `p(q̇) - H` is Hamilton's equations. -/
theorem solvesEulerLagrange_phaseLagrangian_iff [FiniteDimensional ℝ E] (q : ℝ → E)
    (p : ℝ → StrongDual ℝ E) :
    SolvesEulerLagrange H.phaseLagrangian (fun t => (q t, p t)) ↔ SolvesHamilton H q p := by
  have hmom : (fun s => H.phaseLagrangian.momentum s (q s, p s)
        (deriv (fun t => (q t, p t)) s))
      = fun s => (p s).comp (.fst ℝ E (StrongDual ℝ E)) :=
    funext fun s => H.momentum_phaseLagrangian _ _ _
  have hcomp : ∀ (t : ℝ) (p' : StrongDual ℝ E), HasDerivAt p p' t →
      HasDerivAt (fun s => (p s).comp (.fst ℝ E (StrongDual ℝ E)))
        (p'.comp (.fst ℝ E (StrongDual ℝ E))) t := fun t p' hp => by
    have := hp.clm_comp (hasDerivAt_const t (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)))
    rwa [ContinuousLinearMap.comp_zero, add_zero] at this
  constructor
  · intro h
    have hq : Differentiable ℝ q := (h.contDiff.differentiable two_ne_zero).fst
    have hp : Differentiable ℝ p := (h.contDiff.differentiable two_ne_zero).snd
    have hmem : ∀ t, (t, q t, p t) ∈ H.domain := h.mem_domain
    have hv : ∀ t, deriv (fun t => (q t, p t)) t = (deriv q t, deriv p t) := fun t =>
      ((hq t).hasDerivAt.prodMk (hp t).hasDerivAt).deriv
    have heq : ∀ t (y : E × StrongDual ℝ E), deriv p t y.1
        = y.2 (deriv q t) - H.positionDeriv t (q t) (p t) y.1
          - H.momentumDeriv t (q t) (p t) y.2 := by
      intro t y
      have h1 := h.equation t
      rw [hmom] at h1
      have h2 := DFunLike.congr_fun (h1.unique (hcomp t _ (hp t).hasDerivAt)) y
      rw [H.force_phaseLagrangian (hmem t), hv] at h2
      exact h2.symm
    refine ⟨hmem, hq, fun t π => ?_, fun t => ?_⟩
    · have := heq t (0, π)
      simp only [map_zero, sub_zero] at this
      linarith
    · refine (hp t).hasDerivAt.congr_deriv (ContinuousLinearMap.ext fun η => ?_)
      have := heq t (η, 0)
      simpa using this
  · intro h
    have hx : ContDiff ℝ 2 fun t => (q t, p t) := h.contDiff_position.prodMk h.contDiff_momentum
    refine ⟨hx, h.mem_domain, fun t => ?_⟩
    have hp := h.hasDerivAt_momentum t
    rw [hmom]
    refine (hcomp t _ hp).congr_deriv (ContinuousLinearMap.ext fun y => ?_)
    have hv : deriv (fun t => (q t, p t)) t = (deriv q t, deriv p t) :=
      ((h.differentiable_position t).hasDerivAt.prodMk hp.differentiableAt.hasDerivAt).deriv
    rw [H.force_phaseLagrangian (h.mem_domain t), hv, h.velocity_eq]
    change -H.positionDeriv t (q t) (p t) y.1
      = y.2 (deriv q t) - H.positionDeriv t (q t) (p t) y.1 - y.2 (deriv q t)
    ring

/-- **The variational principle in phase space**: the action `∫ (p(q̇) - H) dt` is stationary at
`(q, p)` if and only if `(q, p)` solves Hamilton's equations. -/
theorem isStationary_phaseLagrangian_iff [FiniteDimensional ℝ E] (q : ℝ → E)
    (p : ℝ → StrongDual ℝ E) :
    IsStationary H.phaseLagrangian (fun t => (q t, p t)) ↔ SolvesHamilton H q p := by
  rw [isStationary_iff_solvesEulerLagrange, H.solvesEulerLagrange_phaseLagrangian_iff]

end Hamiltonian

end PhysicsMath.ClassicalMechanics
