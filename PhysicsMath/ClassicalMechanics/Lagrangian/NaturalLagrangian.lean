module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import PhysicsMath.ClassicalMechanics.Lagrangian.EulerLagrange
public import PhysicsMath.ClassicalMechanics.Newtonian.ConservativeSystem

/-!
# The natural Lagrangian `L = T - V`

The Lagrangian `L = m‖v‖²/2 - V(x)` of a particle in a conservative force field, and the form that
its Euler–Lagrange equation takes. No physical assumption is used: this file relates two
equations.

The potential is assumed to be twice continuously differentiable on its domain, because a
`Lagrangian` is `C²` by definition, while a `ConservativeSystem` only asks for a differentiable
potential. The domain of the Lagrangian consists of the states whose position is in the domain of
the potential; time and velocity are not restricted.

## Main results
- `solvesEulerLagrange_natural_iff`: the Euler–Lagrange equation of `L = T - V` is `m x'' = F(x)`

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §5
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.ClassicalMechanics.Lagrangian

open Newtonian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **natural Lagrangian** `L = m‖v‖²/2 - V(x)` of the system `S`: kinetic energy minus
potential energy. -/
noncomputable def natural (S : ConservativeSystem E) (hV : ContDiffOn ℝ 2 S.potential S.domain) :
    Lagrangian E where
  toFun := fun _ x v => S.mass / 2 * ‖v‖ ^ 2 - S.potential x
  domain := {p | p.2.1 ∈ S.domain}
  isOpen_domain := S.isOpen_domain.preimage (continuous_fst.comp continuous_snd)
  contDiffOn :=
    (contDiff_const.mul (contDiff_snd.snd.norm_sq ℝ)).contDiffOn.sub
      (hV.comp contDiff_snd.fst.contDiffOn fun _ hp => hp)

variable (S : ConservativeSystem E) (hV : ContDiffOn ℝ 2 S.potential S.domain)

/-- The momentum of the natural Lagrangian is `m v`, seen as a covector. -/
theorem momentum_natural (t : ℝ) (x v : E) :
    (natural S hV).momentum t x v = S.mass • innerSL ℝ v := by
  have h := (((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul (S.mass / 2)).sub_const
    (S.potential x)).fderiv
  change fderiv ℝ (fun w => S.mass / 2 * ‖w‖ ^ 2 - S.potential x) v = _
  rw [h, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero]

variable [CompleteSpace E]

/-- The force of the natural Lagrangian is `F(x) = -∇V(x)`, seen as a covector. -/
theorem force_natural (t : ℝ) (x v : E) :
    (natural S hV).force t x v = innerSL ℝ (S.force x) := by
  change fderiv ℝ (fun y => S.mass / 2 * ‖v‖ ^ 2 - S.potential y) x = _
  rw [fderiv_const_sub]
  ext w
  simp [ConservativeSystem.force, gradient]

/-- The Euler–Lagrange equation of the natural Lagrangian is Newton's equation `m x'' = F(x)`. -/
theorem solvesEulerLagrange_natural_iff (x : ℝ → E) :
    SolvesEulerLagrange (natural S hV) x ↔
      ContDiff ℝ 2 x ∧ (∀ t, x t ∈ S.domain) ∧ ∀ t, S.mass • deriv (deriv x) t = S.force (x t) := by
  have hmom : ContDiff ℝ 2 x → ∀ t, HasDerivAt
      (fun s => (natural S hV).momentum s (x s) (deriv x s))
      (innerSL ℝ (S.mass • deriv (deriv x) t)) t := by
    intro hx t
    have hv : ContDiff ℝ 1 (deriv x) := hx.deriv'
    have h := ((innerSL ℝ (E := E)).hasFDerivAt.comp_hasDerivAt t
      ((hv.differentiable one_ne_zero) t).hasDerivAt).const_smul S.mass
    simp only [momentum_natural]
    rw [map_smul]
    exact h
  constructor
  · intro h
    refine ⟨h.contDiff, h.mem_domain, fun t => ?_⟩
    have heq := (hmom h.contDiff t).unique (h.equation t)
    rw [force_natural] at heq
    refine ext_inner_right ℝ fun w => ?_
    simpa only [innerSL_apply_apply] using DFunLike.congr_fun heq w
  · rintro ⟨hx, hmem, h⟩
    refine ⟨hx, hmem, fun t => ?_⟩
    rw [force_natural, ← h t]
    exact hmom hx t

end PhysicsMath.ClassicalMechanics.Lagrangian
