module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import PhysicsMath.ClassicalMechanics.Lagrangian.Basic

/-!
# The derivative of a Lagrangian along a curve

The chain rule `d/dr L(τ, y, w) = ∂L/∂t τ' + (∂L/∂x) y' + (∂L/∂v) w'`, where `∂L/∂x` is the
generalized force and `∂L/∂v` the generalized momentum. This is pure calculus, with no physical
assumptions.

## Main results
- `Lagrangian.hasDerivAt_toFun_comp`

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §6
-/

@[expose] public section

namespace PhysicsMath.ClassicalMechanics.Lagrangian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The explicit time derivative `∂L/∂t` at `(t, x, v)`. -/
noncomputable def timeDerivative (L : Lagrangian E) (t : ℝ) (x v : E) : ℝ :=
  deriv (fun s => L.toFun s x v) t

/-- The chain rule for `L` along a curve `r ↦ (τ r, y r, w r)`, at a point of the domain. -/
theorem hasDerivAt_toFun_comp (L : Lagrangian E) {τ : ℝ → ℝ} {y w : ℝ → E} {τ' s : ℝ} {y' w' : E}
    (hτ : HasDerivAt τ τ' s) (hy : HasDerivAt y y' s) (hw : HasDerivAt w w' s)
    (hmem : (τ s, y s, w s) ∈ L.domain) :
    HasDerivAt (fun r => L.toFun (τ r) (y r) (w r))
      (L.timeDerivative (τ s) (y s) (w s) * τ' + L.force (τ s) (y s) (w s) y'
        + L.momentum (τ s) (y s) (w s) w') s := by
  set G : ℝ × E × E → ℝ := fun p => L.toFun p.1 p.2.1 p.2.2 with hG_def
  set p : ℝ × E × E := (τ s, y s, w s) with hp
  have hG : HasFDerivAt G (fderiv ℝ G p) p :=
    ((L.contDiffAt hmem).differentiableAt two_ne_zero).hasFDerivAt
  have htime : L.timeDerivative (τ s) (y s) (w s) = fderiv ℝ G p (1, 0, 0) := by
    have h : HasDerivAt (fun a => L.toFun a (y s) (w s)) (fderiv ℝ G p (1, 0, 0)) (τ s) :=
      HasFDerivAt.comp_hasDerivAt (f := fun a : ℝ => (a, y s, w s)) (τ s) hG
        ((hasDerivAt_id (τ s)).prodMk (hasDerivAt_const (τ s) (y s, w s)))
    exact h.deriv
  have hforce : L.force (τ s) (y s) (w s) y' = fderiv ℝ G p (0, y', 0) := by
    have h : HasFDerivAt (fun z => L.toFun (τ s) z (w s))
        ((fderiv ℝ G p).comp (.prod 0 (.prod (.id ℝ E) 0))) (y s) :=
      HasFDerivAt.comp (g := G) (f := fun z : E => (τ s, z, w s)) (y s) hG
        ((hasFDerivAt_const (τ s) (y s)).prodMk
          ((hasFDerivAt_id (y s)).prodMk (hasFDerivAt_const (w s) (y s))))
    rw [force, h.fderiv]
    rfl
  have hmomentum : L.momentum (τ s) (y s) (w s) w' = fderiv ℝ G p (0, 0, w') := by
    have h : HasFDerivAt (fun z => L.toFun (τ s) (y s) z)
        ((fderiv ℝ G p).comp (.prod 0 (.prod 0 (.id ℝ E)))) (w s) :=
      HasFDerivAt.comp (g := G) (f := fun z : E => (τ s, y s, z)) (w s) hG
        ((hasFDerivAt_const (τ s) (w s)).prodMk
          ((hasFDerivAt_const (y s) (w s)).prodMk (hasFDerivAt_id (w s))))
    rw [momentum, h.fderiv]
    rfl
  have h := hG.comp_hasDerivAt s (hτ.prodMk (hy.prodMk hw))
  have hsplit : ((τ', y', w') : ℝ × E × E)
      = τ' • (1, 0, 0) + (0, y', 0) + (0, 0, w') := by
    simp
  rw [hsplit, map_add, map_add, map_smul, smul_eq_mul, mul_comm, ← htime, ← hforce,
    ← hmomentum] at h
  exact h

end PhysicsMath.ClassicalMechanics.Lagrangian
