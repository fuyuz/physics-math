module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import PhysicsMath.ClassicalMechanics.Lagrangian.Symmetry.ChainRule
public import PhysicsMath.ClassicalMechanics.Lagrangian.Symmetry.Noether

/-!
# From finite to infinitesimal symmetries

If `L` is invariant under a family of finite transformations of positions and velocities, then
the generator of the family is a strict infinitesimal symmetry (`K = 0`).

## Assumptions
- `L` is exactly invariant under the finite transformations.

## Main results
- `Lagrangian.isInfinitesimalSymmetry_translation`: translations
- `Lagrangian.isInfinitesimalSymmetry_of_linear_family`: families of linear maps through the
  identity, in particular linear one-parameter groups
- `Lagrangian.isInfinitesimalSymmetry_exp`: the groups `s ↦ exp (s A)`

## References
- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, §20
-/

@[expose] public section

open Function NormedSpace

namespace PhysicsMath.ClassicalMechanics.Lagrangian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : Lagrangian E}

/-- If `L` is invariant under all translations along `e`, then the constant vector field `e` is
an infinitesimal symmetry. -/
theorem isInfinitesimalSymmetry_translation {e : E}
    (hinv : ∀ (s t : ℝ) (x v : E), L.toFun t (x + s • e) v = L.toFun t x v) :
    IsInfinitesimalSymmetry L (fun _ => e) 0 where
  differentiable := differentiable_const e
  differentiable_boundary := differentiable_const (0 : ℝ)
  invariance t x v := by
    have hK : uncurry (0 : ℝ → E → ℝ) = fun _ => 0 := rfl
    have hy : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    have h := L.hasDerivAt_toFun_comp (hasDerivAt_const 0 t) hy (hasDerivAt_const 0 v)
    have h0 := (hasDerivAt_const (0 : ℝ) (L.toFun t x v)).congr_of_eventuallyEq
      (.of_forall fun s => hinv s t x v)
    simpa [hK] using h.unique h0

/-- If `L` is invariant under a family `Φ s` of linear maps with `Φ 0 = 1` and derivative `A` at
`s = 0`, then the linear vector field `A` is an infinitesimal symmetry. -/
theorem isInfinitesimalSymmetry_of_linear_family {Φ : ℝ → E →L[ℝ] E} {A : E →L[ℝ] E}
    (hΦ0 : Φ 0 = 1) (hΦ : HasDerivAt Φ A 0)
    (hinv : ∀ (s t : ℝ) (x v : E), L.toFun t (Φ s x) (Φ s v) = L.toFun t x v) :
    IsInfinitesimalSymmetry L A 0 where
  differentiable := A.differentiable
  differentiable_boundary := differentiable_const (0 : ℝ)
  invariance t x v := by
    have hK : uncurry (0 : ℝ → E → ℝ) = fun _ => 0 := rfl
    have happly (u : E) : HasDerivAt (fun s => Φ s u) (A u) 0 := by
      simpa using hΦ.clm_apply (hasDerivAt_const 0 u)
    have h := L.hasDerivAt_toFun_comp (hasDerivAt_const 0 t) (happly x) (happly v)
    have h0 := (hasDerivAt_const (0 : ℝ) (L.toFun t x v)).congr_of_eventuallyEq
      (.of_forall fun s => hinv s t x v)
    simpa [hK, hΦ0] using h.unique h0

/-- If `L` is invariant under the one-parameter group `s ↦ exp (s A)`, then the linear vector
field `A` is an infinitesimal symmetry. -/
theorem isInfinitesimalSymmetry_exp [CompleteSpace E] {A : E →L[ℝ] E}
    (hinv : ∀ (s t : ℝ) (x v : E),
      L.toFun t (exp (s • A) x) (exp (s • A) v) = L.toFun t x v) :
    IsInfinitesimalSymmetry L A 0 :=
  isInfinitesimalSymmetry_of_linear_family (Φ := fun s : ℝ => exp (s • A)) (by simp)
    (by simpa using hasDerivAt_exp_smul_const A (0 : ℝ)) hinv

end PhysicsMath.ClassicalMechanics.Lagrangian
