module

public import PhysicsMath.Mathematics.SphericalWave

/-!
# Fields that depend on the first two coordinates only

Pure analysis; no physical assumption is used.

## Main results
- `partialDeriv_plane`
-/

@[expose] public section

open Filter

namespace PhysicsMath.Mathematics

/-- The partial derivatives of the field `y ↦ f (y 0) (y 1)` of two coordinates. -/
theorem partialDeriv_plane {f : ℝ → ℝ → ℝ} {y : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ ↿f (y 0, y 1)) (μ : Fin 4) :
    partialDeriv μ (fun z : Fin 4 → ℝ => f (z 0) (z 1)) y
      = if μ = 0 then deriv (fun τ => f τ (y 1)) (y 0)
        else if μ = 1 then deriv (f (y 0)) (y 1) else 0 := by
  have hd : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => f (z 0) (z 1)) y :=
    DifferentiableAt.comp (g := ↿f) (f := fun z : Fin 4 → ℝ => (z 0, z 1)) y hf
      ((differentiableAt_pi.1 differentiableAt_fun_id 0).prodMk
        (differentiableAt_pi.1 differentiableAt_fun_id 1))
  refine partialDeriv_eq_of_hasDerivAt hd ?_
  split_ifs with h0 h1
  · subst h0
    have h := (hf.comp (y 0) (f := fun τ => (τ, y 1))
      (differentiableAt_id.prodMk (differentiableAt_const _))).hasDerivAt
    rw [← add_zero (y 0)] at h
    have h2 := h.comp_const_add (y 0) 0
    rw [add_zero] at h2
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
    simp [Function.HasUncurry.uncurry]
  · subst h1
    have h := (hf.comp (y 1) (f := fun x => (y 0, x))
      ((differentiableAt_const _).prodMk differentiableAt_id)).hasDerivAt
    rw [← add_zero (y 1)] at h
    have h2 := h.comp_const_add (y 1) 0
    rw [add_zero] at h2
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
    simp [Function.HasUncurry.uncurry]
  · refine (hasDerivAt_const (0 : ℝ) (f (y 0) (y 1))).congr_of_eventuallyEq
      (Eventually.of_forall fun τ => ?_)
    simp [Pi.single_eq_of_ne (Ne.symm h0), Pi.single_eq_of_ne (Ne.symm h1)]

end PhysicsMath.Mathematics
