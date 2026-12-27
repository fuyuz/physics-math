module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import PhysicsMath.ContinuumMechanics.Foundations.Basic

/-!
# Fields along curves, and steady fields

Facts of calculus that the theorems about ideal fluids use. No physical assumption is used.

## Main definitions
- `IsSteady f`: the field `f` does not depend on the time

## Main results
- `fderiv_apply_eq_sum`: the derivative in a direction is a sum of partial derivatives
- `hasDerivAt_along`: the chain rule for a field along a curve in space, at a moving time
- `IsSteady.partialDeriv_zero`: `∂_t f = 0` for a steady field

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §2, §5
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics

namespace PhysicsMath.FluidDynamics.Ideal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of `f` in the direction `w` is `∑ κ, w_κ ∂_κ f`. -/
theorem fderiv_apply_eq_sum {d : ℕ} (f : (Fin d → ℝ) → E) (x w : Fin d → ℝ) :
    fderiv ℝ f x w = ∑ κ, w κ • partialDeriv κ f x := by
  conv_lhs => rw [← Finset.univ_sum_single w]
  rw [map_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  have h : (Pi.single κ (w κ) : Fin d → ℝ) = w κ • Pi.single κ 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [h, map_smul, partialDeriv]

/-- A curve of events: if the time and the position have derivatives `τ'` and `w`, the event has
the derivative `(τ', w)`. -/
theorem hasDerivAt_event {τ : ℝ → ℝ} {γ : ℝ → Fin 3 → ℝ} {τ' s : ℝ} {w : Fin 3 → ℝ}
    (hτ : HasDerivAt τ τ' s) (hγ : HasDerivAt γ w s) :
    HasDerivAt (fun r => event (τ r) (γ r)) (event τ' w) s := by
  refine hasDerivAt_pi.2 fun κ => ?_
  refine Fin.cases ?_ (fun i => ?_) κ
  · simpa using hτ
  · simpa using hasDerivAt_pi.1 hγ i

/-- **Chain rule** for a field along a curve of events. -/
theorem hasDerivAt_along {f : ScalarField} {τ : ℝ → ℝ} {γ : ℝ → Fin 3 → ℝ} {τ' s : ℝ}
    {w : Fin 3 → ℝ} (hf : DifferentiableAt ℝ f (event (τ s) (γ s))) (hτ : HasDerivAt τ τ' s)
    (hγ : HasDerivAt γ w s) :
    HasDerivAt (fun r => f (event (τ r) (γ r)))
      (τ' * partialDeriv 0 f (event (τ s) (γ s))
        + ∑ i, w i * partialDeriv i.succ f (event (τ s) (γ s))) s := by
  have h := hf.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_event hτ hγ)
  rw [fderiv_apply_eq_sum, Fin.sum_univ_succ] at h
  exact h

/-- A field is **steady** if it does not depend on the time. -/
def IsSteady {α : Type*} (f : Event → α) : Prop :=
  ∀ (t t' : ℝ) (x : Fin 3 → ℝ), f (event t x) = f (event t' x)

/-- The time derivative of a steady field is zero. -/
theorem IsSteady.partialDeriv_zero {f : Event → E} (h : IsSteady f) (x : Event) :
    partialDeriv 0 f x = 0 := by
  by_cases hf : DifferentiableAt ℝ f x
  swap
  · simp [partialDeriv, fderiv_zero_of_not_differentiableAt hf]
  have hx : event (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
  have hc : HasDerivAt (fun r => event r (Fin.tail x)) (event 1 0) (x 0) :=
    hasDerivAt_event (hasDerivAt_id _) (hasDerivAt_const _ _)
  have he : event 1 0 = (Pi.single 0 1 : Event) := by
    funext κ
    refine Fin.cases ?_ (fun i => ?_) κ <;> simp
  rw [he] at hc
  have h1 := (hx.symm ▸ hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f x)
    (event (x 0) (Fin.tail x))).comp_hasDerivAt (x 0) hc
  have h2 : HasDerivAt (fun r => f (event r (Fin.tail x))) 0 (x 0) := by
    have : (fun r => f (event r (Fin.tail x))) = fun _ => f x :=
      funext fun r => (h r (x 0) _).trans (congrArg f hx)
    rw [this]
    exact hasDerivAt_const _ _
  exact h1.unique h2

end PhysicsMath.FluidDynamics.Ideal
