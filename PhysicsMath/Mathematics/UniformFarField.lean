module

public import PhysicsMath.Mathematics.PartialDeriv
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Fields that are uniform far away

A field that takes one value outside a ball has derivatives that vanish there, and hence of
compact support. Pure analysis; no physical assumption is used.

## Main results
- `partialDeriv_eq_zero_of_forall_le_norm`
- `hasCompactSupport_of_forall_lt_norm`
-/

@[expose] public section

open Metric Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- The derivatives of a field vanish outside a ball outside of which the field is uniform. -/
theorem partialDeriv_eq_zero_of_forall_le_norm {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : (Fin d → ℝ) → E} {c : E} {R : ℝ} (hR : ∀ x, R ≤ ‖x‖ → f x = c)
    {x : Fin d → ℝ} (hx : R < ‖x‖) (i : Fin d) : partialDeriv i f x = 0 := by
  have e : f =ᶠ[𝓝 x] fun _ => c := by
    filter_upwards [continuous_norm.continuousAt.eventually_const_lt hx] with y hy using hR y hy.le
  rw [partialDeriv, e.fderiv_eq]
  simp

/-- A function that vanishes outside a ball has compact support. -/
theorem hasCompactSupport_of_forall_lt_norm {X E : Type*} [SeminormedAddCommGroup X]
    [ProperSpace X] [Zero E] {f : X → E} {R : ℝ} (hf : ∀ x, R < ‖x‖ → f x = 0) :
    HasCompactSupport f := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : X) R) fun x hx => hf x ?_
  rwa [mem_closedBall_zero_iff, not_le] at hx

end PhysicsMath.Mathematics
