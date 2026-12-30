module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import PhysicsMath.Mathematics.PartialDeriv
public import PhysicsMath.Mathematics.PeriodicBox

/-!
# Differentiation under the integral over a box

For a jointly continuous function with a jointly continuous derivative in the parameter, the
integral over the box of periods may be differentiated under the integral sign. Pure analysis; no
physical assumption is used.

## Main results
- `hasDerivAt_setIntegral_periodBox`
- `periodic_partialDeriv`: partial derivatives keep periods
-/

@[expose] public section

open MeasureTheory Set Metric Function

namespace PhysicsMath.Mathematics

variable {d : ℕ} {G : Fin d → ℝ}

/-- `d/ds ∫ F(s, y) dy = ∫ ∂ₛF(s, y) dy` over the box. -/
theorem hasDerivAt_setIntegral_periodBox {F F' : ℝ → (Fin d → ℝ) → ℝ}
    (hF : Continuous (uncurry F)) (hF' : Continuous (uncurry F'))
    (hd : ∀ s y, HasDerivAt (fun s => F s y) (F' s y) s) (t : ℝ) :
    HasDerivAt (fun s => ∫ y in periodBox G, F s y) (∫ y in periodBox G, F' t y) t := by
  have : IsFiniteMeasure (volume.restrict (periodBox G)) :=
    isFiniteMeasure_restrict.2 (volume_periodBox_lt_top G).ne
  have compact : IsCompact (closedBall t 1 ×ˢ closure (periodBox G)) :=
    (isCompact_closedBall t 1).prod (isBounded_periodBox G).isCompact_closure
  obtain ⟨C, hC⟩ := compact.exists_bound_of_continuousOn hF'.continuousOn
  have slice : ∀ {H : ℝ → (Fin d → ℝ) → ℝ}, Continuous (uncurry H) → ∀ s, Continuous (H s) :=
    fun h s => h.comp (continuous_const.prodMk continuous_id)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
    (ball_mem_nhds t one_pos)
    (.of_forall fun s => (slice hF s).aestronglyMeasurable)
    (integrableOn_periodBox (slice hF t)) (slice hF' t).aestronglyMeasurable ?_
    (integrable_const C) (ae_of_all _ fun y s _ => hd s y)).2
  refine (ae_restrict_mem (measurableSet_periodBox G)).mono fun y hy s hs => ?_
  exact hC (s, y) ⟨ball_subset_closedBall hs, subset_closure hy⟩

/-- A partial derivative of a periodic function has the same period. -/
theorem periodic_partialDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin d → ℝ) → E} {c : Fin d → ℝ} (h : Periodic f c) (i : Fin d) :
    Periodic (partialDeriv i f) c := by
  intro x
  have e : (fun y => f (y + c)) = f := funext h
  rw [partialDeriv, partialDeriv, ← fderiv_comp_add_right, e]

end PhysicsMath.Mathematics
