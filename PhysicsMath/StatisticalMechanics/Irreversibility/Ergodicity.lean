module

public import Mathlib.Dynamics.Ergodic.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import PhysicsMath.Mathematics.PointwiseErgodic

/-!
# Time averages and averages over states

For an ergodic motion that preserves a probability measure, the average over time of a function
of the state is, for almost every initial state, its average over the states: **the fraction of
time spent in a set is the measure of the set**. Ergodic means that no measurable function other
than the constants is conserved; a conserved quantity that is not constant excludes it.

## Physical assumptions
A state evolves by a map `T`, applied once in each unit of time (discrete time), which preserves
a probability measure. That `T` is ergodic is a property to be proved for a model; it is not a
law of physics.

## Main definitions
- `timeFraction`: the fraction of the first `n` times at which the state is in a set

## Main results
- `tendsto_timeFraction`: the fraction of time spent in a set is its measure
- `ergodic_iff_forall_invariant_ae_const`: ergodic means that conserved quantities are constant
- `not_ergodic_of_conserved`

The pointwise ergodic theorem itself is `Ergodic.ae_tendsto_birkhoffAverage`
(`Mathematics/PointwiseErgodic.lean`).

## References
- G. D. Birkhoff, *Proof of the ergodic theorem*, Proc. Natl. Acad. Sci. **17**, 656 (1931)
- J. v. Neumann, *Proof of the quasi-ergodic hypothesis*, Proc. Natl. Acad. Sci. **18**, 70 (1932)
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.Irreversibility

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {T : α → α}

/-- The fraction of the times `0, …, n - 1` at which the state that starts at `x` is in `A`. -/
noncomputable def timeFraction (T : α → α) (A : Set α) (n : ℕ) (x : α) : ℝ :=
  birkhoffAverage ℝ T (A.indicator 1) n x

/-- **The fraction of time spent in a set is its measure**, for almost every initial state. -/
theorem tendsto_timeFraction [IsProbabilityMeasure μ] (hT : Ergodic T μ) {A : Set α}
    (hA : MeasurableSet A) :
    ∀ᵐ x ∂μ, Tendsto (fun n => timeFraction T A n x) atTop (𝓝 (μ.real A)) := by
  have h := hT.ae_tendsto_birkhoffAverage (f := A.indicator 1)
    ((integrable_const (1 : ℝ)).indicator hA)
  rwa [integral_indicator_one hA] at h

/-- **A motion is ergodic exactly if every conserved quantity is constant** (almost everywhere).
A conserved quantity is a measurable function with `g ∘ T = g`. -/
theorem ergodic_iff_forall_invariant_ae_const (hT : MeasurePreserving T μ μ) :
    Ergodic T μ ↔ ∀ g : α → ℝ, Measurable g → g ∘ T = g → ∃ c, g =ᵐ[μ] fun _ => c := by
  refine ⟨fun h g hg hinv => h.toPreErgodic.ae_eq_const_of_ae_eq_comp hg hinv,
    fun h => Ergodic.of_preimage_eq hT fun s hs hinv => ?_⟩
  obtain ⟨c, hc⟩ := h (s.indicator 1) (measurable_one.indicator hs) (by
    funext x
    conv_rhs => rw [← hinv]
    rfl)
  refine eventuallyEmptyOrUniv_iff'.2 ?_
  by_cases hc1 : c = 1
  · refine Or.inr (ae_eq_univ.2 (measure_mono_null (fun x hx => ?_) (ae_iff.1 hc)))
    rw [mem_ofPred_eq, indicator_of_notMem hx, hc1]
    exact zero_ne_one
  · refine Or.inl (ae_eq_empty.2 (measure_mono_null (fun x hx => ?_) (ae_iff.1 hc)))
    rw [mem_ofPred_eq, indicator_of_mem hx]
    exact Ne.symm hc1

/-- **A conserved quantity that is not constant excludes ergodicity.** -/
theorem not_ergodic_of_conserved {g : α → ℝ} (hg : Measurable g) (hinv : g ∘ T = g)
    (hne : ¬∃ c, g =ᵐ[μ] fun _ => c) : ¬Ergodic T μ := fun h =>
  hne (h.toPreErgodic.ae_eq_const_of_ae_eq_comp hg hinv)

end PhysicsMath.StatisticalMechanics.Irreversibility
