module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Uniqueness for continuously differentiable autonomous equations

Two global solutions of `y' = V (y)` with a continuously differentiable field `V` that agree at one
time agree at all times. No bound on the solutions or global Lipschitz constant is needed, since the
set of times at which they agree is open and closed. Pure analysis; no physical assumption is used.

## Main results
- `eq_of_hasDerivAt_contDiff`
- `eqOn_of_hasDerivAt_contDiffOn`: the same for a field on an open set and solutions on an open
  interval of times
- `eqOn_Ici_of_locallyLipschitz`: the same for solutions for `t ≥ 0` and a locally Lipschitz
  field
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace PhysicsMath.Mathematics

/-- Two solutions of `y' = V (y)` on the whole line, with `V` continuously differentiable, that
agree at one time are equal. -/
theorem eq_of_hasDerivAt_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E → E}
    (hV : ContDiff ℝ 1 V) {f g : ℝ → E} (hf : ∀ t, HasDerivAt f (V (f t)) t)
    (hg : ∀ t, HasDerivAt g (V (g t)) t) {t₀ : ℝ} (h : f t₀ = g t₀) : f = g := by
  have fc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have gc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have hopen : IsOpen {t | f t = g t} := isOpen_iff_mem_nhds.2 fun t (ht : f t = g t) => by
    obtain ⟨K, s, hs, hK⟩ := (hV.contDiffAt (x := f t)).exists_lipschitzOnWith
    exact ODE_solution_unique_of_eventually (v := fun _ => V) (s := fun _ => s) (K := K)
      (Eventually.of_forall fun _ => hK)
      ((fc.continuousAt.eventually_mem hs).mono fun u hu => ⟨hf u, hu⟩)
      ((gc.continuousAt.eventually_mem (ht ▸ hs)).mono fun u hu => ⟨hg u, hu⟩) ht
  have hall : {t | f t = g t} = univ := IsClopen.eq_univ ⟨isClosed_eq fc gc, hopen⟩ ⟨t₀, h⟩
  exact funext (eq_univ_iff_forall.1 hall)

/-- Two solutions of `y' = V (y)` for `t ≥ 0`, with `V` locally Lipschitz, that start at the same
value are equal for `t ≥ 0`. -/
theorem eqOn_Ici_of_locallyLipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} (hV : LocallyLipschitz V) {f g : ℝ → E}
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (V (f t)) (Ici 0) t)
    (hg : ∀ t, 0 ≤ t → HasDerivWithinAt g (V (g t)) (Ici 0) t) (h : f 0 = g 0) :
    EqOn f g (Ici 0) := by
  intro T (hT : 0 ≤ T)
  have fc : ContinuousOn f (Icc 0 T) := fun t ht =>
    (hf t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  have gc : ContinuousOn g (Icc 0 T) := fun t ht =>
    (hg t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  -- both solutions stay in a compact set, where the field has a Lipschitz constant
  obtain ⟨L, hL⟩ := hV.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_Icc.image_of_continuousOn fc).union (isCompact_Icc.image_of_continuousOn gc))
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => V)
    (s := fun _ => f '' Icc 0 T ∪ g '' Icc 0 T) (fun _ _ => hL) fc
    (fun t ht => (hf t ht.1).mono (Ici_subset_Ici.2 ht.1))
    (fun t ht => Or.inl (mem_image_of_mem f (Ico_subset_Icc_self ht))) gc
    (fun t ht => (hg t ht.1).mono (Ici_subset_Ici.2 ht.1))
    (fun t ht => Or.inr (mem_image_of_mem g (Ico_subset_Icc_self ht))) h ⟨hT, le_rfl⟩

/-- Two solutions of `y' = f(y)` with a `C¹` vector field `f` on an open set, during an open
interval of times, that agree at one time agree at all times of the interval. -/
theorem eqOn_of_hasDerivAt_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → F}
    {U : Set F} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {y z : ℝ → F} {s : Set ℝ}
    (hs : IsOpen s) (hs' : IsPreconnected s)
    (hy : ∀ t ∈ s, y t ∈ U ∧ HasDerivAt y (f (y t)) t)
    (hz : ∀ t ∈ s, z t ∈ U ∧ HasDerivAt z (f (z t)) t) {t₀ : ℝ} (h₀ : t₀ ∈ s)
    (h : y t₀ = z t₀) : EqOn y z s := by
  have local_unique : ∀ t ∈ s, y t = z t → y =ᶠ[𝓝 t] z := by
    intro t ht heq
    obtain ⟨K, V, hV, hK⟩ := (hf.contDiffAt (hU.mem_nhds (hy t ht).1)).exists_lipschitzOnWith
    have hmem : ∀ w : ℝ → F, (∀ r ∈ s, w r ∈ U ∧ HasDerivAt w (f (w r)) r) → w t = y t →
        ∀ᶠ r in 𝓝 t, HasDerivAt w (f (w r)) r ∧ w r ∈ V := by
      intro w hw hwt
      have hcont : ContinuousAt w t := (hw t ht).2.continuousAt
      filter_upwards [hs.mem_nhds ht, hcont.preimage_mem_nhds (hwt ▸ hV)] with r hr hr'
      exact ⟨(hw r hr).2, hr'⟩
    exact ODE_solution_unique_of_eventually (v := fun _ => f) (s := fun _ => V) (K := K)
      (Eventually.of_forall fun _ => hK) (hmem y hy rfl) (hmem z hz heq.symm) heq
  have hsub : s ⊆ {t | y =ᶠ[𝓝 t] z} := by
    refine hs'.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds
      ⟨t₀, h₀, local_unique t₀ h₀ h⟩ ?_
    rintro t ⟨htc, ht⟩
    refine local_unique t ht ?_
    have : (𝓝[{t | y =ᶠ[𝓝 t] z}] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 htc
    refine tendsto_nhds_unique_of_eventuallyEq
      ((hy t ht).2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hz t ht).2.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {t | y =ᶠ[𝓝 t] z}))) ?_
    exact eventually_nhdsWithin_of_forall fun r hr => hr.self_of_nhds
  exact fun t ht => (hsub ht).self_of_nhds

end PhysicsMath.Mathematics
