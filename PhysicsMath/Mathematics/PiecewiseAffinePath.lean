module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Order.LeftRight
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Paths that are affine on both sides of every time

A path that moves on a straight line for a while after every time, and for a while before every
time, is continuous. Pure mathematics; no physical assumption is used.

## Main results
- `continuousOn_of_affine_sides`
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- A path that is affine for a while after and before every time in `[0, T]`, with the value
`x t` at the time `t`, is continuous on `[0, T]`. -/
theorem continuousOn_of_affine_sides {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {x : ℝ → E} (hafter : ∀ t ∈ Ico 0 T, ∃ w, ∀ᶠ s in 𝓝[≥] t, x s = x t + (s - t) • w)
    (hbefore : ∀ t ∈ Ioc 0 T, ∃ w, ∀ᶠ s in 𝓝[<] t, x s = x t + (s - t) • w) :
    ContinuousOn x (Icc 0 T) := by
  intro t ht
  have key : ∀ (w : E) (l : Filter ℝ), l ≤ 𝓝 t → (∀ᶠ s in l, x s = x t + (s - t) • w) →
      Tendsto x l (𝓝 (x t)) := by
    intro w l hl h
    have hc : Tendsto (fun s => x t + (s - t) • w) (𝓝 t) (𝓝 (x t + (t - t) • w)) :=
      Continuous.tendsto (by fun_prop) t
    rw [sub_self, zero_smul, add_zero] at hc
    exact (hc.mono_left hl).congr' (h.mono fun s hs => hs.symm)
  have hR : ContinuousWithinAt x (Icc t T) t := by
    rcases ht.2.eq_or_lt with h | h
    · rw [← h, Icc_self]
      exact continuousWithinAt_singleton
    · obtain ⟨w, hw⟩ := hafter t ⟨ht.1, h⟩
      have h1 : ContinuousWithinAt x (Ici t) t := key w _ nhdsWithin_le_nhds hw
      exact h1.mono Icc_subset_Ici_self
  have hL : ContinuousWithinAt x (Icc 0 t) t := by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, Icc_self]
      exact continuousWithinAt_singleton
    · obtain ⟨w, hw⟩ := hbefore t ⟨h, ht.2⟩
      exact (continuousWithinAt_Iio_iff_Iic.mp (key w _ nhdsWithin_le_nhds hw)).mono
        Icc_subset_Iic_self
  rw [← Icc_union_Icc_eq_Icc ht.1 ht.2]
  exact hL.union hR

end PhysicsMath.Mathematics
