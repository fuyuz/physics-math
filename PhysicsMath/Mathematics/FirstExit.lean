module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The first time at which a bound fails

If a continuous function starts above `a`, and is above `a` at every time up to which it has not
been below `a`, then it stays above `a`.

## Main results
- `forall_lt_of_forall_le_imp`
-/

@[expose] public section

open Set

namespace PhysicsMath.Mathematics

/-- A continuous function that starts above `a` stays above `a`, if `a ≤ φ` on `[0, t]` implies
`a < φ t`. -/
theorem forall_lt_of_forall_le_imp {φ : ℝ → ℝ} {a τ : ℝ} (hc : ContinuousOn φ (Icc 0 τ))
    (h0 : a < φ 0) (h : ∀ t ∈ Icc 0 τ, (∀ s ∈ Icc 0 t, a ≤ φ s) → a < φ t) :
    ∀ t ∈ Icc 0 τ, a < φ t := by
  intro t₀ ht₀
  by_contra hcon
  rw [not_lt] at hcon
  have hS : IsCompact (Icc 0 τ ∩ φ ⁻¹' Iic a) :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      inter_subset_left
  obtain ⟨t, ⟨ht, hta⟩, hmin⟩ := hS.exists_isLeast ⟨t₀, ht₀, hcon⟩
  refine (h t ht fun s hs => ?_).not_ge hta
  by_contra hs'
  rw [not_le] at hs'
  have hsτ : s ∈ Icc 0 τ := ⟨hs.1, hs.2.trans ht.2⟩
  have e : s = t := le_antisymm hs.2 (hmin ⟨hsτ, hs'.le⟩)
  -- the first time is reached from above
  have h1 : a ∈ Icc (φ t) (φ 0) := ⟨hta, h0.le⟩
  obtain ⟨r, hr, hra⟩ := intermediate_value_Icc' ht.1 (hc.mono (Icc_subset_Icc le_rfl ht.2)) h1
  have hrτ : r ∈ Icc 0 τ := ⟨hr.1, hr.2.trans ht.2⟩
  have htr : t ≤ r := hmin ⟨hrτ, hra.le⟩
  rw [e] at hs'
  rw [le_antisymm hr.2 htr] at hra
  exact hs'.ne hra

end PhysicsMath.Mathematics
