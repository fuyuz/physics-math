module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Monoid

/-!
# Stiemke's lemma

For a subspace `W` of `ℝ^β`, with `β` finite: either `W` contains a nonzero vector with no negative
component, or there is a vector with only positive components that is orthogonal to `W`, and not
both. Pure mathematics; no physical assumption is used.

## Main results
- `stiemke`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

variable {β : Type*} [Fintype β]

/-- **Stiemke's lemma**: the only vector of the subspace `W` without negative components is zero
exactly if some vector with positive components is orthogonal to `W`. -/
theorem stiemke (W : Submodule ℝ (β → ℝ)) :
    (∀ w ∈ W, 0 ≤ w → w = 0) ↔ ∃ f : β → ℝ, (∀ b, 0 < f b) ∧ ∀ w ∈ W, ∑ b, f b * w b = 0 := by
  classical
  constructor
  · intro h
    set S : Set (β → ℝ) := convexHull ℝ (Set.range fun b => Pi.single b 1) with hS
    have hsub : S ⊆ {x | 0 ≤ x ∧ ∑ b, x b = 1} := by
      refine convexHull_min ?_ fun x hx y hy a b ha hb hab => ⟨?_, ?_⟩
      · rintro _ ⟨b, rfl⟩
        exact ⟨Pi.single_nonneg.2 zero_le_one, by simp⟩
      · exact add_nonneg (smul_nonneg ha hx.1) (smul_nonneg hb hy.1)
      · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, hy.2, hab]
    have disj : Disjoint (W : Set (β → ℝ)) S := by
      rw [Set.disjoint_left]
      intro w hw hs
      have h0 := h w hw (hsub hs).1
      have h1 := (hsub hs).2
      simp [h0] at h1
    obtain ⟨φ, u, v, hu, huv, hv⟩ := geometric_hahn_banach_closed_compact W.convex
      W.isClosed_of_finiteDimensional
      (convex_convexHull ℝ (Set.range fun b : β => (Pi.single b 1 : β → ℝ)))
      ((Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)) disj
    have hu0 : 0 < u := by simpa using hu 0 W.zero_mem
    have hW : ∀ w ∈ W, φ w = 0 := by
      intro w hw
      by_contra hne
      have h1 := hu ((u / φ w) • w) (W.smul_mem _ hw)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h1
      exact lt_irrefl _ h1
    refine ⟨fun b => φ (Pi.single b 1), fun b => ?_, fun w hw => ?_⟩
    · exact hu0.trans (huv.trans (hv _ (subset_convexHull ℝ _ ⟨b, rfl⟩)))
    · rw [← hW w hw]
      conv_rhs => rw [pi_eq_sum_univ' w, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
  · rintro ⟨f, hf, h⟩ w hw h0
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
      mul_nonneg (hf b).le (h0 b)).1 (h w hw)
    exact funext fun b => (mul_eq_zero.1 (h1 b (Finset.mem_univ b))).resolve_left (hf b).ne'

end PhysicsMath.Mathematics
