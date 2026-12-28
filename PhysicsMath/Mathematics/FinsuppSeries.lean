module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import PhysicsMath.Mathematics.PiSeries

/-!
# Series over finitely supported functions

The analogue of `hasSum_pi_prod` for an index set that may be infinite.

## Main results
- `hasSum_finsupp_prod`: `∑_{n : κ →₀ α} ∏ₖ fₖ (nₖ) = ∏'ₖ ∑'ₐ fₖ a` for nonnegative `fₖ` with
  `fₖ 0 = 1` and `∑ₖ (∑ₐ fₖ a - 1) < ∞`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

variable {κ α : Type*} [AddCommMonoid α] {f : κ → α → ℝ}

/-- The series over the functions supported in a finite set `s` is a finite product. -/
private theorem hasSum_finsupp_prod_subset (h0 : ∀ k a, 0 ≤ f k a) (h1 : ∀ k, f k 0 = 1)
    (hf : ∀ k, Summable (f k)) (s : Finset κ) :
    HasSum (fun n : {n : κ →₀ α // ↑n.support ⊆ (s : Set κ)} => (n : κ →₀ α).prod f)
      (∏ k ∈ s, ∑' a, f k a) := by
  classical
  let e : {n : κ →₀ α // ↑n.support ⊆ (s : Set κ)} ≃ (↥(s : Set κ) → α) :=
    (Finsupp.restrictSupportEquiv (s : Set κ) α).trans Finsupp.equivFunOnFinite
  have h := hasSum_pi_prod (f := fun k : (s : Set κ) => f k) (fun k => hf _) (fun k => h0 _)
  have hprod : ∏ k : (s : Set κ), ∑' a, f k a = ∏ k ∈ s, ∑' a, f k a :=
    Finset.prod_coe_sort s fun k => ∑' a, f k a
  rw [hprod] at h
  refine (e.hasSum_iff.mpr h).congr_fun fun n => ?_
  have hn : (n : κ →₀ α).support ⊆ s := Finset.coe_subset.mp n.2
  rw [Function.comp_apply, Finsupp.prod_of_support_subset _ hn f fun k _ => h1 k]
  exact (Finset.prod_coe_sort s fun k => f k ((n : κ →₀ α) k)).symm

/-- **The series over all finitely supported functions** of a product of nonnegative terms, one for
each index, factorizes into an infinite product. -/
theorem hasSum_finsupp_prod (h0 : ∀ k a, 0 ≤ f k a) (h1 : ∀ k, f k 0 = 1)
    (hf : ∀ k, Summable (f k)) (hs : Summable fun k => ∑' a, f k a - 1) :
    HasSum (fun n : κ →₀ α => n.prod f) (∏' k, ∑' a, f k a) := by
  classical
  have hF : ∀ k, 1 ≤ ∑' a, f k a := fun k =>
    (h1 k).symm.le.trans ((hf k).le_tsum 0 fun a _ => h0 k a)
  have hm : Multipliable fun k => ∑' a, f k a := by
    refine (Real.multipliable_one_add_of_summable hs).congr fun k => ?_
    ring
  have hsub := hasSum_finsupp_prod_subset h0 h1 hf
  have hnn : ∀ n : κ →₀ α, 0 ≤ n.prod f := fun n => Finset.prod_nonneg fun k _ => h0 _ _
  have hle : ∀ t : Finset (κ →₀ α), ∑ n ∈ t, n.prod f ≤ ∏' k, ∑' a, f k a := by
    intro t
    set s : Finset κ := t.biUnion Finsupp.support with hsdef
    have ht : ∀ n ∈ t, ↑n.support ⊆ (s : Set κ) := fun n hn =>
      Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem Finsupp.support hn)
    have h := sum_le_hasSum (t.subtype fun n => ↑n.support ⊆ (s : Set κ))
      (fun n _ => hnn _) (hsub s)
    rw [Finset.sum_subtype_of_mem (fun n => n.prod f) ht] at h
    exact h.trans (hm.prod_le_tprod_of_nonneg (fun k _ => zero_le_one.trans (hF k)) fun k _ => hF k)
  have hsum : Summable fun n : κ →₀ α => n.prod f := summable_of_sum_le hnn hle
  have heq : ∑' n : κ →₀ α, n.prod f = ∏' k, ∑' a, f k a := by
    refine le_antisymm (Real.tsum_le_of_sum_le hnn hle)
      (le_of_tendsto' hm.hasProd fun s => ?_)
    exact hasSum_le_inj (Subtype.val : {n : κ →₀ α // ↑n.support ⊆ (s : Set κ)} → κ →₀ α)
      Subtype.val_injective (fun n _ => hnn n) (fun _ => le_rfl) (hsub s) hsum.hasSum
  exact heq ▸ hsum.hasSum

end PhysicsMath.Mathematics
