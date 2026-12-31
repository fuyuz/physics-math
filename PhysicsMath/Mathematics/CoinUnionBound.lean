module

public import PhysicsMath.Mathematics.CoinEvents

/-!
# Union bounds for independent coins

For independent coins, the probability that all coins of a set `T` come up heads is `∏_{i ∈ T} p i`,
and with it the probability of at least `k` heads in a set `c` is at most the sum of this over the
`k`-element subsets of `c`. Pure mathematics; no physical assumption is used.

## Main results
- `sum_coinWeight_superset`
- `sum_coinWeight_le_of_exists_subset`: the union bound
- `sum_coinWeight_card_inter_le`: at least `k` of the `n` coins of `c` show heads with probability
  at most `C(n, k) p^k`
-/

@[expose] public section

open Finset

namespace PhysicsMath.Mathematics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **All coins of `T` show heads** with the probability `∏_{i ∈ T} p i`. -/
theorem sum_coinWeight_superset {R : Type*} [CommRing R] (p : ι → R) (T : Finset ι) :
    ∑ S with T ⊆ S, coinWeight p S = ∏ i ∈ T, p i := by
  have h := Fintype.prod_add (fun i => p i) fun i => if i ∈ T then 0 else 1 - p i
  have hl : ∏ i, (p i + if i ∈ T then 0 else 1 - p i) = ∏ i ∈ T, p i := by
    rw [← prod_subset (subset_univ T) fun i _ hi => by rw [ite_eq_right hi, add_sub_cancel]]
    exact prod_congr rfl fun i hi => by rw [ite_eq_left hi, add_zero]
  rw [← hl, h, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  split_ifs with hS
  · refine congrArg _ (prod_congr rfl fun i hi => ?_)
    rw [ite_eq_right fun hT => mem_compl.1 hi (hS hT)]
  · obtain ⟨i, hiT, hiS⟩ := not_subset.1 hS
    have h0 : (if i ∈ T then (0 : R) else 1 - p i) = 0 := ite_eq_left hiT
    rw [prod_eq_zero (mem_compl.2 hiS) h0, mul_zero]

/-- **The union bound**: an event that implies that all coins of one of the sets `T ∈ 𝒯` show heads
has at most the probability `∑_{T ∈ 𝒯} ∏_{i ∈ T} p i`. -/
theorem sum_coinWeight_le_of_exists_subset {p : ι → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (A : Finset ι → Prop) [DecidablePred A] (𝒯 : Finset (Finset ι))
    (hA : ∀ S, A S → ∃ T ∈ 𝒯, T ⊆ S) :
    ∑ S with A S, coinWeight p S ≤ ∑ T ∈ 𝒯, ∏ i ∈ T, p i := by
  simp only [← sum_coinWeight_superset p, sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun S _ => ?_
  have hnn : ∀ T ∈ 𝒯, 0 ≤ if T ⊆ S then coinWeight p S else 0 := fun T _ => by
    split_ifs
    exacts [coinWeight_nonneg h0 h1 S, le_rfl]
  split_ifs with h
  · obtain ⟨T, hT, hTS⟩ := hA S h
    exact le_of_eq_of_le (ite_eq_left hTS).symm (single_le_sum hnn hT)
  · exact sum_nonneg hnn

/-- **At least `k` heads among the coins of `c`**, all with the probability `p`, have at most the
probability `C(|c|, k) p^k`. -/
theorem sum_coinWeight_card_inter_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (c : Finset ι) (k : ℕ) :
    ∑ S with k ≤ #(c ∩ S), coinWeight (fun _ => p) S ≤ (#c).choose k * p ^ k := by
  refine (sum_coinWeight_le_of_exists_subset (fun _ => h0) (fun _ => h1) _ (c.powersetCard k)
    fun S hS => ?_).trans (le_of_eq ?_)
  · obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq hS
    exact ⟨T, mem_powersetCard.2 ⟨hT.trans inter_subset_left, hcard⟩, hT.trans inter_subset_right⟩
  · rw [sum_congr rfl fun T hT => by rw [prod_const, (mem_powersetCard.1 hT).2], sum_const,
      card_powersetCard, nsmul_eq_mul]

end PhysicsMath.Mathematics
