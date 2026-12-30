module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Falling factorials and powers

For numbers `n` of order `V`, the product `n (n - 1) ⋯ (n - a + 1) / V^a` differs from
`(n / V)^a` by a term of order `1 / V`. The same holds for products over several variables.

## Main results
- `abs_prod_sub_prod_le_pow_mul_sum`: two products of bounded factors differ by at most the sum
  of the differences of the factors, times a power of the bound
- `abs_prod_descFactorial_div_sub_prod_pow_le`
-/

@[expose] public section

open Finset

namespace PhysicsMath.Mathematics

/-- Products of factors in `[0, B]`, `B ≥ 1`, differ by at most `B^{#s}` times the sum of the
differences of the factors. -/
theorem abs_prod_sub_prod_le_pow_mul_sum {α : Type*} (s : Finset α) {f g : α → ℝ} {B : ℝ}
    (hB : 1 ≤ B) (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ B) (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ B) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ B ^ s.card * ∑ i ∈ s, |f i - g i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hB0 : (0 : ℝ) ≤ B := zero_le_one.trans hB
    have hfs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ B := fun i hi => hf i (mem_insert_of_mem hi)
    have hgs : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ B := fun i hi => hg i (mem_insert_of_mem hi)
    have hfa := hf a (mem_insert_self _ _)
    have hPg : |∏ i ∈ s, g i| ≤ B ^ s.card := by
      rw [abs_of_nonneg (prod_nonneg fun i hi => (hgs i hi).1), ← prod_const]
      exact prod_le_prod₀ (fun i hi => (hgs i hi).1) fun i hi => (hgs i hi).2
    have hsum : 0 ≤ ∑ i ∈ s, |f i - g i| := sum_nonneg fun _ _ => abs_nonneg _
    have hsplit : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i
        = f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f a - g a) * ∏ i ∈ s, g i := by ring
    rw [prod_insert ha, prod_insert ha, sum_insert ha, card_insert_of_notMem ha, hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hfa.1]
    have h1 := mul_le_mul hfa.2 (ih hfs hgs) (abs_nonneg _) hB0
    have h2 : |f a - g a| * |∏ i ∈ s, g i| ≤ |f a - g a| * B ^ (s.card + 1) :=
      mul_le_mul_of_nonneg_left (hPg.trans (pow_le_pow_right₀ hB (Nat.le_succ _)))
        (abs_nonneg _)
    refine (add_le_add h1 h2).trans_eq ?_
    ring

/-- **Falling factorials are powers up to `O(1/V)`**, also for several variables: if
`n s / V ≤ B`, then `∏ (n s)_{a s} / V^{a s}` differs from `∏ (n s / V)^{a s}` by at most
`B^A A² / V`, where `A = ∑ a s`. -/
theorem abs_prod_descFactorial_div_sub_prod_pow_le {σ : Type*} [Fintype σ] (n a : σ → ℕ)
    {V B : ℝ} (hV : 0 < V) (hB : 1 ≤ B) (hn : ∀ s, (n s : ℝ) / V ≤ B) :
    |(∏ s, ((n s).descFactorial (a s) : ℝ) / V ^ a s) - ∏ s, ((n s : ℝ) / V) ^ a s|
      ≤ B ^ (∑ s, a s) * ((∑ s, a s : ℕ) : ℝ) ^ 2 / V := by
  set I : Finset (Σ _ : σ, ℕ) := univ.sigma fun s => range (a s) with hI
  have h1 : ∏ s, ((n s).descFactorial (a s) : ℝ) / V ^ a s
      = ∏ i ∈ I, ((n i.1 - i.2 : ℕ) : ℝ) / V := by
    rw [hI, prod_sigma]
    refine prod_congr rfl fun s _ => ?_
    rw [prod_div_distrib, prod_const, card_range, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have h2 : ∏ s, ((n s : ℝ) / V) ^ a s = ∏ i ∈ I, (n i.1 : ℝ) / V := by
    rw [hI, prod_sigma]
    refine prod_congr rfl fun s _ => ?_
    exact ((prod_const _).trans (congrArg _ (card_range _))).symm
  have hcard : I.card = ∑ s, a s := by
    rw [hI, card_sigma]
    exact sum_congr rfl fun s _ => card_range _
  have hdiff : ∀ i ∈ I, |((n i.1 - i.2 : ℕ) : ℝ) / V - (n i.1 : ℝ) / V|
      ≤ ((∑ s, a s : ℕ) : ℝ) / V := by
    intro i hi
    rw [hI, mem_sigma, mem_range] at hi
    have hia : i.2 ≤ ∑ s, a s :=
      hi.2.le.trans (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i.1))
    have hle : ((n i.1 - i.2 : ℕ) : ℝ) ≤ n i.1 := by exact_mod_cast Nat.sub_le _ _
    have hge : (n i.1 : ℝ) ≤ ((n i.1 - i.2 : ℕ) : ℝ) + (∑ s, a s : ℕ) := by
      exact_mod_cast (by omega : n i.1 ≤ n i.1 - i.2 + ∑ s, a s)
    rw [← sub_div, abs_div, abs_of_pos hV, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
    exact div_le_div_of_nonneg_right (by linarith) hV.le
  have hB0 : (0 : ℝ) ≤ B := zero_le_one.trans hB
  rw [h1, h2]
  refine (abs_prod_sub_prod_le_pow_mul_sum I hB (fun i _ => ?_) fun i _ => ?_).trans ?_
  · refine ⟨div_nonneg (Nat.cast_nonneg _) hV.le, le_trans ?_ (hn i.1)⟩
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) hV.le
  · exact ⟨div_nonneg (Nat.cast_nonneg _) hV.le, hn i.1⟩
  · rw [hcard, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ((sum_le_sum hdiff).trans_eq ?_) (pow_nonneg hB0 _)
    rw [sum_const, hcard, nsmul_eq_mul]
    ring

end PhysicsMath.Mathematics
