module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic

/-!
# Sums of independent coin tosses

For numbers `p i`, one for each of finitely many coins, `coinWeight p S` is the probability that
exactly the coins in `S` come up heads, if the coin `i` does so with probability `p i`
independently of the others, and `coinDistribution p n` is the probability of `n` heads. Pure
mathematics; no physical assumption is used.

## Main results
- `sum_coinWeight_mul_prod`: `∑_S w(S) ∏_{i ∈ S} z i = ∏ i, (1 - p i + p i * z i)`
- `sum_coinDistribution_mul_pow`: the generating function `∏ i, (1 - p i + p i * z)`
- `sum_coinDistribution_mul_natCast`, `sum_coinDistribution_mul_sub_sq`: mean `∑ p i` and
  variance `∑ p i (1 - p i)`
- `eq_coinDistribution_of_forall_sum_mul_pow`: the generating function determines the
  distribution
-/

@[expose] public section

open Finset

namespace PhysicsMath.Mathematics

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The probability that exactly the coins in `S` come up heads. -/
def coinWeight (p : ι → R) (S : Finset ι) : R := (∏ i ∈ S, p i) * ∏ i ∈ Sᶜ, (1 - p i)

theorem map_coinWeight {R' : Type*} [CommRing R'] (f : R →+* R') (p : ι → R) (S : Finset ι) :
    f (coinWeight p S) = coinWeight (fun i => f (p i)) S := by
  simp only [coinWeight, map_mul, map_prod, map_sub, map_one]

/-- The probability of `n` heads. -/
def coinDistribution (p : ι → R) (n : ℕ) : R := ∑ S with S.card = n, coinWeight p S

theorem sum_coinWeight_mul_prod (p z : ι → R) :
    ∑ S, coinWeight p S * ∏ i ∈ S, z i = ∏ i, (1 - p i + p i * z i) := by
  have h : ∀ i, 1 - p i + p i * z i = p i * z i + (1 - p i) := fun i => add_comm _ _
  simp only [h, Fintype.prod_add, coinWeight, prod_mul_distrib]
  exact sum_congr rfl fun S _ => by ring

theorem sum_coinWeight (p : ι → R) : ∑ S, coinWeight p S = 1 := by
  simpa using sum_coinWeight_mul_prod p 1

omit [DecidableEq ι] in
/-- A sum over all sets of a function of their size is a sum over the sizes. -/
theorem sum_finset_mul_card (w : Finset ι → R) (f : ℕ → R) :
    ∑ S, w S * f S.card
      = ∑ n ∈ range (Fintype.card ι + 1), (∑ S with S.card = n, w S) * f n := by
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (Fintype.card ι + 1))
    fun S _ => mem_range.2 (Nat.lt_succ_of_le S.card_le_univ)]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun S hS => by rw [(mem_filter.1 hS).2]

/-- **The generating function** of the number of heads. -/
theorem sum_coinDistribution_mul_pow (p : ι → R) (z : R) :
    ∑ n ∈ range (Fintype.card ι + 1), coinDistribution p n * z ^ n
      = ∏ i, (1 - p i + p i * z) := by
  rw [← sum_coinWeight_mul_prod p fun _ => z]
  simp only [prod_const]
  exact (sum_finset_mul_card (coinWeight p) (z ^ ·)).symm

theorem coinDistribution_eq_zero (p : ι → R) {n : ℕ} (hn : Fintype.card ι < n) :
    coinDistribution p n = 0 := by
  refine sum_eq_zero fun S hS => absurd S.card_le_univ ?_
  rw [(mem_filter.1 hS).2]
  exact hn.not_ge

/-- **A distribution with the generating function of `n` coins is their distribution.** -/
theorem eq_coinDistribution_of_forall_sum_mul_pow (p : ι → ℂ) (P : ℕ → ℂ) (m : ℕ)
    (hP : ∀ n, m ≤ n → P n = 0)
    (h : ∀ z : ℂ, z ≠ 0 → ∑ n ∈ range m, P n * z ^ n = ∏ i, (1 - p i + p i * z)) :
    P = coinDistribution p := by
  classical
  set A : Polynomial ℂ := ∑ n ∈ range m, Polynomial.C (P n) * Polynomial.X ^ n with hA
  set B : Polynomial ℂ := ∑ n ∈ range (Fintype.card ι + 1),
    Polynomial.C (coinDistribution p n) * Polynomial.X ^ n with hB
  have hAB : A = B := by
    refine Polynomial.eq_of_infinite_eval_eq A B
      ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun z hz => ?_)
    simp only [Set.mem_ofPred_eq, hA, hB, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [h z hz, sum_coinDistribution_mul_pow]
  funext n
  have hc : ∀ (Q : ℕ → ℂ) (k : ℕ), (∀ n, k ≤ n → Q n = 0) →
      (∑ j ∈ range k, Polynomial.C (Q j) * Polynomial.X ^ j).coeff n = Q n := by
    intro Q k hQ
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, sum_ite_eq, mem_range]
    split_ifs with hn
    · rfl
    · exact (hQ n (not_lt.1 hn)).symm
  have h' := congrArg (fun Q : Polynomial ℂ => Q.coeff n) hAB
  simp only [hA, hB] at h'
  rwa [hc P m hP, hc _ _ fun k hk => coinDistribution_eq_zero p hk] at h'

/-! ### Mean and variance -/

private theorem sum_coinWeight_insert (p : ι → ℂ) (i : ι) :
    ∑ S, coinWeight p S * (if i ∈ S then 1 else 0) = p i := by
  have h := sum_coinWeight_mul_prod p (fun j => if j = i then 0 else 1)
  have hl : ∀ S : Finset ι, (∏ j ∈ S, if j = i then (0 : ℂ) else 1)
      = 1 - if i ∈ S then 1 else 0 := by
    intro S
    split_ifs with hi
    · rw [sub_self]
      exact prod_eq_zero hi (ite_eq_left rfl)
    · rw [sub_zero]
      exact prod_eq_one fun j hj => ite_eq_right fun (e : j = i) => hi (e ▸ hj)
  have hr : ∏ j, (1 - p j + p j * if j = i then 0 else 1) = 1 - p i := by
    rw [prod_eq_single i (fun j _ hj => by rw [ite_eq_right hj]; ring) (by simp)]
    simp
  simp only [hl, hr, mul_sub, mul_one, sum_sub_distrib, sum_coinWeight] at h
  exact sub_right_injective h

private theorem sum_coinWeight_insert_insert (p : ι → ℂ) {i j : ι} (hij : i ≠ j) :
    ∑ S, coinWeight p S * ((if i ∈ S then 1 else 0) * (if j ∈ S then 1 else 0)) = p i * p j := by
  have h := sum_coinWeight_mul_prod p (fun k => if k = i ∨ k = j then 0 else 1)
  have hl : ∀ S : Finset ι, (∏ k ∈ S, if k = i ∨ k = j then (0 : ℂ) else 1)
      = (1 - if i ∈ S then 1 else 0) * (1 - if j ∈ S then 1 else 0) := by
    intro S
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi, sub_self, zero_mul]
      exact prod_eq_zero hi (ite_eq_left (Or.inl rfl))
    by_cases hj : j ∈ S
    · rw [ite_eq_left hj, sub_self, mul_zero]
      exact prod_eq_zero hj (ite_eq_left (Or.inr rfl))
    · rw [ite_eq_right hi, ite_eq_right hj, sub_zero, mul_one]
      exact prod_eq_one fun k hk => ite_eq_right fun (e : k = i ∨ k = j) =>
        e.elim (fun (e : k = i) => hi (e ▸ hk)) fun (e : k = j) => hj (e ▸ hk)
  have hr : ∏ k, (1 - p k + p k * if k = i ∨ k = j then 0 else 1) = (1 - p i) * (1 - p j) := by
    rw [prod_eq_mul i j hij (fun k _ hk => by
      rw [ite_eq_right (not_or.2 hk)]; ring) (by simp) (by simp)]
    simp
  have hexp : ∀ S : Finset ι, coinWeight p S
      * ((1 - if i ∈ S then 1 else 0) * (1 - if j ∈ S then 1 else 0))
      = coinWeight p S - coinWeight p S * (if i ∈ S then 1 else 0)
        - coinWeight p S * (if j ∈ S then 1 else 0)
        + coinWeight p S * ((if i ∈ S then 1 else 0) * (if j ∈ S then 1 else 0)) :=
    fun S => by ring
  simp only [hl, hr, hexp, sum_add_distrib, sum_sub_distrib, sum_coinWeight,
    sum_coinWeight_insert] at h
  linear_combination h

private theorem card_eq_sum_ite (S : Finset ι) : (S.card : ℂ) = ∑ i, if i ∈ S then 1 else 0 := by
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_one]

theorem sum_coinWeight_mul_card (p : ι → ℂ) : ∑ S, coinWeight p S * S.card = ∑ i, p i := by
  simp only [card_eq_sum_ite, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_coinWeight_insert p i

theorem sum_coinWeight_mul_card_sq (p : ι → ℂ) :
    ∑ S, coinWeight p S * (S.card : ℂ) ^ 2 = (∑ i, p i) ^ 2 + ∑ i, p i * (1 - p i) := by
  have h : ∀ S : Finset ι, coinWeight p S * (S.card : ℂ) ^ 2
      = ∑ i, ∑ j, coinWeight p S * ((if i ∈ S then 1 else 0) * (if j ∈ S then 1 else 0)) := by
    intro S
    rw [card_eq_sum_ite, sq, sum_mul_sum, mul_sum]
    simp only [mul_sum]
  have hpair : ∀ i j, ∑ S, coinWeight p S * ((if i ∈ S then 1 else 0) * (if j ∈ S then 1 else 0))
      = p i * p j + if i = j then p i * (1 - p i) else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      have hsq : ∀ S : Finset ι, ((if i ∈ S then (1 : ℂ) else 0) * if i ∈ S then 1 else 0)
          = if i ∈ S then 1 else 0 := fun S => by split_ifs <;> simp
      simp only [hsq, sum_coinWeight_insert]
      ring
    · rw [add_zero, sum_coinWeight_insert_insert p hij]
  simp only [h]
  rw [sum_comm]
  simp only [sum_comm (s := (univ : Finset (Finset ι))), hpair, sum_add_distrib, sum_ite_eq,
    mem_univ, ite_true]
  rw [sq, sum_mul_sum]

/-- **The mean number of heads** is `∑ p i`. -/
theorem sum_coinDistribution_mul_natCast (p : ι → ℂ) :
    ∑ n ∈ range (Fintype.card ι + 1), coinDistribution p n * n = ∑ i, p i := by
  rw [← sum_coinWeight_mul_card]
  exact (sum_finset_mul_card (coinWeight p) fun n => (n : ℂ)).symm

/-- **The variance of the number of heads** is `∑ p i (1 - p i)`. -/
theorem sum_coinDistribution_mul_sub_sq (p : ι → ℂ) :
    ∑ n ∈ range (Fintype.card ι + 1), coinDistribution p n * ((n : ℂ) - ∑ i, p i) ^ 2
      = ∑ i, p i * (1 - p i) := by
  refine (sum_finset_mul_card (coinWeight p) fun n => ((n : ℂ) - ∑ i, p i) ^ 2).symm.trans ?_
  have h : ∀ S : Finset ι, coinWeight p S * ((S.card : ℂ) - ∑ i, p i) ^ 2
      = coinWeight p S * (S.card : ℂ) ^ 2 - 2 * (∑ i, p i) * (coinWeight p S * S.card)
        + (∑ i, p i) ^ 2 * coinWeight p S := fun S => by ring
  simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_coinWeight_mul_card_sq,
    sum_coinWeight_mul_card, sum_coinWeight]
  ring

end PhysicsMath.Mathematics
