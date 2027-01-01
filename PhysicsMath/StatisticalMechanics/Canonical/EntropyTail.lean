module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import PhysicsMath.StatisticalMechanics.Canonical.Gibbs

/-!
# The entropy of a distribution with a small tail

A bound on the Shannon entropy of a distribution on at most `2^n` patterns per size `n`, in terms
of the probabilities of the sizes: it is used for the entanglement entropy of excitations that are
unlikely to reach far from a cut.

## Physical assumptions
None: statements about finite probability distributions.

## Main results
- `sum_half_pow_le_one`, `entropy_le_of_tail`

## References
- T. M. Cover, J. A. Thomas, *Elements of Information Theory*, 2nd ed., Theorem 2.6.3
-/

@[expose] public section

open Finset Real

namespace PhysicsMath.StatisticalMechanics.Canonical

/-- A weight on the excitation patterns: if at most `2^n` of them have their farthest excitation
at the distance `n`, then the weights `2^{-(r + 1 + 2 (n - r))}` have a sum of at most one. -/
theorem sum_half_pow_le_one {ι : Type*} [Fintype ι] (m : ι → ℕ) (L r : ℕ) (hm : ∀ k, m k ≤ L)
    (hle : (univ.filter fun k => m k ≤ r).card ≤ 2 ^ r)
    (heq : ∀ n, (univ.filter fun k => m k = n).card ≤ 2 ^ n) :
    ∑ k, (1 / 2 : ℝ) ^ (r + 1 + 2 * (m k - r)) ≤ 1 := by
  have hnear : ∑ k with m k ≤ r, (1 / 2 : ℝ) ^ (r + 1 + 2 * (m k - r)) ≤ 1 / 2 := by
    have h : ∀ k ∈ univ.filter (fun k => m k ≤ r),
        (1 / 2 : ℝ) ^ (r + 1 + 2 * (m k - r)) = (1 / 2) ^ (r + 1) := fun k hk => by
      rw [Nat.sub_eq_zero_of_le (mem_filter.1 hk).2, mul_zero, add_zero]
    rw [sum_congr rfl h, sum_const, nsmul_eq_mul]
    have hc : ((univ.filter fun k => m k ≤ r).card : ℝ) ≤ 2 ^ r := by exact_mod_cast hle
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
    rw [pow_succ, ← mul_assoc, ← mul_pow]
    norm_num
  have hfar : ∑ k with ¬m k ≤ r, (1 / 2 : ℝ) ^ (r + 1 + 2 * (m k - r)) ≤ 1 / 2 := by
    rw [← sum_fiberwise_of_maps_to (t := range L) (g := fun k => m k - (r + 1)) fun k hk => by
      have := (mem_filter.1 hk).2
      have := hm k
      exact mem_range.2 (by omega)]
    have h : ∀ d ∈ range L,
        ∑ k ∈ univ.filter (fun k => ¬m k ≤ r) with m k - (r + 1) = d,
          (1 / 2 : ℝ) ^ (r + 1 + 2 * (m k - r)) ≤ (1 / 2) ^ d / 4 := by
      intro d _
      have hsub : (univ.filter fun k => ¬m k ≤ r).filter (fun k => m k - (r + 1) = d)
          ⊆ univ.filter fun k => m k = r + 1 + d := fun k hk => by
        simp only [mem_filter, mem_univ, true_and] at hk ⊢
        omega
      have hval : ∀ k ∈ (univ.filter fun k => ¬m k ≤ r).filter (fun k => m k - (r + 1) = d),
          (1 / 2 : ℝ) ^ (r + 1 + 2 * (m k - r)) = (1 / 2) ^ (r + 1 + 2 * (d + 1)) := fun k hk => by
        have h := (mem_filter.1 (hsub hk)).2
        congr 1
        omega
      rw [sum_congr rfl hval, sum_const, nsmul_eq_mul]
      have hc : (((univ.filter fun k => ¬m k ≤ r).filter
          fun k => m k - (r + 1) = d).card : ℝ) ≤ 2 ^ (r + 1 + d) := by
        exact_mod_cast (card_le_card hsub).trans (heq _)
      refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
      have e : r + 1 + 2 * (d + 1) = (r + 1 + d) + (d + 2) := by omega
      rw [e, pow_add (1 / 2 : ℝ) (r + 1 + d), ← mul_assoc, ← mul_pow, pow_add (1 / 2 : ℝ) d 2]
      norm_num
      ring
    refine (sum_le_sum h).trans ?_
    rw [← sum_div]
    have := sum_geometric_two_le L
    linarith
  rw [← sum_filter_add_sum_filter_not univ fun k => m k ≤ r]
  linarith

/-- The Shannon entropy of a distribution of excitation patterns whose farthest excitation `m k`
is farther than `s` with a probability of at most `ε s`. -/
theorem entropy_le_of_tail {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : IsDistribution p) (m : ι → ℕ) (L r : ℕ) (hm : ∀ k, m k ≤ L)
    (hle : (univ.filter fun k => m k ≤ r).card ≤ 2 ^ r)
    (heq : ∀ n, (univ.filter fun k => m k = n).card ≤ 2 ^ n) (ε : ℕ → ℝ)
    (htail : ∀ s, ∑ k with s < m k, p k ≤ ε s) :
    entropy p ≤ log 2 * (r + 1 + 2 * ∑ s ∈ Ico r L, ε s) := by
  refine (entropy_le_neg_sum_mul_log_of_sum_le hp
    (w := fun k => (1 / 2 : ℝ) ^ (r + 1 + 2 * (m k - r))) (fun _ => by positivity)
    (sum_half_pow_le_one m L r hm hle heq)).trans ?_
  have hlog : ∀ k, p k * log ((1 / 2 : ℝ) ^ (r + 1 + 2 * (m k - r)))
      = -(log 2 * (p k * ((r : ℝ) + 1) + 2 * (p k * ((m k - r : ℕ) : ℝ)))) := fun k => by
    rw [log_pow, one_div, log_inv]
    push_cast
    ring
  have hcount : ∀ k, ((m k - r : ℕ) : ℝ) = ∑ s ∈ Ico r L, if s < m k then 1 else 0 := by
    intro k
    rw [sum_boole]
    have h : (Ico r L).filter (fun s => s < m k) = Ico r (m k) := by
      ext s
      have := hm k
      simp only [mem_filter, mem_Ico]
      omega
    rw [h, Nat.card_Ico]
  have hsum : ∑ k, p k * ((m k - r : ℕ) : ℝ) = ∑ s ∈ Ico r L, ∑ k with s < m k, p k := by
    simp only [hcount, mul_sum, mul_ite, mul_one, mul_zero, sum_filter]
    exact sum_comm
  simp only [hlog, sum_neg_distrib, neg_neg, ← mul_sum, sum_add_distrib, ← sum_mul,
    hp.sum_eq_one, one_mul]
  rw [hsum]
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => htail s) zero_le_two) _)
    (log_nonneg one_le_two)

end PhysicsMath.StatisticalMechanics.Canonical
