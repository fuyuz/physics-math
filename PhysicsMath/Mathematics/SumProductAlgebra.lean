module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Module.BigOperators
public import PhysicsMath.Mathematics.BallotNumbers

/-!
# The algebra `D E = D + E`

In a semiring with `D * E = D + E` the powers of `D + E` can be brought into the order with all
`E` left of all `D`. The coefficients are the ballot numbers.

## Main definitions
- `orderedSum D E p`: `S_p = ∑_{q ≤ p} E^q D^(p-q)`

## Main results
- `sum_ballotNumber_smul`: `∑_p B L p ∑_{k ≤ p} f k = ∑_k B (L+1) (k+1) f k`
- `add_pow_eq_sum_ballotNumber`: `(D + E)^L = ∑_p B L p S_p`
- `mul_add_pow`: `D (D + E)^n = ∑_{m<n} C_m (D + E)^(n-m) + ∑_q B n q D^(q+1)`
-/

@[expose] public section

open Finset

namespace PhysicsMath

variable {R : Type*} [Semiring R] {D E : R}

/-- `S_p = ∑_{q ≤ p} E^q D^(p-q)`, the sum of all ordered words of length `p`. -/
def orderedSum (D E : R) (p : ℕ) : R := ∑ q ∈ range (p + 1), E ^ q * D ^ (p - q)

private theorem orderedSum_succ (D E : R) (p : ℕ) :
    orderedSum D E (p + 1) = D ^ (p + 1) + E * orderedSum D E p := by
  rw [orderedSum, sum_range_succ', orderedSum, mul_sum, add_comm]
  congr 1
  · rw [pow_zero, one_mul, Nat.sub_zero]
  · exact sum_congr rfl fun q _ => by rw [pow_succ', mul_assoc, Nat.add_sub_add_right]

private theorem add_mul_orderedSum (h : D * E = D + E) (p : ℕ) :
    (D + E) * orderedSum D E p = ∑ k ∈ range (p + 1), orderedSum D E (k + 1) := by
  induction p with
  | zero =>
    rw [sum_range_one, orderedSum_succ]
    simp [orderedSum]
  | succ p ih =>
    have hD : D * orderedSum D E (p + 1) = D ^ (p + 2) + (D + E) * orderedSum D E p := by
      rw [orderedSum_succ, mul_add, ← pow_succ', ← mul_assoc, h]
    rw [sum_range_succ, ← ih, add_mul, hD, orderedSum_succ D E (p + 1), add_right_comm,
      add_comm]

/-- The sum over `p ≤ L` and `k ≤ p`, exchanged: the step of the ballot numbers. -/
theorem sum_ballotNumber_smul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (L : ℕ) :
    ∑ p ∈ range (L + 1), ballotNumber L p • ∑ k ∈ range (p + 1), f k
      = ∑ k ∈ range (L + 1), ballotNumber (L + 1) (k + 1) • f k := by
  simp only [smul_sum, ballotNumber_succ_succ, sum_smul, range_eq_Ico]
  exact (sum_Ico_Ico_comm 0 (L + 1) fun k p => ballotNumber L p • f k).symm

/-- **The normal ordering of the powers of `D + E`.** -/
theorem add_pow_eq_sum_ballotNumber (h : D * E = D + E) (L : ℕ) :
    (D + E) ^ L = ∑ p ∈ range (L + 1), ballotNumber L p • orderedSum D E p := by
  induction L with
  | zero => simp [orderedSum, ballotNumber]
  | succ L ih =>
    rw [pow_succ', ih, mul_sum]
    simp only [mul_smul_comm, add_mul_orderedSum h]
    rw [sum_ballotNumber_smul, sum_range_succ' _ (L + 1), ballotNumber_succ_zero, zero_smul,
      add_zero]

private theorem pow_succ_mul_add (h : D * E = D + E) (q : ℕ) :
    D ^ (q + 1) * (D + E) = (D + E) + ∑ k ∈ range (q + 1), D ^ (k + 2) := by
  have h1 : D * (D + E) = (D + E) + D ^ 2 := by rw [mul_add, h, ← sq, add_comm]
  induction q with
  | zero => rw [zero_add, pow_one, h1, sum_range_one]
  | succ q ih =>
    rw [pow_succ' D (q + 1), mul_assoc, ih, mul_add, h1, mul_sum, sum_range_succ' _ (q + 1),
      add_assoc, add_comm (∑ k ∈ range (q + 1), D ^ (k + 1 + 2))]
    congr 2
    exact sum_congr rfl fun k _ => by rw [← pow_succ']

/-- One `D` in front of a power of `D + E`. -/
theorem mul_add_pow (h : D * E = D + E) (n : ℕ) :
    D * (D + E) ^ n = ∑ m ∈ range n, catalan m • (D + E) ^ (n - m)
      + ∑ q ∈ range (n + 1), ballotNumber n q • D ^ (q + 1) := by
  induction n with
  | zero => simp [ballotNumber]
  | succ n ih =>
    have h2 : ∑ q ∈ range (n + 1), ballotNumber n q • D ^ (q + 1) * (D + E)
        = catalan n • (D + E)
          + ∑ q ∈ range (n + 2), ballotNumber (n + 1) q • D ^ (q + 1) := by
      have h4 : ∀ q, ballotNumber n q • D ^ (q + 1) * (D + E) = ballotNumber n q • (D + E)
          + ballotNumber n q • ∑ k ∈ range (q + 1), D ^ (k + 2) := fun q => by
        rw [smul_mul_assoc, pow_succ_mul_add h, smul_add]
      rw [sum_congr rfl fun q _ => h4 q, sum_add_distrib, ← sum_smul, sum_ballotNumber,
        sum_ballotNumber_smul,
        sum_range_succ' _ (n + 1), ballotNumber_succ_zero, zero_smul, add_zero]
    have h3 : ∑ m ∈ range n, catalan m • (D + E) ^ (n - m) * (D + E)
        = ∑ m ∈ range n, catalan m • (D + E) ^ (n + 1 - m) := by
      refine sum_congr rfl fun m hm => ?_
      rw [smul_mul_assoc, ← pow_succ, Nat.sub_add_comm (mem_range.1 hm).le]
    rw [pow_succ, ← mul_assoc, ih, add_mul, sum_mul, sum_mul, h2, h3, sum_range_succ _ n,
      Nat.add_sub_cancel_left, pow_one, add_assoc]

end PhysicsMath
