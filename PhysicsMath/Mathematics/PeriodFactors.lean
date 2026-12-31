module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.LinearCombination

/-!
# From the order of an element to the factors of a number

Shor's reduction of factoring to order finding: if `a` has an even order `r` modulo `n` and
`a^(r/2)` is not `-1` modulo `n`, then `gcd (a^(r/2) - 1, n)` is a factor of `n` other than `1` and
`n`.

## Main results
- `gcd_pow_orderOf_half_ne_one_and_ne`

## References
- P. W. Shor, *Polynomial-Time Algorithms for Prime Factorization and Discrete Logarithms on a
  Quantum Computer*, SIAM J. Comput. 26, 1484 (1997), doi 10.1137/S0097539795293172
-/

@[expose] public section

namespace PhysicsMath.Mathematics

/-- **Shor's reduction**: if the order `r` of `a` modulo `n` is positive and even and
`a^(r/2) ≢ -1`, then `gcd (a^(r/2) - 1, n)` is a factor of `n` other than `1` and `n`. -/
theorem gcd_pow_orderOf_half_ne_one_and_ne {n a : ℕ} (h0 : 0 < orderOf (a : ZMod n))
    (heven : Even (orderOf (a : ZMod n)))
    (hneg : (a : ZMod n) ^ (orderOf (a : ZMod n) / 2) ≠ -1) :
    Nat.gcd (a ^ (orderOf (a : ZMod n) / 2) - 1) n ≠ 1 ∧
      Nat.gcd (a ^ (orderOf (a : ZMod n) / 2) - 1) n ≠ n ∧
      Nat.gcd (a ^ (orderOf (a : ZMod n) / 2) - 1) n ∣ n := by
  set r := orderOf (a : ZMod n) with hr
  have h2 : r / 2 * 2 = r := Nat.div_mul_cancel heven.two_dvd
  have hsq : ((a : ZMod n) ^ (r / 2)) ^ 2 = 1 := by
    rw [← pow_mul, h2, hr, pow_orderOf_eq_one]
  have hne : (a : ZMod n) ^ (r / 2) ≠ 1 :=
    pow_ne_one_of_lt_orderOf (by lia) (by lia)
  have ha : a ≠ 0 := by
    rintro rfl
    have h := pow_orderOf_eq_one (((0 : ℕ)) : ZMod n)
    rw [← hr, Nat.cast_zero, zero_pow h0.ne'] at h
    exact hne (by rw [← mul_one ((_ : ZMod n) ^ (r / 2)), ← h, mul_zero, h])
  have hm : 1 ≤ a ^ (r / 2) := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero ha)
  have hcast : ((a ^ (r / 2) - 1 : ℕ) : ZMod n) = (a : ZMod n) ^ (r / 2) - 1 := by
    rw [Nat.cast_sub hm, Nat.cast_pow, Nat.cast_one]
  refine ⟨fun h1 => hneg ?_, fun hn => hne ?_, Nat.gcd_dvd_right _ _⟩
  · have hunit : IsUnit ((a ^ (r / 2) - 1 : ℕ) : ZMod n) :=
      (ZMod.isUnit_iff_coprime _ _).mpr h1
    rw [hcast] at hunit
    have hz : ((a : ZMod n) ^ (r / 2) - 1) * ((a : ZMod n) ^ (r / 2) + 1) = 0 := by
      linear_combination hsq
    exact eq_neg_of_add_eq_zero_left (hunit.mul_right_eq_zero.mp hz)
  · have hdvd : n ∣ a ^ (r / 2) - 1 := by
      conv_lhs => rw [← hn]
      exact Nat.gcd_dvd_left _ _
    rw [← ZMod.natCast_eq_zero_iff, hcast, sub_eq_zero] at hdvd
    exact hdvd

/-- Example: modulo `15` the number `7` has the order `4`, and `gcd (7² - 1, 15) = 3`. -/
example : orderOf ((7 : ℕ) : ZMod 15) = 4 ∧ Nat.gcd (7 ^ 2 - 1) 15 = 3 := by
  refine ⟨?_, by decide⟩
  rw [orderOf_eq_iff (by norm_num)]
  decide

/-- Example: modulo `21` the number `2` has the order `6`, and `gcd (2³ - 1, 21) = 7`. -/
example : orderOf ((2 : ℕ) : ZMod 21) = 6 ∧ Nat.gcd (2 ^ 3 - 1) 21 = 7 := by
  refine ⟨?_, by decide⟩
  rw [orderOf_eq_iff (by norm_num)]
  decide

end PhysicsMath.Mathematics
