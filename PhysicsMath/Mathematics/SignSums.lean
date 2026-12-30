module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import PhysicsMath.Mathematics.GriffithsInequalities

/-!
# Sums over signs

Elementary identities and inequalities for sums over `±1`. Pure algebra; no physical assumption is
used.

## Main results
- `sum_units_int`: a sum over the two signs
- `sum_exp_sum_signValue`: `∑_σ exp (∑ x i σ i) = ∏ 2 cosh (x i)`
- `two_mul_sum_lt`: `2 ∑_{i<j} x i x j = (∑ x i)² - N`
- `sq_add_div_le`: `(a + b)² / (n + m) ≤ a² / n + b² / m`
-/

@[expose] public section

open Real Finset

namespace PhysicsMath.Mathematics

theorem sum_units_int {M : Type*} [AddCommMonoid M] (f : ℤˣ → M) : ∑ u, f u = f 1 + f (-1) := by
  have : (univ : Finset ℤˣ) = {1, -1} := by decide
  rw [this, sum_pair (by decide)]

/-- A sum over the states of `∏ f(σ i)` factorizes over the sites. -/
theorem sum_exp_sum_signValue {V : Type*} [Fintype V] [DecidableEq V] (x : V → ℝ) :
    ∑ σ : V → ℤˣ, exp (∑ i, x i * signValue (σ i)) = ∏ i, 2 * cosh (x i) := by
  have h : ∀ i, 2 * cosh (x i) = ∑ u : ℤˣ, exp (x i * signValue u) := fun i => by
    rw [sum_units_int, signValue_one, signValue_neg_one, mul_one, mul_neg_one, cosh_eq]
    ring
  simp only [h, Fintype.prod_sum, exp_sum]

/-- For `x i = ±1`: `2 ∑_{i<j} x i x j = (∑ x i)² - N`. -/
theorem two_mul_sum_lt {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, x i * x i = 1) :
    2 * ∑ p : {p : Fin N × Fin N // p.1 < p.2}, x p.1.1 * x p.1.2
      = (∑ i, x i) ^ 2 - N := by
  have hsum : ∑ p : {p : Fin N × Fin N // p.1 < p.2}, x p.1.1 * x p.1.2
      = ∑ i, ∑ j, if i < j then x i * x j else 0 := by
    rw [← Fintype.sum_prod_type' (f := fun i j => if i < j then x i * x j else 0),
      ← sum_filter]
    exact (sum_subtype _ (by simp) fun p : Fin N × Fin N => x p.1 * x p.2).symm
  have hsplit : ∀ i j : Fin N, x i * x j
      = (if i < j then x i * x j else 0) + (if j < i then x j * x i else 0)
        + if i = j then 1 else 0 := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, h.not_gt]
    · simp [hx]
    · simp [h, h.ne', h.not_gt, mul_comm]
  have h2 : (∑ i, x i) ^ 2 = (∑ i, ∑ j, if i < j then x i * x j else 0)
      + (∑ i, ∑ j, if j < i then x j * x i else 0) + N := by
    rw [sq, sum_mul_sum]
    conv_lhs => enter [2, i, 2, j]; rw [hsplit i j]
    simp [sum_add_distrib]
  rw [sum_comm (f := fun i j : Fin N => if j < i then x j * x i else 0)] at h2
  rw [hsum, h2]
  ring

/-- `(a + b)² / (n + m) ≤ a² / n + b² / m`, also if one of `n`, `m` vanishes together with the
corresponding term. -/
theorem sq_add_div_le {a b n m : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (ha : n = 0 → a = 0)
    (hb : m = 0 → b = 0) : (a + b) ^ 2 / (n + m) ≤ a ^ 2 / n + b ^ 2 / m := by
  rcases hn.eq_or_lt with h | h
  · simp [ha h.symm, ← h]
  rcases hm.eq_or_lt with h' | h'
  · simp [hb h'.symm, ← h']
  have e : a ^ 2 / n + b ^ 2 / m - (a + b) ^ 2 / (n + m)
      = (a * m - b * n) ^ 2 / (n * m * (n + m)) := by
    field_simp
    ring
  have : 0 ≤ (a * m - b * n) ^ 2 / (n * m * (n + m)) := by positivity
  linarith

end PhysicsMath.Mathematics
