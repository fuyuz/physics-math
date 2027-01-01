module

public import Mathlib.Algebra.Polynomial.Roots
public import PhysicsMath.Mathematics.LegendrePolynomials

/-!
# Polynomials that are orthogonal to all lower degrees

A polynomial of degree at most `l` that is orthogonal on `[-1, 1]` to `x^k` for all `k < l` is a
multiple of the Legendre polynomial `P_l`. Pure mathematics; no physical assumption is used.

## Main results
- `natDegree_legendrePoly`
- `integral_legendrePoly_mul_eq_zero_of_natDegree_lt`
- `eq_C_eval_one_mul_legendrePoly`
-/

@[expose] public section

open Polynomial intervalIntegral

namespace PhysicsMath.Mathematics

theorem natDegree_legendrePoly (l : ℕ) : (legendrePoly l).natDegree = l := by
  rw [legendrePoly, natDegree_comp,
    natDegree_map_eq_of_injective (RingHom.injective_int _), natDegree_shiftedLegendre,
    natDegree_C_mul (by norm_num : (1 / 2 : ℝ) ≠ 0), ← neg_sub, natDegree_neg, ← C_1,
    natDegree_X_sub_C, mul_one]

private theorem intervalIntegrable_eval_mul (p q : ℝ[X]) :
    IntervalIntegrable (fun x => p.eval x * q.eval x) MeasureTheory.volume (-1) 1 :=
  (p.continuous.mul q.continuous).intervalIntegrable _ _

/-- `P_l` is orthogonal to all polynomials of lower degree. -/
theorem integral_legendrePoly_mul_eq_zero_of_natDegree_lt {l : ℕ} {q : ℝ[X]}
    (hq : q.natDegree < l) : ∫ x in (-1 : ℝ)..1, (legendrePoly l).eval x * q.eval x = 0 := by
  induction h : q.natDegree using Nat.strong_induction_on generalizing q with
  | _ d ih =>
    have hd : (legendrePoly d).coeff d ≠ 0 := by
      have h0 : legendrePoly d ≠ 0 := fun h0 => by
        simpa [h0] using legendrePoly_eval_one d
      have := leadingCoeff_ne_zero.2 h0
      rwa [leadingCoeff, natDegree_legendrePoly] at this
    set c := q.coeff d / (legendrePoly d).coeff d with hc
    set r := q - C c * legendrePoly d with hr
    have hrd : r.coeff d = 0 := by
      rw [hr, coeff_sub, coeff_C_mul, hc, div_mul_cancel₀ _ hd, sub_self]
    have hrle : r.natDegree ≤ d :=
      (natDegree_sub_le _ _).trans (max_le h.le
        ((natDegree_C_mul_le _ _).trans (natDegree_legendrePoly d).le))
    have hint : ∫ x in (-1 : ℝ)..1, (legendrePoly l).eval x * r.eval x = 0 := by
      rcases eq_or_ne r 0 with h0 | h0
      · simp [h0]
      have hlt : r.natDegree < d := lt_of_le_of_ne hrle fun e =>
        h0 (leadingCoeff_eq_zero.1 (by rw [leadingCoeff, e, hrd]))
      exact ih _ hlt (hlt.trans (h ▸ hq)) rfl
    have e : ∀ x, (legendrePoly l).eval x * q.eval x
        = (legendrePoly l).eval x * r.eval x
          + c * ((legendrePoly l).eval x * (legendrePoly d).eval x) := fun x => by
      rw [hr, eval_sub, eval_mul, eval_C]
      ring
    simp only [e]
    rw [integral_add (intervalIntegrable_eval_mul _ _)
      ((intervalIntegrable_eval_mul _ _).const_mul c), hint, integral_const_mul,
      integral_legendrePoly_mul, ite_eq_right (by omega), mul_zero, add_zero]

/-- **A polynomial of degree at most `l` that is orthogonal to `x^k` for all `k < l` is a multiple
of `P_l`**, and the factor is its value at `1`. -/
theorem eq_C_eval_one_mul_legendrePoly {l : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ l)
    (horth : ∀ k < l, ∫ x in (-1 : ℝ)..1, q.eval x * x ^ k = 0) :
    q = C (q.eval 1) * legendrePoly l := by
  have hl : (legendrePoly l).coeff l ≠ 0 := by
    have h0 : legendrePoly l ≠ 0 := fun h0 => by simpa [h0] using legendrePoly_eval_one l
    have := leadingCoeff_ne_zero.2 h0
    rwa [leadingCoeff, natDegree_legendrePoly] at this
  set c := q.coeff l / (legendrePoly l).coeff l with hc
  set r := q - C c * legendrePoly l with hr
  have hr0 : r = 0 := by
    by_contra h0
    have hrl : r.coeff l = 0 := by
      rw [hr, coeff_sub, coeff_C_mul, hc, div_mul_cancel₀ _ hl, sub_self]
    have hlt : r.natDegree < l := lt_of_le_of_ne
      ((natDegree_sub_le _ _).trans (max_le hq
        ((natDegree_C_mul_le _ _).trans (natDegree_legendrePoly l).le)))
      fun e => h0 (leadingCoeff_eq_zero.1 (by rw [leadingCoeff, e, hrl]))
    have hqr : ∫ x in (-1 : ℝ)..1, q.eval x * r.eval x = 0 := by
      have e : ∀ x, q.eval x * r.eval x
          = ∑ k ∈ Finset.range l, r.coeff k * (q.eval x * x ^ k) := fun x => by
        rw [eval_eq_sum_range' hlt, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      simp only [e]
      rw [integral_finsetSum]
      · refine Finset.sum_eq_zero fun k hk => ?_
        rw [integral_const_mul, horth k (Finset.mem_range.1 hk), mul_zero]
      · exact fun k _ => Continuous.intervalIntegrable
          (continuous_const.mul (q.continuous.mul (continuous_id.pow k))) _ _
    have hsq : ∫ x in (-1 : ℝ)..1, r.eval x * r.eval x = 0 := by
      have e : ∀ x, r.eval x * r.eval x
          = q.eval x * r.eval x - c * ((legendrePoly l).eval x * r.eval x) := fun x => by
        conv_lhs => arg 1; rw [hr, eval_sub, eval_mul, eval_C]
        ring
      simp only [e]
      rw [integral_sub (intervalIntegrable_eval_mul _ _)
        ((intervalIntegrable_eval_mul _ _).const_mul c), hqr, integral_const_mul,
        integral_legendrePoly_mul_eq_zero_of_natDegree_lt hlt, mul_zero, sub_zero]
    apply h0
    refine eq_zero_of_infinite_isRoot r ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono
      fun x hx => ?_)
    by_contra hx0
    refine hsq.not_gt (integral_pos (by norm_num)
      (r.continuous.mul r.continuous).continuousOn (fun y _ => mul_self_nonneg _)
      ⟨x, Set.Ioo_subset_Icc_self hx, mul_self_pos.2 hx0⟩)
  rw [sub_eq_zero] at hr0
  have h1 : q.eval 1 = c := by rw [hr0, eval_mul, eval_C, legendrePoly_eval_one, mul_one]
  rw [h1]
  exact hr0

end PhysicsMath.Mathematics
