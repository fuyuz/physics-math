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

/-- The same for a polynomial with complex coefficients. -/
theorem eq_C_eval_one_mul_map_legendrePoly {l : ℕ} {A : ℂ[X]} (hA : A.natDegree ≤ l)
    (horth : ∀ k < l, ∫ x in (-1 : ℝ)..1, A.eval (x : ℂ) * (x : ℂ) ^ k = 0) :
    A = C (A.eval 1) * (legendrePoly l).map (algebraMap ℝ ℂ) := by
  -- real and imaginary parts separately
  set Ar : ℝ[X] := ∑ j ∈ Finset.range (l + 1), monomial j (A.coeff j).re
  set Ai : ℝ[X] := ∑ j ∈ Finset.range (l + 1), monomial j (A.coeff j).im
  have hsplit : A = Ar.map (algebraMap ℝ ℂ) + C Complex.I * Ai.map (algebraMap ℝ ℂ) := by
    conv_lhs => rw [A.as_sum_range' (l + 1) (Nat.lt_succ_of_le hA)]
    simp only [Ar, Ai, Polynomial.map_sum, Polynomial.map_monomial, Finset.mul_sum,
      C_mul_monomial, ← Finset.sum_add_distrib, ← map_add, Complex.coe_algebraMap]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm Complex.I, Complex.re_add_im]
  have hdeg : ∀ c : ℕ → ℝ, (∑ j ∈ Finset.range (l + 1), monomial j (c j)).natDegree ≤ l := fun c =>
    natDegree_sum_le_of_forall_le _ _ fun j hj =>
      (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  have heval : ∀ x : ℝ,
      A.eval (x : ℂ) = ((Ar.eval x : ℝ) : ℂ) + Complex.I * ((Ai.eval x : ℝ) : ℂ) := fun x => by
    conv_lhs => rw [hsplit]
    rw [eval_add, eval_mul, eval_C, ← Complex.coe_algebraMap, eval_map_apply, eval_map_apply]
  have parts : ∀ k < l, (∫ x in (-1 : ℝ)..1, Ar.eval x * x ^ k) = 0 ∧
      (∫ x in (-1 : ℝ)..1, Ai.eval x * x ^ k) = 0 := by
    intro k hk
    have h := horth k hk
    have e : ∀ x : ℝ, A.eval (x : ℂ) * (x : ℂ) ^ k
        = ((Ar.eval x * x ^ k : ℝ) : ℂ) + Complex.I * ((Ai.eval x * x ^ k : ℝ) : ℂ) := fun x => by
      rw [heval]
      push_cast
      ring
    have hic : ∀ R : ℝ[X], IntervalIntegrable (fun x => ((R.eval x * x ^ k : ℝ) : ℂ))
        MeasureTheory.volume (-1) 1 := fun R =>
      (Complex.continuous_ofReal.comp (R.continuous.mul (continuous_pow k))).intervalIntegrable
        _ _
    simp only [e] at h
    rw [integral_add (hic Ar) ((hic Ai).const_mul _), integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal] at h
    exact ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩
  have hr := eq_C_eval_one_mul_legendrePoly (hdeg _) fun k hk => (parts k hk).1
  have hi := eq_C_eval_one_mul_legendrePoly (hdeg _) fun k hk => (parts k hk).2
  have h1 := heval 1
  rw [Complex.ofReal_one] at h1
  conv_lhs => rw [hsplit, show Ar = _ from hr, show Ai = _ from hi]
  rw [h1, Polynomial.map_mul, Polynomial.map_mul, map_C, map_C, map_add, map_mul,
    Complex.coe_algebraMap]
  ring

end PhysicsMath.Mathematics
