module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Legendre polynomials

`P_l(x)` is Mathlib's shifted Legendre polynomial at `(1 - x)/2`. From Rodrigues' formula:
`P_l(1) = 1` and `∫_{-1}^{1} P_l P_m = 2 δ_{lm}/(2l + 1)`. Pure mathematics; no physical
assumption is used.

## Main definitions
- `legendrePoly l`

## Main results
- `legendrePoly_eval_one`
- `integral_legendrePoly_mul`

## References
- E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, ch. XV
-/

@[expose] public section

open Polynomial intervalIntegral
open scoped Nat

namespace PhysicsMath.Mathematics

/-- The shifted Legendre polynomial with real coefficients. -/
private noncomputable def shifted (l : ℕ) : ℝ[X] :=
  (shiftedLegendre l).map (Int.castRingHom ℝ)

/-- **The Legendre polynomial** `P_l`. -/
noncomputable def legendrePoly (l : ℕ) : ℝ[X] :=
  ((shiftedLegendre l).map (Int.castRingHom ℝ)).comp (C (1 / 2) * (1 - X))

private theorem eval_legendrePoly (l : ℕ) (x : ℝ) :
    (legendrePoly l).eval x = (shifted l).eval ((1 - x) / 2) := by
  rw [legendrePoly, shifted, eval_comp, eval_mul, eval_C, eval_sub, eval_one, eval_X]
  congr 1
  ring

private theorem coeff_shifted (l i : ℕ) :
    (shifted l).coeff i = (-1) ^ i * (l.choose i) * ((l + i).choose l) := by
  rw [shifted, coeff_map, coeff_shiftedLegendre]
  simp

theorem legendrePoly_eval_one (l : ℕ) : (legendrePoly l).eval 1 = 1 := by
  rw [eval_legendrePoly, sub_self, zero_div, ← coeff_zero_eq_eval_zero, coeff_shifted]
  simp

theorem legendrePoly_zero : legendrePoly 0 = 1 := by
  have h : shiftedLegendre 0 = 1 := by
    have h := factorial_mul_shiftedLegendre_eq 0
    simpa using h
  rw [legendrePoly, h, Polynomial.map_one, one_comp]

private theorem natDegree_shifted (l : ℕ) : (shifted l).natDegree = l := by
  rw [shifted, natDegree_map_eq_of_injective (RingHom.injective_int _), natDegree_shiftedLegendre]

/-- Rodrigues' formula. -/
private theorem factorial_mul_shifted (l : ℕ) :
    (l ! : ℝ[X]) * shifted l = derivative^[l] (X ^ l * (1 - X) ^ l) := by
  have h := congrArg (Polynomial.map (Int.castRingHom ℝ)) (factorial_mul_shiftedLegendre_eq l)
  rw [Polynomial.map_mul, Polynomial.map_natCast, ← iterate_derivative_map] at h
  simpa [shifted] using h

/-- The derivatives of order `< l` of `x^l (1 - x)^l` vanish at both ends. -/
private theorem eval_derivative_weight {l i : ℕ} (hi : i < l) {x : ℝ} (hx : x = 0 ∨ x = 1) :
    (derivative^[i] ((X : ℝ[X]) ^ l * (1 - X) ^ l)).eval x = 0 := by
  have root : ∀ p : ℝ[X], p.eval x = 0 → p ^ l ∣ (X : ℝ[X]) ^ l * (1 - X) ^ l →
      (derivative^[i] ((X : ℝ[X]) ^ l * (1 - X) ^ l)).eval x = 0 := by
    intro p hp hd
    obtain ⟨q, hq⟩ := pow_sub_dvd_iterate_derivative_of_pow_dvd i hd
    rw [hq, eval_mul, eval_pow, hp, zero_pow (Nat.sub_pos_of_lt hi).ne', zero_mul]
  rcases hx with rfl | rfl
  · exact root X eval_X (dvd_mul_right _ _)
  · exact root (1 - X) (by simp) (dvd_mul_left _ _)

private theorem integral_derivative_mul (p q : ℝ[X]) :
    ∫ x in (0 : ℝ)..1, (derivative p).eval x * q.eval x
      = p.eval 1 * q.eval 1 - p.eval 0 * q.eval 0
        - ∫ x in (0 : ℝ)..1, p.eval x * (derivative q).eval x := by
  have h1 : IntervalIntegrable (fun x => (derivative p).eval x * q.eval x) MeasureTheory.volume
      0 1 := ((Polynomial.continuous _).mul (Polynomial.continuous _)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x => p.eval x * (derivative q).eval x) MeasureTheory.volume
      0 1 := ((Polynomial.continuous _).mul (Polynomial.continuous _)).intervalIntegrable _ _
  have h := integral_deriv_mul_eq_sub (a := (0 : ℝ)) (b := 1) (fun x _ => p.hasDerivAt x)
    (fun x _ => q.hasDerivAt x) ((Polynomial.continuous _).intervalIntegrable _ _)
    ((Polynomial.continuous _).intervalIntegrable _ _)
  rw [integral_add h1 h2] at h
  linear_combination h

/-- `l` integrations by parts. -/
private theorem integral_rodrigues (l : ℕ) (q : ℝ[X]) :
    ∫ x in (0 : ℝ)..1, (derivative^[l] ((X : ℝ[X]) ^ l * (1 - X) ^ l)).eval x * q.eval x
      = (-1) ^ l * ∫ x in (0 : ℝ)..1,
          x ^ l * (1 - x) ^ l * (derivative^[l] q).eval x := by
  set w : ℝ[X] := X ^ l * (1 - X) ^ l with hw
  have step : ∀ j ≤ l, ∫ x in (0 : ℝ)..1, (derivative^[l] w).eval x * q.eval x
      = (-1) ^ j * ∫ x in (0 : ℝ)..1,
          (derivative^[l - j] w).eval x * (derivative^[j] q).eval x := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have e : l - j = l - (j + 1) + 1 := by omega
      rw [ih (Nat.le_of_succ_le hj), e, Function.iterate_succ_apply', integral_derivative_mul,
        eval_derivative_weight (by omega) (Or.inr rfl),
        eval_derivative_weight (by omega) (Or.inl rfl), Function.iterate_succ_apply' _ j, pow_succ]
      ring
  rw [step l le_rfl, Nat.sub_self]
  simp [hw]

/-- The beta integral `∫ x^a (1 - x)^b = a! b!/(a + b + 1)!`. -/
private theorem integral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b = a ! * b ! / (a + b + 1)! := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, one_pow, ne_eq, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, not_false_eq_true, zero_pow, sub_zero, Nat.factorial_zero,
      Nat.cast_one, add_zero, Nat.factorial_succ a, Nat.cast_mul, Nat.cast_add]
    have : (a ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero a)
    field_simp
  | succ b ih =>
    have h : ∫ x in (0 : ℝ)..1, ((a + 1 : ℕ) * x ^ a * (1 - x) ^ (b + 1)
        - (b + 1 : ℕ) * (x ^ (a + 1) * (1 - x) ^ b)) = 0 := by
      rw [integral_eq_sub_of_hasDerivAt (f := fun x => x ^ (a + 1) * (1 - x) ^ (b + 1))]
      · simp
      · intro x _
        refine ((hasDerivAt_pow (a + 1) x).mul
          (((hasDerivAt_id' x).const_sub 1).pow (b + 1))).congr_deriv ?_
        simp only [Nat.add_sub_cancel, Pi.pow_apply]
        ring
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
    simp only [mul_assoc] at h
    rw [integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_const_mul,
      integral_const_mul, ih (a + 1), sub_eq_zero] at h
    have ha : ((a + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero a)
    refine mul_left_cancel₀ ha (h.trans ?_)
    rw [show a + 1 + b + 1 = a + (b + 1) + 1 by omega, Nat.factorial_succ a,
      Nat.factorial_succ b]
    push_cast
    ring

private theorem integral_shifted_of_lt {l m : ℕ} (h : m < l) :
    ∫ x in (0 : ℝ)..1, (shifted l).eval x * (shifted m).eval x = 0 := by
  have key : (l ! : ℝ) * ∫ x in (0 : ℝ)..1, (shifted l).eval x * (shifted m).eval x = 0 := by
    rw [← integral_const_mul]
    have e : ∀ x, (l ! : ℝ) * ((shifted l).eval x * (shifted m).eval x)
        = (derivative^[l] ((X : ℝ[X]) ^ l * (1 - X) ^ l)).eval x * (shifted m).eval x := by
      intro x
      rw [← factorial_mul_shifted, eval_mul, eval_natCast, mul_assoc]
    simp only [e]
    rw [integral_rodrigues, iterate_derivative_eq_zero (by rwa [natDegree_shifted])]
    simp
  exact (mul_eq_zero.1 key).resolve_left (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero l))

private theorem integral_shifted_sq (l : ℕ) :
    ∫ x in (0 : ℝ)..1, (shifted l).eval x * (shifted l).eval x = 1 / (2 * l + 1) := by
  have top : derivative^[l] (shifted l) = C ((l ! : ℝ) * ((-1) ^ l * (2 * l).choose l)) := by
    have h0 : (derivative^[l] (shifted l)).natDegree = 0 := by
      have := natDegree_iterate_derivative (shifted l) l
      rw [natDegree_shifted, Nat.sub_self] at this
      exact Nat.le_zero.1 this
    rw [eq_C_of_natDegree_eq_zero h0, coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, coeff_shifted, Nat.choose_self, nsmul_eq_mul, two_mul]
    simp
  have key : (l ! : ℝ) * (∫ x in (0 : ℝ)..1, (shifted l).eval x * (shifted l).eval x)
      = (l ! : ℝ) * (1 / (2 * l + 1)) := by
    rw [← integral_const_mul]
    have e : ∀ x, (l ! : ℝ) * ((shifted l).eval x * (shifted l).eval x)
        = (derivative^[l] ((X : ℝ[X]) ^ l * (1 - X) ^ l)).eval x * (shifted l).eval x := by
      intro x
      rw [← factorial_mul_shifted, eval_mul, eval_natCast, mul_assoc]
    simp only [e]
    rw [integral_rodrigues, top]
    simp only [eval_C]
    rw [integral_mul_const, integral_pow_mul_one_sub_pow, ← two_mul]
    have h2 : ((2 * l).choose l : ℝ) * (l ! * l !) = (2 * l)! := by
      have h := Nat.choose_mul_factorial_mul_factorial (show l ≤ 2 * l by omega)
      rw [show 2 * l - l = l by omega, mul_assoc] at h
      exact_mod_cast h
    have h3 : (-1 : ℝ) ^ l * (-1) ^ l = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have h4 : ((2 * l)! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [Nat.factorial_succ (2 * l)]
    push_cast
    field_simp
    linear_combination ((2 * l).choose l : ℝ) * (l ! : ℝ) ^ 2 * h3 + h2
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero l)) key

/-- **Orthogonality**: `∫_{-1}^{1} P_l P_m = 2 δ_{lm}/(2l + 1)`. -/
theorem integral_legendrePoly_mul (l m : ℕ) :
    ∫ x in (-1 : ℝ)..1, (legendrePoly l).eval x * (legendrePoly m).eval x
      = if l = m then (2 : ℝ) / (2 * l + 1) else 0 := by
  have sub : ∫ x in (-1 : ℝ)..1, (legendrePoly l).eval x * (legendrePoly m).eval x
      = 2 * ∫ x in (0 : ℝ)..1, (shifted l).eval x * (shifted m).eval x := by
    have h := smul_integral_comp_sub_mul (a := (0 : ℝ)) (b := 1)
      (fun x => (legendrePoly l).eval x * (legendrePoly m).eval x) 2 1
    rw [mul_one, mul_zero, sub_zero, show (1 : ℝ) - 2 = -1 by norm_num, smul_eq_mul] at h
    rw [← h]
    have e : ∀ x : ℝ, (1 - (1 - 2 * x)) / 2 = x := fun x => by ring
    simp only [eval_legendrePoly, e]
  rw [sub]
  split_ifs with h
  · rw [← h, integral_shifted_sq]
    ring
  rcases Nat.lt_or_gt_of_ne h with h | h
  · simp only [mul_comm ((shifted l).eval _)]
    rw [integral_shifted_of_lt h, mul_zero]
  · rw [integral_shifted_of_lt h, mul_zero]

end PhysicsMath.Mathematics
