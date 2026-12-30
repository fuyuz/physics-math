module

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The antiperiodic characters of a cycle

For `z_k = e^(i π (2k+1)/N)`, `k < N`, one has `z_k^N = -1`, and the powers `l ↦ z_k^l`, `l < N`,
form an orthogonal basis of the functions on `N` points. Pure algebra; no physical assumption is
used.

## Main results
- `sum_antiperiodic_pow_mul_conj`: orthogonality in the point
- `sum_antiperiodic_mul_conj_pow`: orthogonality in the character
- `sum_conj_mul_antiperiodic`: Parseval's identity
-/

@[expose] public section

open Finset Complex
open scoped ComplexConjugate

namespace PhysicsMath.Mathematics

variable {N : ℕ}

/-- `e^(i π (2k+1)/N)`, a root of `z^N = -1`. -/
noncomputable def antiperiodicRoot (N : ℕ) (k : Fin N) : ℂ :=
  cexp (Real.pi * I / N) ^ (2 * (k : ℕ) + 1)

private theorem isPrimitiveRoot_half [NeZero N] :
    IsPrimitiveRoot (cexp (Real.pi * I / N)) (2 * N) := by
  have h := Complex.isPrimitiveRoot_exp (2 * N) (mul_ne_zero two_ne_zero (NeZero.ne N))
  have e : (2 * Real.pi * I / ((2 * N : ℕ) : ℂ)) = Real.pi * I / N := by
    push_cast
    rw [mul_assoc, mul_div_mul_left _ _ (two_ne_zero' ℂ)]
  rwa [e] at h

theorem norm_antiperiodicRoot (N : ℕ) (k : Fin N) : ‖antiperiodicRoot N k‖ = 1 := by
  have e : (Real.pi * I / N : ℂ) = ((Real.pi / N : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [antiperiodicRoot, norm_pow, e, norm_exp_ofReal_mul_I, one_pow]

theorem antiperiodicRoot_mul_conj (N : ℕ) (k : Fin N) :
    antiperiodicRoot N k * conj (antiperiodicRoot N k) = 1 := by
  rw [mul_conj', norm_antiperiodicRoot]
  simp

theorem antiperiodicRoot_pow [NeZero N] (k : Fin N) : antiperiodicRoot N k ^ N = -1 := by
  have h : cexp (Real.pi * I / N) ^ N = -1 := by
    rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne N)),
      exp_pi_mul_I]
  rw [antiperiodicRoot, ← pow_mul, mul_comm (2 * (k : ℕ) + 1), pow_mul, h, pow_add,
    pow_mul, neg_one_sq, one_pow,
    one_mul, pow_one]

private theorem sum_pow_eq_zero {r : ℂ} {n : ℕ} (hr : r ≠ 1) (hn : r ^ n = 1) :
    ∑ l : Fin n, r ^ (l : ℕ) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun l => r ^ l), geom_sum_eq hr, hn, sub_self, zero_div]

private theorem ratio [NeZero N] (k k' : Fin N) (l j : Fin N) :
    antiperiodicRoot N k ^ (l : ℕ) * conj (antiperiodicRoot N k' ^ (j : ℕ))
      = cexp (Real.pi * I / N) ^ (((2 * (k : ℕ) + 1) * l : ℤ) - (2 * (k' : ℕ) + 1) * j) := by
  have hζ : cexp (Real.pi * I / N) ≠ 0 := Complex.exp_ne_zero _
  have hc : conj (cexp (Real.pi * I / N)) = (cexp (Real.pi * I / N))⁻¹ := by
    rw [← exp_conj, ← Complex.exp_neg, map_div₀, map_mul, conj_ofReal, conj_I, map_natCast,
      mul_neg, neg_div]
  rw [antiperiodicRoot, antiperiodicRoot, ← pow_mul, ← pow_mul, map_pow, hc, inv_pow,
    zpow_sub₀ hζ, div_eq_mul_inv]
  norm_cast

/-- `∑_l z_k^l z̄_k'^l = N δ_kk'`. -/
theorem sum_antiperiodic_pow_mul_conj [NeZero N] (k k' : Fin N) :
    ∑ l : Fin N, antiperiodicRoot N k ^ (l : ℕ) * conj (antiperiodicRoot N k' ^ (l : ℕ))
      = if k = k' then (N : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp only [map_pow, ← mul_pow, antiperiodicRoot_mul_conj, one_pow, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  · set r : ℂ := antiperiodicRoot N k * conj (antiperiodicRoot N k') with hr
    have hrN : r ^ N = 1 := by
      rw [hr, mul_pow, ← map_pow, antiperiodicRoot_pow, antiperiodicRoot_pow, map_neg, map_one,
        neg_mul_neg, one_mul]
    have hr1 : r ≠ 1 := fun e => by
      have e' : antiperiodicRoot N k = antiperiodicRoot N k' := by
        have h1 := congrArg (· * antiperiodicRoot N k') e
        simp only [hr, one_mul] at h1
        rwa [mul_assoc, mul_comm (conj _), antiperiodicRoot_mul_conj, mul_one] at h1
      have h2 := (isPrimitiveRoot_half (N := N)).pow_inj (by omega) (by omega) e'
      exact h (Fin.ext (by omega))
    rw [← sum_pow_eq_zero hr1 hrN]
    exact sum_congr rfl fun l _ => by rw [hr, mul_pow, map_pow]

/-- `∑_k z_k^l z̄_k^j = N δ_lj`. -/
theorem sum_antiperiodic_mul_conj_pow [NeZero N] (l j : Fin N) :
    ∑ k : Fin N, antiperiodicRoot N k ^ (l : ℕ) * conj (antiperiodicRoot N k ^ (j : ℕ))
      = if l = j then (N : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp only [map_pow, ← mul_pow, antiperiodicRoot_mul_conj, one_pow, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  · set ζ := cexp (Real.pi * I / N) with hζ
    have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
    have hp := isPrimitiveRoot_half (N := N)
    rw [← hζ] at hp
    set d : ℤ := (l : ℕ) - (j : ℕ) with hd
    set r : ℂ := ζ ^ (2 * d) with hr
    have hrN : r ^ N = 1 := by
      rw [hr, ← zpow_natCast, ← zpow_mul, hp.zpow_eq_one_iff_dvd]
      exact ⟨d, by push_cast; ring⟩
    have hr1 : r ≠ 1 := by
      rw [hr, Ne, hp.zpow_eq_one_iff_dvd]
      rintro ⟨c, hc⟩
      have hl := l.isLt
      have hj := j.isLt
      have hd0 : d = 0 := by
        refine Int.eq_zero_of_abs_lt_dvd (m := (N : ℤ)) ⟨c, ?_⟩ (abs_lt.2 ⟨by omega, by omega⟩)
        push_cast at hc
        linarith
      exact h (Fin.ext (by omega))
    have hterm : ∀ k : Fin N, antiperiodicRoot N k ^ (l : ℕ)
        * conj (antiperiodicRoot N k ^ (j : ℕ)) = ζ ^ d * r ^ (k : ℕ) := fun k => by
      rw [ratio, ← hζ, hr, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hζ0]
      congr 1
      rw [hd]
      ring
    rw [sum_congr rfl fun k _ => hterm k, ← mul_sum, sum_pow_eq_zero hr1 hrN, mul_zero]

/-- Parseval's identity for the antiperiodic characters. -/
theorem sum_conj_mul_antiperiodic [NeZero N] (c d : Fin N → ℂ) :
    ∑ l : Fin N, conj (∑ k, c k * antiperiodicRoot N k ^ (l : ℕ))
        * (∑ k, d k * antiperiodicRoot N k ^ (l : ℕ))
      = N * ∑ k, conj (c k) * d k := by
  have h : ∀ l : Fin N, conj (∑ k, c k * antiperiodicRoot N k ^ (l : ℕ))
      * (∑ k, d k * antiperiodicRoot N k ^ (l : ℕ))
      = ∑ k, ∑ k', conj (c k) * d k' * (antiperiodicRoot N k' ^ (l : ℕ)
          * conj (antiperiodicRoot N k ^ (l : ℕ))) := fun l => by
    rw [map_sum, sum_mul_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun k' _ => ?_
    rw [map_mul]
    ring
  simp only [h]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, sum_antiperiodic_pow_mul_conj, mul_ite, mul_zero, sum_ite_eq',
    mem_univ, ite_true]
  ring

end PhysicsMath.Mathematics
