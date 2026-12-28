module

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Sums of functions of `cos` over shifted and unshifted equidistant angles

The sum of `√(1 - t cos q)` over the angles `q = (2k+1)π/N` exceeds the sum over the angles
`q = 2kπ/N`, `k < N`, by an amount that is exponentially small in `N` for `0 ≤ t < 1`: by the
binomial series it is a combination of the differences of the moments of `cos`, which are
nonnegative and vanish below the order `N`. Also the two sums of sines. Pure mathematics; no
physical assumption is used.

## Main results
- `sum_sqrt_shifted_sub_bounds`, `sum_sqrt_shifted_sub_pos`
- `sum_sin_shifted`, `sum_sin_unshifted`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Finset Real

/-- The sum over `k < N` of `e^(i m (2k+s)π/N)` is `N (-1)^(s m/N)` if `N` divides `m`, and zero
otherwise. -/
private theorem sum_exp_shifted {N : ℕ} (hN : N ≠ 0) (s : ℕ) (m : ℤ) :
    ∑ k : Fin N, Complex.exp (m * ((2 * k + s) * π / N : ℝ) * Complex.I)
      = if (N : ℤ) ∣ m then (N : ℂ) * (-1) ^ (s * (m / N)) else 0 := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  set ζ : ℂ := Complex.exp (2 * π * Complex.I / N) with hζ
  have hprim : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN
  have hsplit : ∀ k : Fin N, Complex.exp (m * ((2 * k + s) * π / N : ℝ) * Complex.I)
      = Complex.exp (s * m * π * Complex.I / N) * (ζ ^ m) ^ (k : ℕ) := by
    intro k
    rw [hζ, ← Complex.exp_intCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [hsplit, ← mul_sum]
  rw [Fin.sum_univ_eq_sum_range fun k => (ζ ^ m) ^ k]
  split_ifs with h
  · obtain ⟨d, rfl⟩ := h
    have h1 : ζ ^ ((N : ℤ) * d) = 1 := by
      rw [_root_.zpow_mul, zpow_natCast, hprim.pow_eq_one, _root_.one_zpow]
    have hdiv : ((N : ℤ) * d) / N = d := Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hN)
    have h2 : Complex.exp (s * ((N : ℤ) * d : ℤ) * π * Complex.I / N) = (-1) ^ ((s : ℤ) * d) := by
      rw [← Complex.exp_pi_mul_I, ← Complex.exp_intCast_mul]
      congr 1
      push_cast
      field_simp
    rw [h1, hdiv, h2]
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    ring
  · have h1 : ζ ^ m ≠ 1 := fun e => h ((hprim.zpow_eq_one_iff_dvd m).mp e)
    have h2 : (ζ ^ m) ^ N = 1 := by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast,
        hprim.pow_eq_one, _root_.one_zpow]
    rw [geom_sum_eq h1, h2, sub_self, zero_div, mul_zero]

private theorem sum_cos_pow_shifted {N : ℕ} (hN : N ≠ 0) (s n : ℕ) :
    ((∑ k : Fin N, Real.cos ((2 * k + s) * π / N) ^ n : ℝ) : ℂ)
      = (2 ^ n : ℂ)⁻¹ * ∑ j ∈ range (n + 1), (n.choose j : ℂ)
        * if (N : ℤ) ∣ (2 * j - n : ℤ)
          then (N : ℂ) * (-1) ^ ((s : ℤ) * ((2 * j - n : ℤ) / N)) else 0 := by
  have hcos : ∀ x : ℝ, ((Real.cos x ^ n : ℝ) : ℂ) = (2 ^ n : ℂ)⁻¹
      * ∑ j ∈ range (n + 1), (n.choose j : ℂ) * Complex.exp ((2 * j - n : ℤ) * x * Complex.I) := by
    intro x
    have h2 : (Real.cos x : ℂ)
        = (2 : ℂ)⁻¹ * (Complex.exp (x * Complex.I) + Complex.exp (-(x * Complex.I))) := by
      rw [Complex.ofReal_cos, Complex.cos, neg_mul, div_eq_inv_mul]
    rw [Complex.ofReal_pow, h2, mul_pow, inv_pow, add_pow]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add, mul_comm]
    congr 2
    push_cast [Nat.cast_sub hjn]
    ring
  rw [Complex.ofReal_sum]
  simp only [hcos, ← mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum, sum_exp_shifted hN]

/-- The moments of `cos` over the unshifted angles exceed those over the shifted ones by at most
`2N`, and do not differ below the order `N`. -/
private theorem sum_cos_pow_sub {N : ℕ} (hN : N ≠ 0) (n : ℕ) :
    0 ≤ ∑ k : Fin N, Real.cos (2 * k * π / N) ^ n
          - ∑ k : Fin N, Real.cos ((2 * k + 1) * π / N) ^ n
      ∧ ∑ k : Fin N, Real.cos (2 * k * π / N) ^ n
          - ∑ k : Fin N, Real.cos ((2 * k + 1) * π / N) ^ n ≤ 2 * N
      ∧ (n < N → ∑ k : Fin N, Real.cos (2 * k * π / N) ^ n
          - ∑ k : Fin N, Real.cos ((2 * k + 1) * π / N) ^ n = 0)
      ∧ (n = N → 0 < ∑ k : Fin N, Real.cos (2 * k * π / N) ^ n
          - ∑ k : Fin N, Real.cos ((2 * k + 1) * π / N) ^ n) := by
  set w : ℕ → ℝ := fun j => if (N : ℤ) ∣ (2 * j - n : ℤ)
    then (N : ℝ) * (1 - (-1) ^ ((2 * j - n : ℤ) / N)) else 0 with hw
  have hdiff : ∑ k : Fin N, Real.cos (2 * k * π / N) ^ n
        - ∑ k : Fin N, Real.cos ((2 * k + 1) * π / N) ^ n
      = (2 ^ n : ℝ)⁻¹ * ∑ j ∈ range (n + 1), (n.choose j : ℝ) * w j := by
    have h0 := sum_cos_pow_shifted hN 0 n
    have h1 := sum_cos_pow_shifted hN 1 n
    simp only [Nat.cast_zero, add_zero, zero_mul, zpow_zero, mul_one] at h0
    simp only [Nat.cast_one, one_mul] at h1
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_sub, h0, h1, ← mul_sub, ← sum_sub_distrib]
    push_cast
    congr 1
    refine sum_congr rfl fun j _ => ?_
    simp only [hw]
    split_ifs <;> push_cast <;> ring
  have hsign : ∀ m : ℤ, 0 ≤ 1 - (-1 : ℝ) ^ m ∧ 1 - (-1 : ℝ) ^ m ≤ 2 := by
    intro m
    rcases Int.even_or_odd m with h | h
    · rw [h.neg_one_zpow]
      norm_num
    · rw [h.neg_one_zpow]
      norm_num
  have hw0 : ∀ j, 0 ≤ w j := fun j => by
    simp only [hw]
    split_ifs
    exacts [mul_nonneg (Nat.cast_nonneg _) (hsign _).1, le_rfl]
  have hw2 : ∀ j, w j ≤ 2 * N := fun j => by
    simp only [hw]
    split_ifs
    · rw [mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (hsign _).2 (Nat.cast_nonneg _)
    · positivity
  rw [hdiff]
  refine ⟨?_, ?_, fun hn => ?_, fun hn => ?_⟩
  · exact mul_nonneg (by positivity)
      (sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw0 j))
  · rw [inv_mul_le_iff₀ (by positivity)]
    refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hw2 j)
      (Nat.cast_nonneg (n.choose j))).trans_eq ?_
    rw [← sum_mul]
    congr 1
    exact_mod_cast Nat.sum_range_choose n
  · refine mul_eq_zero_of_right _ (sum_eq_zero fun j hj => mul_eq_zero_of_right _ ?_)
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    simp only [hw]
    split_ifs with h
    · have h0 : (2 * j - n : ℤ) = 0 :=
        Int.eq_zero_of_abs_lt_dvd h (abs_lt.mpr ⟨by omega, by omega⟩)
      rw [h0, Int.zero_ediv, zpow_zero, sub_self, mul_zero]
    · rfl
  · subst hn
    refine mul_pos (by positivity) (sum_pos' (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw0 j))
      ⟨n, mem_range.mpr n.lt_succ_self, mul_pos (by simp) ?_⟩)
    have h : (2 * (n : ℕ) - n : ℤ) = n := by omega
    have hn0 : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hN
    simp only [hw, h, dvd_refl, ite_true, Int.ediv_self hn0, zpow_one]
    have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hN
    linarith

/-- The coefficients `b_n` of `√(1 - x) = ∑ b_n x^n` are `1` for `n = 0` and in `[-1, 0)` for
`n ≥ 1`. -/
private theorem sqrt_coeff_bounds (n : ℕ) :
    -1 ≤ Ring.choose (1 / 2 : ℝ) (n + 1) * (-1) ^ (n + 1)
      ∧ Ring.choose (1 / 2 : ℝ) (n + 1) * (-1) ^ (n + 1) < 0 := by
  have hstep : ∀ n : ℕ, Ring.choose (1 / 2 : ℝ) (n + 1)
      = Ring.choose (1 / 2 : ℝ) n * ((1 / 2 - n) / (n + 1)) := by
    intro n
    rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
      Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast, Nat.factorial_succ]
    simp only [pow_one, pow_zero, nsmul_eq_mul, mul_one, smul_eq_mul]
    push_cast
    field_simp
  induction n with
  | zero =>
    rw [zero_add, Ring.choose_one_right]
    norm_num
  | succ n ih =>
    set r : ℝ := ((n + 1 : ℕ) - 1 / 2) / ((n + 1 : ℕ) + 1) with hr
    have h : Ring.choose (1 / 2 : ℝ) (n + 1 + 1) * (-1) ^ (n + 1 + 1)
        = (Ring.choose (1 / 2 : ℝ) (n + 1) * (-1) ^ (n + 1)) * r := by
      rw [hstep (n + 1), pow_succ (-1 : ℝ) (n + 1), hr]
      ring
    have hr0 : 0 < r := by
      refine div_pos ?_ (by positivity)
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hr1 : r ≤ 1 := by
      rw [hr, div_le_one (by positivity)]
      linarith
    rw [h]
    refine ⟨?_, mul_neg_of_neg_of_pos ih.2 hr0⟩
    have := mul_le_mul_of_nonpos_left hr1 ih.2.le
    linarith [ih.1]

private theorem hasSum_sqrt_one_sub {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n => Ring.choose (1 / 2 : ℝ) n * (-1) ^ n * x ^ n) (√(1 - x)) := by
  have h := (one_add_rpow_hasFPowerSeriesOnBall_zero (a := 1 / 2)).hasSum (y := -x) (by
    rw [Metric.mem_eball, edist_zero_right, eNorm_neg, ← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_lt_one.mpr hx)
  rw [zero_add, ← sub_eq_add_neg, ← Real.sqrt_eq_rpow] at h
  refine h.congr_fun fun n => ?_
  rw [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, neg_pow x,
    mul_assoc]

private theorem hasSum_sum_sqrt_sub {N : ℕ} {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun n => -(Ring.choose (1 / 2 : ℝ) n * (-1) ^ n) * t ^ n
        * (∑ k : Fin N, Real.cos (2 * k * π / N) ^ n
          - ∑ k : Fin N, Real.cos ((2 * k + 1) * π / N) ^ n))
      (∑ k : Fin N, √(1 - t * Real.cos ((2 * k + 1) * π / N))
        - ∑ k : Fin N, √(1 - t * Real.cos (2 * k * π / N))) := by
  have h : ∀ q : ℝ, HasSum (fun n => Ring.choose (1 / 2 : ℝ) n * (-1) ^ n * (t * Real.cos q) ^ n)
      (√(1 - t * Real.cos q)) := fun q => by
    refine hasSum_sqrt_one_sub (lt_of_le_of_lt ?_ ht1)
    rw [abs_mul, abs_of_nonneg ht]
    exact mul_le_of_le_one_right ht (abs_cos_le_one q)
  refine ((hasSum_sum fun (k : Fin N) _ => h ((2 * k + 1) * π / N)).sub
    (hasSum_sum fun (k : Fin N) _ => h (2 * k * π / N))).congr_fun fun n => ?_
  simp only [mul_pow, ← mul_sum]
  ring

/-- **The difference of the two sums of `√(1 - t cos q)` is exponentially small.** -/
theorem sum_sqrt_shifted_sub_bounds {N : ℕ} (hN : N ≠ 0) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    0 ≤ ∑ k : Fin N, √(1 - t * Real.cos ((2 * k + 1) * π / N))
          - ∑ k : Fin N, √(1 - t * Real.cos (2 * k * π / N))
      ∧ ∑ k : Fin N, √(1 - t * Real.cos ((2 * k + 1) * π / N))
          - ∑ k : Fin N, √(1 - t * Real.cos (2 * k * π / N)) ≤ 2 * N * t ^ N / (1 - t) := by
  have h := hasSum_sum_sqrt_sub (N := N) ht ht1
  set f : ℕ → ℝ := fun n => -(Ring.choose (1 / 2 : ℝ) n * (-1) ^ n) * t ^ n
    * (∑ k : Fin N, Real.cos (2 * k * π / N) ^ n
      - ∑ k : Fin N, Real.cos ((2 * k + 1) * π / N) ^ n) with hf
  set g : ℕ → ℝ := fun n => if n < N then 0 else 2 * N * t ^ n with hg
  have hfg : ∀ n, 0 ≤ f n ∧ f n ≤ g n := by
    intro n
    obtain ⟨hd0, hd2, hdN, -⟩ := sum_cos_pow_sub hN n
    rcases n with - | n
    · have h0 := hdN (Nat.pos_of_ne_zero hN)
      simp only [hf, hg, h0, mul_zero, ite_eq_left (Nat.pos_of_ne_zero hN), le_refl, and_self]
    obtain ⟨hb1, hb0⟩ := sqrt_coeff_bounds n
    have hbt : 0 ≤ -(Ring.choose (1 / 2 : ℝ) (n + 1) * (-1) ^ (n + 1)) * t ^ (n + 1) :=
      mul_nonneg (by linarith) (pow_nonneg ht _)
    refine ⟨mul_nonneg hbt hd0, ?_⟩
    simp only [hf, hg]
    split_ifs with hlt
    · rw [hdN hlt, mul_zero]
    · rw [mul_comm (2 * (N : ℝ))]
      refine mul_le_mul ?_ hd2 hd0 (pow_nonneg ht _)
      exact mul_le_of_le_one_left (pow_nonneg ht _) (by linarith)
  have hgs : HasSum g (2 * N * t ^ N / (1 - t)) := by
    have h1 : HasSum (fun n => g (n + N)) (2 * N * t ^ N / (1 - t)) := by
      have := (hasSum_geometric_of_lt_one ht ht1).mul_left (2 * N * t ^ N)
      rw [← div_eq_mul_inv] at this
      refine this.congr_fun fun n => ?_
      simp only [hg, ite_eq_right (not_lt.mpr (Nat.le_add_left N n)), pow_add]
      ring
    have h2 : ∑ i ∈ range N, g i = 0 :=
      sum_eq_zero fun i hi => ite_eq_left (mem_range.mp hi)
    have := (hasSum_nat_add_iff N).mp h1
    rwa [h2, add_zero] at this
  exact ⟨h.nonneg fun n => (hfg n).1, hasSum_le (fun n => (hfg n).2) h hgs⟩

/-- For `0 < t < 1` the difference is positive. -/
theorem sum_sqrt_shifted_sub_pos {N : ℕ} (hN : N ≠ 0) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    0 < ∑ k : Fin N, √(1 - t * Real.cos ((2 * k + 1) * π / N))
          - ∑ k : Fin N, √(1 - t * Real.cos (2 * k * π / N)) := by
  have h := hasSum_sum_sqrt_sub (N := N) ht.le ht1
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hN
  have hterm : ∀ m, 0 ≤ -(Ring.choose (1 / 2 : ℝ) m * (-1) ^ m) * t ^ m
      * (∑ k : Fin N, Real.cos (2 * k * π / N) ^ m
        - ∑ k : Fin N, Real.cos ((2 * k + 1) * π / N) ^ m) := by
    intro m
    obtain ⟨hd0, -, hdN, -⟩ := sum_cos_pow_sub hN m
    rcases m with - | m
    · rw [hdN (Nat.pos_of_ne_zero hN), mul_zero]
    exact mul_nonneg (mul_nonneg (by linarith [(sqrt_coeff_bounds m).2]) (pow_nonneg ht.le _)) hd0
  rw [← h.tsum_eq]
  refine h.summable.tsum_pos hterm N (mul_pos (mul_pos ?_ (pow_pos ht _))
    ((sum_cos_pow_sub hN N).2.2.2 rfl))
  rw [neg_pos, hn]
  exact (sqrt_coeff_bounds n).2

/-- `∑_(k<N) sin ((2k+1) π / 2N) = 1 / sin (π / 2N)`. -/
theorem sum_sin_shifted {N : ℕ} (hN : N ≠ 0) :
    ∑ k : Fin N, Real.sin ((2 * k + 1) * π / (2 * N)) = (Real.sin (π / (2 * N)))⁻¹ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero hN
  set x : ℝ := π / (2 * N) with hx
  have hsin : 0 < Real.sin x := by
    refine sin_pos_of_pos_of_lt_pi (div_pos pi_pos (by positivity)) ?_
    rw [hx, div_lt_iff₀ (by positivity)]
    nlinarith [pi_pos]
  have htel : ∀ k : ℕ, 2 * Real.sin x * Real.sin ((2 * k + 1) * x)
      = Real.cos (2 * k * x) - Real.cos (2 * (k + 1 : ℕ) * x) := by
    intro k
    rw [cos_sub_cos]
    have e1 : (2 * (k : ℝ) * x + 2 * (k + 1 : ℕ) * x) / 2 = (2 * k + 1) * x := by
      push_cast
      ring
    have e2 : (2 * (k : ℝ) * x - 2 * (k + 1 : ℕ) * x) / 2 = -x := by
      push_cast
      ring
    rw [e1, e2, sin_neg]
    ring
  have hsum : 2 * Real.sin x * ∑ k : Fin N, Real.sin ((2 * k + 1) * x) = 2 := by
    rw [mul_sum, Fin.sum_univ_eq_sum_range fun k => 2 * Real.sin x * Real.sin ((2 * k + 1) * x)]
    simp only [htel]
    rw [sum_range_sub' fun k : ℕ => Real.cos (2 * k * x)]
    have e : 2 * (N : ℝ) * x = π := by
      rw [hx]
      field_simp
    rw [Nat.cast_zero, mul_zero, zero_mul, cos_zero, e, cos_pi]
    norm_num
  have e : ∀ k : Fin N, ((2 * k + 1) * π / (2 * N) : ℝ) = (2 * k + 1) * x := fun k => by
    rw [hx]
    ring
  simp only [e]
  refine eq_inv_of_mul_eq_one_right ?_
  linear_combination hsum / 2

/-- `∑_(k<N) sin (k π / N) = cos (π / 2N) / sin (π / 2N)`. -/
theorem sum_sin_unshifted {N : ℕ} (hN : N ≠ 0) :
    ∑ k : Fin N, Real.sin (k * π / N) = Real.cos (π / (2 * N)) / Real.sin (π / (2 * N)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero hN
  set x : ℝ := π / (2 * N) with hx
  have hsin : 0 < Real.sin x := by
    refine sin_pos_of_pos_of_lt_pi (div_pos pi_pos (by positivity)) ?_
    rw [hx, div_lt_iff₀ (by positivity)]
    nlinarith [pi_pos]
  have htel : ∀ k : ℕ, 2 * Real.sin x * Real.sin (2 * k * x)
      = Real.cos ((2 * k - 1) * x) - Real.cos ((2 * (k + 1 : ℕ) - 1) * x) := by
    intro k
    rw [cos_sub_cos]
    have e1 : ((2 * (k : ℝ) - 1) * x + (2 * (k + 1 : ℕ) - 1) * x) / 2 = 2 * k * x := by
      push_cast
      ring
    have e2 : ((2 * (k : ℝ) - 1) * x - (2 * (k + 1 : ℕ) - 1) * x) / 2 = -x := by
      push_cast
      ring
    rw [e1, e2, sin_neg]
    ring
  have hsum : 2 * Real.sin x * ∑ k : Fin N, Real.sin (2 * k * x) = 2 * Real.cos x := by
    rw [mul_sum, Fin.sum_univ_eq_sum_range fun k => 2 * Real.sin x * Real.sin (2 * k * x)]
    simp only [htel]
    rw [sum_range_sub' fun k : ℕ => Real.cos ((2 * k - 1) * x)]
    have e : (2 * (N : ℝ) - 1) * x = π - x := by
      rw [hx]
      field_simp
    have e0 : (2 * ((0 : ℕ) : ℝ) - 1) * x = -x := by
      push_cast
      ring
    rw [e, e0, cos_neg, cos_pi_sub]
    ring
  have e : ∀ k : Fin N, ((k : ℝ) * π / N) = 2 * k * x := fun k => by
    rw [hx]
    ring
  simp only [e]
  rw [eq_div_iff hsin.ne']
  linear_combination hsum / 2

end PhysicsMath.Mathematics
