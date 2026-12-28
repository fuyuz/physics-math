module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Averages over a Poisson distribution

For a sequence `a` that grows at most geometrically, `poissonAverage a x = ∑ₙ e^{-x} xⁿ/n! aₙ` is
the mean of `a N` for a Poisson variable `N` of mean `x ≥ 0`. It is defined for every real `x`.
Pure analysis; no physical assumption is used.

## Main definitions
- `IsGeometricBound a`: `|aₙ| ≤ C Kⁿ`
- `poissonAverage a x`
- `binomialMix q a n`: `∑ₖ (n choose k) qᵏ (1-q)ⁿ⁻ᵏ aₖ`

## Main results
- `hasDerivAt_poissonAverage`: the derivative is the average of the differences `aₙ₊₁ - aₙ`
- `binomialMix_succ`: Pascal's rule
- `poissonAverage_binomialMix`: **thinning**: keeping each of the `N` points with probability `q`
  turns the mean `x` into `q x`
-/

@[expose] public section

open Real
open scoped Nat

namespace PhysicsMath.Mathematics

/-- The sequence `a` grows at most geometrically. -/
def IsGeometricBound (a : ℕ → ℝ) : Prop := ∃ C K : ℝ, ∀ n, |a n| ≤ C * K ^ n

/-- The mean `∑ₙ e^{-x} xⁿ/n! aₙ` of `a` over the Poisson distribution of mean `x`. -/
noncomputable def poissonAverage (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  exp (-x) * ∑' n, a n * x ^ n / n !

/-- The binomial mean `∑ₖ (n choose k) qᵏ (1-q)ⁿ⁻ᵏ aₖ`. -/
def binomialMix (q : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), n.choose k * (q ^ k * (1 - q) ^ (n - k) * a k)

variable {a b : ℕ → ℝ}

theorem IsGeometricBound.exists_pos (h : IsGeometricBound a) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ n, |a n| ≤ C * K ^ n := by
  obtain ⟨C, K, h⟩ := h
  refine ⟨|C|, |K|, abs_nonneg _, abs_nonneg _, fun n => (h n).trans ?_⟩
  rw [← abs_pow, ← abs_mul]
  exact le_abs_self _

theorem IsGeometricBound.add (ha : IsGeometricBound a) (hb : IsGeometricBound b) :
    IsGeometricBound fun n => a n + b n := by
  obtain ⟨C, K, hC, hK, ha⟩ := ha.exists_pos
  obtain ⟨D, L, hD, hL, hb⟩ := hb.exists_pos
  refine ⟨C + D, max K L, fun n => (abs_add_le _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add ((ha n).trans (by gcongr; exact le_max_left _ _))
    ((hb n).trans (by gcongr; exact le_max_right _ _))

theorem IsGeometricBound.const_mul (ha : IsGeometricBound a) (c : ℝ) :
    IsGeometricBound fun n => c * a n := by
  obtain ⟨C, K, ha⟩ := ha
  refine ⟨|c| * C, K, fun n => ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha n) (abs_nonneg c)

theorem IsGeometricBound.succ (ha : IsGeometricBound a) : IsGeometricBound fun n => a (n + 1) := by
  obtain ⟨C, K, ha⟩ := ha
  refine ⟨C * K, K, fun n => (ha (n + 1)).trans (le_of_eq ?_)⟩
  rw [pow_succ]
  ring

/-- The exponential series of a geometrically bounded sequence converges absolutely. -/
theorem IsGeometricBound.summable_norm (ha : IsGeometricBound a) (x : ℝ) :
    Summable fun n => ‖a n * x ^ n / (n ! : ℝ)‖ := by
  obtain ⟨C, K, hC, hK, ha⟩ := ha.exists_pos
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((Real.summable_pow_div_factorial (K * |x|)).mul_left C)
  rw [norm_div, norm_mul, norm_pow, Real.norm_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_div_assoc', ← mul_assoc]
  gcongr
  exact ha n

theorem IsGeometricBound.summable (ha : IsGeometricBound a) (x : ℝ) :
    Summable fun n => a n * x ^ n / n ! :=
  (ha.summable_norm x).of_norm

@[simp]
theorem poissonAverage_zero (a : ℕ → ℝ) : poissonAverage a 0 = a 0 := by
  rw [poissonAverage, tsum_eq_single 0 fun n hn => by rw [zero_pow hn, mul_zero, zero_div]]
  simp

theorem poissonAverage_add (ha : IsGeometricBound a) (hb : IsGeometricBound b) (x : ℝ) :
    poissonAverage (fun n => a n + b n) x = poissonAverage a x + poissonAverage b x := by
  simp only [poissonAverage, add_mul, add_div]
  rw [(ha.summable x).tsum_add (hb.summable x), mul_add]

theorem poissonAverage_const_mul (c : ℝ) (a : ℕ → ℝ) (x : ℝ) :
    poissonAverage (fun n => c * a n) x = c * poissonAverage a x := by
  simp only [poissonAverage, mul_assoc c, mul_div_assoc, tsum_mul_left]
  ring

theorem poissonAverage_sum {κ : Type*} (s : Finset κ) {a : κ → ℕ → ℝ}
    (ha : ∀ k ∈ s, IsGeometricBound (a k)) (x : ℝ) :
    poissonAverage (fun n => ∑ k ∈ s, a k n) x = ∑ k ∈ s, poissonAverage (a k) x := by
  simp only [poissonAverage, ← Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  rw [Summable.tsum_finsetSum fun k hk => (ha k hk).summable x]

/-- The exponential series may be differentiated term by term. -/
private theorem hasDerivAt_tsum_exponential (ha : IsGeometricBound a) (x : ℝ) :
    HasDerivAt (fun y => ∑' n, a n * y ^ n / n !) (∑' n, a (n + 1) * x ^ n / n !) x := by
  obtain ⟨C, K, hC, hK, h⟩ := ha.exists_pos
  set R := |x| + 1 with hR
  set u : ℕ → ℝ := fun n => Nat.casesOn n 0 fun m => C * K * ((K * R) ^ m / m !) with hu
  set g' : ℕ → ℝ → ℝ := fun n y => a n * (n * y ^ (n - 1)) / n ! with hg'
  have hshift : ∀ (m : ℕ) (y : ℝ), g' (m + 1) y = a (m + 1) * y ^ m / m ! := fun m y => by
    have h1 : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    simp only [hg', Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    field_simp
  have hus : Summable u := by
    refine (summable_nat_add_iff 1).mp ?_
    exact (Real.summable_pow_div_factorial (K * R)).mul_left (C * K)
  have hx : x ∈ Metric.ball (0 : ℝ) R := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact lt_add_one _
  have h0 : (0 : ℝ) ∈ Metric.ball (0 : ℝ) R := Metric.mem_ball_self (by positivity)
  have hd := hasDerivAt_tsum_of_isPreconnected (u := u) (g := fun n y => a n * y ^ n / n !)
    (g' := g') (t := Metric.ball 0 R) (y₀ := 0) (y := x) hus Metric.isOpen_ball
    (convex_ball _ _).isPreconnected
    (fun n y _ => ((hasDerivAt_pow n y).const_mul (a n)).div_const _)
    (fun n y hy => by
      cases n with
      | zero => simp [hg', hu]
      | succ m =>
        rw [mem_ball_zero_iff] at hy
        rw [hshift, norm_div, norm_mul, norm_pow, Real.norm_natCast, Real.norm_eq_abs]
        refine (div_le_div_of_nonneg_right (mul_le_mul (h (m + 1))
          (pow_le_pow_left₀ (norm_nonneg _) hy.le m) (pow_nonneg (norm_nonneg _) _)
          (mul_nonneg hC (pow_nonneg hK _))) (Nat.cast_nonneg _)).trans (le_of_eq ?_)
        simp only [hu]
        rw [mul_pow, pow_succ]
        ring)
    h0 (ha.summable 0) hx
  have hsum : Summable fun n => g' n x := by
    refine (summable_nat_add_iff 1).mp ?_
    simp only [hshift]
    exact ha.succ.summable x
  have e : ∑' n, g' n x = ∑' n, a (n + 1) * x ^ n / n ! := by
    rw [hsum.tsum_eq_zero_add]
    simp only [hshift]
    simp [hg']
  rwa [e] at hd

/-- **The derivative of a Poisson average** is the average of the differences. -/
theorem hasDerivAt_poissonAverage (ha : IsGeometricBound a) (x : ℝ) :
    HasDerivAt (poissonAverage a)
      (poissonAverage (fun n => a (n + 1)) x - poissonAverage a x) x := by
  have h := ((hasDerivAt_neg x).exp).mul (hasDerivAt_tsum_exponential ha x)
  refine h.congr_deriv ?_
  unfold poissonAverage
  ring

/-- **Pascal's rule** for binomial means. -/
theorem binomialMix_succ (q : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    binomialMix q a (n + 1)
      = (1 - q) * binomialMix q a n + q * binomialMix q (fun k => a (k + 1)) n := by
  unfold binomialMix
  rw [Finset.sum_choose_succ_mul (fun k m => q ^ k * (1 - q) ^ m * a k), Finset.mul_sum,
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Nat.succ_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), pow_succ]
    ring
  · exact Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring

/-- **Thinning of a Poisson distribution.** -/
theorem poissonAverage_binomialMix (ha : IsGeometricBound a) (q x : ℝ) :
    poissonAverage (binomialMix q a) x = poissonAverage a (q * x) := by
  have hone : IsGeometricBound fun _ => (1 : ℝ) := ⟨1, 1, fun n => by simp⟩
  have h1 := ha.summable_norm (q * x)
  have h2 : Summable fun n => ‖((1 - q) * x) ^ n / (n ! : ℝ)‖ := by
    simpa using hone.summable_norm ((1 - q) * x)
  have h3 : ∑' n, ((1 - q) * x) ^ n / (n ! : ℝ) = exp ((1 - q) * x) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hterm : ∀ n, ∑ k ∈ Finset.range (n + 1),
      a k * (q * x) ^ k / k ! * (((1 - q) * x) ^ (n - k) / (n - k)!)
        = binomialMix q a n * x ^ n / n ! := fun n => by
    rw [binomialMix, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hx : x ^ n = x ^ k * x ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hk']
    have e1 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have e2 : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
    have e3 : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [Nat.cast_choose ℝ hk', hx, mul_pow, mul_pow]
    field_simp
  have h := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm h1 h2
  simp only [hterm, h3] at h
  unfold poissonAverage
  rw [← h, mul_comm (∑' n, a n * (q * x) ^ n / n !), ← mul_assoc, ← exp_add]
  congr 2
  ring

end PhysicsMath.Mathematics
