module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# The mean of the discrete Gaussian

The integers with the weights `exp (-a (n - x)²)`, `a > 0`, and their mean value as a function of
the centre `x`.

## Main results
- `discreteGaussianMean_add_one`, `discreteGaussianMean_neg`: the mean follows shifts of the
  centre by integers and is odd
- `monotone_discreteGaussianMean`: it does not decrease when the centre grows
- `discreteGaussianMean_intCast`, `discreteGaussianMean_add_half`: it equals `x` for integer and
  half-integer `x`
- `tendsto_discreteGaussianMean_atTop`: for `a → ∞` it tends to the integer nearest to `x`
-/

@[expose] public section

open Real Filter
open scoped Topology

namespace PhysicsMath.Mathematics

variable {a x y : ℝ}

/-- The weight `exp (-a (n - x)²)` of the integer `n`. -/
noncomputable def discreteGaussianWeight (a x : ℝ) (n : ℤ) : ℝ := exp (-a * (n - x) ^ 2)

/-- The mean value of `n` with the weights `exp (-a (n - x)²)`. -/
noncomputable def discreteGaussianMean (a x : ℝ) : ℝ :=
  (∑' n : ℤ, n * discreteGaussianWeight a x n) / ∑' n : ℤ, discreteGaussianWeight a x n

theorem discreteGaussianWeight_pos (a x : ℝ) (n : ℤ) : 0 < discreteGaussianWeight a x n :=
  exp_pos _

theorem summable_pow_mul_discreteGaussianWeight (ha : 0 < a) (x : ℝ) (k : ℕ) :
    Summable fun n : ℤ => |(n : ℝ)| ^ k * discreteGaussianWeight a x n := by
  have h := summable_pow_mul_jacobiTheta₂_term_bound (a * |x| / π) (T := a / π)
    (div_pos ha pi_pos) k
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) h
  · exact mul_nonneg (pow_nonneg (abs_nonneg _) _) (exp_pos _).le
  rw [Int.cast_abs]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (pow_nonneg (abs_nonneg _) _)
  have e : -π * (a / π * (n : ℝ) ^ 2 - 2 * (a * |x| / π) * |(n : ℝ)|)
      = -a * (n : ℝ) ^ 2 + 2 * a * (|x| * |(n : ℝ)|) := by
    have := pi_ne_zero
    field_simp
    ring
  have h1 : x * (n : ℝ) ≤ |x| * |(n : ℝ)| := (le_abs_self _).trans_eq (abs_mul _ _)
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha.le, mul_nonneg ha.le (sq_nonneg x)]

theorem summable_discreteGaussianWeight (ha : 0 < a) (x : ℝ) :
    Summable (discreteGaussianWeight a x) := by
  simpa using summable_pow_mul_discreteGaussianWeight ha x 0

theorem summable_int_mul_discreteGaussianWeight (ha : 0 < a) (x : ℝ) :
    Summable fun n : ℤ => (n : ℝ) * discreteGaussianWeight a x n := by
  refine Summable.of_norm ((summable_pow_mul_discreteGaussianWeight ha x 1).congr fun n => ?_)
  rw [pow_one, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg
    (discreteGaussianWeight_pos a x n).le]

theorem tsum_discreteGaussianWeight_pos (ha : 0 < a) (x : ℝ) :
    0 < ∑' n : ℤ, discreteGaussianWeight a x n :=
  (summable_discreteGaussianWeight ha x).tsum_pos (fun n => (discreteGaussianWeight_pos a x n).le)
    0 (discreteGaussianWeight_pos a x 0)

/-- **A shift of the centre by an integer** shifts the mean by it. -/
theorem discreteGaussianMean_add_intCast (ha : 0 < a) (x : ℝ) (k : ℤ) :
    discreteGaussianMean a (x + k) = discreteGaussianMean a x + k := by
  have hw : ∀ n : ℤ, discreteGaussianWeight a (x + k) (n + k) = discreteGaussianWeight a x n :=
    fun n => by
      rw [discreteGaussianWeight, discreteGaussianWeight, Int.cast_add, add_sub_add_right_eq_sub]
  have h0 : ∑' n : ℤ, discreteGaussianWeight a (x + k) n
      = ∑' n : ℤ, discreteGaussianWeight a x n := by
    rw [← (Equiv.addRight k).tsum_eq (discreteGaussianWeight a (x + k))]
    exact tsum_congr hw
  have h1 : ∑' n : ℤ, (n : ℝ) * discreteGaussianWeight a (x + k) n
      = (∑' n : ℤ, (n : ℝ) * discreteGaussianWeight a x n)
        + k * ∑' n : ℤ, discreteGaussianWeight a x n := by
    rw [← (Equiv.addRight k).tsum_eq fun n : ℤ => (n : ℝ) * discreteGaussianWeight a (x + k) n,
      ← tsum_mul_left, ← (summable_int_mul_discreteGaussianWeight ha x).tsum_add
        ((summable_discreteGaussianWeight ha x).mul_left _)]
    refine tsum_congr fun n => ?_
    rw [Equiv.coe_addRight, hw, Int.cast_add, add_mul]
  rw [discreteGaussianMean, discreteGaussianMean, h0, h1, add_div,
    mul_div_cancel_right₀ _ (tsum_discreteGaussianWeight_pos ha x).ne']

theorem discreteGaussianMean_add_one (ha : 0 < a) (x : ℝ) :
    discreteGaussianMean a (x + 1) = discreteGaussianMean a x + 1 := by
  simpa using discreteGaussianMean_add_intCast ha x 1

/-- The mean is an odd function of the centre. -/
theorem discreteGaussianMean_neg (a x : ℝ) :
    discreteGaussianMean a (-x) = -discreteGaussianMean a x := by
  have hw : ∀ n : ℤ, discreteGaussianWeight a (-x) (-n) = discreteGaussianWeight a x n :=
    fun n => by
      rw [discreteGaussianWeight, discreteGaussianWeight, Int.cast_neg, ← neg_sub', neg_sq]
  have h0 : ∑' n : ℤ, discreteGaussianWeight a (-x) n
      = ∑' n : ℤ, discreteGaussianWeight a x n := by
    rw [← (Equiv.neg ℤ).tsum_eq (discreteGaussianWeight a (-x))]
    exact tsum_congr hw
  have h1 : ∑' n : ℤ, (n : ℝ) * discreteGaussianWeight a (-x) n
      = -∑' n : ℤ, (n : ℝ) * discreteGaussianWeight a x n := by
    rw [← (Equiv.neg ℤ).tsum_eq fun n : ℤ => (n : ℝ) * discreteGaussianWeight a (-x) n,
      ← tsum_neg]
    refine tsum_congr fun n => ?_
    rw [Equiv.neg_apply, hw, Int.cast_neg, neg_mul]
  rw [discreteGaussianMean, discreteGaussianMean, h0, h1, neg_div]

theorem discreteGaussianMean_zero (a : ℝ) : discreteGaussianMean a 0 = 0 := by
  have h := discreteGaussianMean_neg a 0
  rw [neg_zero] at h
  linarith

theorem discreteGaussianMean_intCast (ha : 0 < a) (k : ℤ) : discreteGaussianMean a k = k := by
  have h := discreteGaussianMean_add_intCast ha 0 k
  rwa [zero_add, discreteGaussianMean_zero, zero_add] at h

theorem discreteGaussianMean_add_half (ha : 0 < a) (k : ℤ) :
    discreteGaussianMean a (k + 1 / 2) = k + 1 / 2 := by
  have h := discreteGaussianMean_add_one ha (-(1 / 2))
  rw [discreteGaussianMean_neg, show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring] at h
  rw [add_comm (k : ℝ), discreteGaussianMean_add_intCast ha]
  linarith

private theorem weight_mul_nonneg (ha : 0 ≤ a) (hxy : x ≤ y) (n m : ℤ) :
    0 ≤ ((n : ℝ) - m) * (discreteGaussianWeight a y n * discreteGaussianWeight a x m
      - discreteGaussianWeight a x n * discreteGaussianWeight a y m) := by
  simp only [discreteGaussianWeight, ← exp_add]
  have h : -a * ((n : ℝ) - x) ^ 2 + -a * ((m : ℝ) - y) ^ 2 + 2 * a * (y - x) * (n - m)
      = -a * ((n : ℝ) - y) ^ 2 + -a * ((m : ℝ) - x) ^ 2 := by ring
  have h2 : 0 ≤ 2 * a * (y - x) := mul_nonneg (by positivity) (sub_nonneg.2 hxy)
  rcases le_total (m : ℝ) n with hmn | hmn
  · refine mul_nonneg (sub_nonneg.2 hmn) (sub_nonneg.2 (exp_le_exp.2 ?_))
    rw [← h]
    exact le_add_of_nonneg_right (mul_nonneg h2 (sub_nonneg.2 hmn))
  · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hmn) (sub_nonpos.2 (exp_le_exp.2 ?_))
    rw [← h]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos h2 (sub_nonpos.2 hmn))

/-- Two products of series compared by their symmetrized terms. -/
private theorem tsum_mul_tsum_le_of_symm {f g F G : ℤ → ℝ} (hf : Summable fun n => ‖f n‖)
    (hg : Summable fun n => ‖g n‖) (hF : Summable fun n => ‖F n‖) (hG : Summable fun n => ‖G n‖)
    (h : ∀ n m, 0 ≤ (f n * g m - F n * G m) + (f m * g n - F m * G n)) :
    (∑' n, F n) * ∑' n, G n ≤ (∑' n, f n) * ∑' n, g n := by
  have h1 : Summable fun p : ℤ × ℤ => f p.1 * g p.2 := summable_mul_of_summable_norm hf hg
  have h2 : Summable fun p : ℤ × ℤ => F p.1 * G p.2 := summable_mul_of_summable_norm hF hG
  have h3 := h1.sub h2
  have h4 : Summable fun p : ℤ × ℤ => f p.2 * g p.1 - F p.2 * G p.1 :=
    h3.comp_injective (Equiv.prodComm ℤ ℤ).injective
  have h5 : ∑' p : ℤ × ℤ, (f p.2 * g p.1 - F p.2 * G p.1)
      = ∑' p : ℤ × ℤ, (f p.1 * g p.2 - F p.1 * G p.2) :=
    (Equiv.prodComm ℤ ℤ).tsum_eq fun p : ℤ × ℤ => f p.1 * g p.2 - F p.1 * G p.2
  have h6 : 0 ≤ ∑' p : ℤ × ℤ,
      ((f p.1 * g p.2 - F p.1 * G p.2) + (f p.2 * g p.1 - F p.2 * G p.1)) :=
    tsum_nonneg fun p => h p.1 p.2
  rw [h3.tsum_add h4, h5, h1.tsum_sub h2,
    ← hf.of_norm.tsum_mul_tsum hg.of_norm h1, ← hF.of_norm.tsum_mul_tsum hG.of_norm h2] at h6
  linarith

/-- **The mean does not decrease** when the centre grows. -/
theorem monotone_discreteGaussianMean (ha : 0 < a) : Monotone (discreteGaussianMean a) := by
  intro x y hxy
  rw [discreteGaussianMean, discreteGaussianMean, div_le_div_iff₀
    (tsum_discreteGaussianWeight_pos ha x) (tsum_discreteGaussianWeight_pos ha y)]
  refine tsum_mul_tsum_le_of_symm (summable_int_mul_discreteGaussianWeight ha y).norm
    (summable_discreteGaussianWeight ha x).norm (summable_int_mul_discreteGaussianWeight ha x).norm
    (summable_discreteGaussianWeight ha y).norm fun n m => ?_
  exact (weight_mul_nonneg ha.le hxy n m).trans_eq (by ring)

/-- The mean tends to `0` for `a → ∞` if the centre is closer to `0` than to `±1`. -/
private theorem tendsto_mean_near_zero (hx : |x| < 1 / 2) :
    Tendsto (fun a => discreteGaussianMean a x) atTop (𝓝 0) := by
  have hpos : ∀ n : ℤ, n ≠ 0 → 0 < (n : ℝ) * (n - 2 * x) := fun n hn => by
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have h2 : (n : ℝ) * x ≤ |(n : ℝ)| * |x| := (le_abs_self _).trans_eq (abs_mul _ _)
    nlinarith [sq_abs (n : ℝ), mul_le_mul_of_nonneg_left hx.le (abs_nonneg (n : ℝ))]
  have hfac : ∀ a (n : ℤ), discreteGaussianWeight a x n
      = exp (-a * x ^ 2) * exp (-a * ((n : ℝ) * (n - 2 * x))) := fun a n => by
    rw [discreteGaussianWeight, ← exp_add]
    congr 1
    ring
  have hlim : ∀ (k : ℕ) (n : ℤ), Tendsto (fun a => (n : ℝ) ^ k * exp (-a * ((n : ℝ) * (n - 2 * x))))
      atTop (𝓝 ((n : ℝ) ^ k * if n = 0 then 1 else 0)) := fun k n => by
    refine Tendsto.const_mul _ ?_
    split_ifs with hn
    · simp [hn]
    refine tendsto_exp_atBot.comp ?_
    simp only [neg_mul, tendsto_neg_atBot_iff]
    exact tendsto_id.atTop_mul_const (hpos n hn)
  have hsum : ∀ k : ℕ, Tendsto (fun a => ∑' n : ℤ, (n : ℝ) ^ k * exp (-a * ((n : ℝ) * (n - 2 * x))))
      atTop (𝓝 (∑' n : ℤ, (n : ℝ) ^ k * if n = 0 then 1 else 0)) := fun k => by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun n : ℤ => exp (1 * x ^ 2) * (|(n : ℝ)| ^ k * discreteGaussianWeight 1 x n))
      ((summable_pow_mul_discreteGaussianWeight one_pos x k).mul_left _) (hlim k) ?_
    filter_upwards [eventually_ge_atTop 1] with a ha n
    have e : exp (1 * x ^ 2) * (|(n : ℝ)| ^ k * discreteGaussianWeight 1 x n)
        = |(n : ℝ)| ^ k * exp (-1 * ((n : ℝ) * (n - 2 * x))) := by
      have h0 : exp (1 * x ^ 2) * exp (-1 * x ^ 2) = 1 := by
        rw [← exp_add, show 1 * x ^ 2 + -1 * x ^ 2 = 0 by ring, exp_zero]
      rw [hfac 1]
      linear_combination (|(n : ℝ)| ^ k * exp (-1 * ((n : ℝ) * (n - 2 * x)))) * h0
    rw [e, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (exp_pos _).le]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (pow_nonneg (abs_nonneg _) _)
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    exact mul_le_mul_of_nonneg_right (neg_le_neg ha) (hpos n hn).le
  have h0 : ∑' n : ℤ, ((n : ℝ) ^ 0 * if n = 0 then 1 else 0) = 1 := by
    simp [tsum_ite_eq]
  have h1 : ∑' n : ℤ, ((n : ℝ) ^ 1 * if n = 0 then 1 else 0) = 0 := by
    rw [← tsum_zero (β := ℤ) (α := ℝ)]
    exact tsum_congr fun n => by split_ifs with h <;> simp [h]
  have h := (hsum 1).div (hsum 0) (by rw [h0]; exact one_ne_zero)
  rw [h0, h1, zero_div] at h
  refine h.congr fun a => ?_
  simp only [discreteGaussianMean, hfac, pow_one, pow_zero, one_mul, Pi.div_apply,
    mul_left_comm _ (exp (-a * x ^ 2)), tsum_mul_left]
  rw [mul_div_mul_left _ _ (exp_pos _).ne']

/-- **For `a → ∞` the mean tends to the integer nearest to the centre**, if it is unique. -/
theorem tendsto_discreteGaussianMean_atTop {k : ℤ} (hx : |x - k| < 1 / 2) :
    Tendsto (fun a => discreteGaussianMean a x) atTop (𝓝 k) := by
  have h := (tendsto_mean_near_zero hx).add_const (k : ℝ)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  rw [← discreteGaussianMean_add_intCast ha, sub_add_cancel]

end PhysicsMath.Mathematics
