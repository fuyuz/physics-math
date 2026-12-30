module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Power series with coefficients `a n / n!` where `a` grows at most geometrically

If `|a n| ≤ C K^n`, the series `∑ z^n/n! a n` converges for every real `z` and may be
differentiated term by term: the derivative is the series of the shifted sequence.

## Main results
- `summable_pow_div_factorial_mul`
- `hasDerivAt_tsum_pow_div_factorial_mul`
- `integral_tsum_pow_div_factorial_mul`: the series may be integrated term by term
- `tsum_mul_pow_div_factorial_mul`: `∑ n z^n/n! a n = z ∑ z^n/n! a (n+1)`
- `tsum_pow_div_factorial_mul_sum_choose`: a series over `n` of sums over the splittings
  `n = k + m` is a double series
-/

@[expose] public section

open Nat MeasureTheory

namespace PhysicsMath.Mathematics

variable {a : ℕ → ℝ} {C K : ℝ}

private theorem norm_term_le (h : ∀ n, |a n| ≤ C * K ^ n) {x r : ℝ} (hx : |x| ≤ r) (n : ℕ) :
    ‖x ^ n / n ! * a n‖ ≤ C * ((r * |K|) ^ n / n !) := by
  have hr : 0 ≤ r := (abs_nonneg x).trans hx
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (h 0)
  have ha : |a n| ≤ C * |K| ^ n :=
    (h n).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_pow K n).le) hC)
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, mul_pow]
  calc |x| ^ n / n ! * |a n| ≤ r ^ n / n ! * (C * |K| ^ n) := by gcongr
    _ = C * (r ^ n * |K| ^ n / n !) := by ring

/-- The series `∑ z^n/n! a n` converges absolutely. -/
theorem summable_pow_div_factorial_mul (h : ∀ n, |a n| ≤ C * K ^ n) (z : ℝ) :
    Summable fun n => z ^ n / n ! * a n :=
  .of_norm_bounded ((Real.summable_pow_div_factorial (|z| * |K|)).mul_left C)
    (norm_term_le h le_rfl)

/-- **Differentiation term by term**: `d/dz ∑ z^n/n! a n = ∑ z^n/n! a (n+1)`. -/
theorem hasDerivAt_tsum_pow_div_factorial_mul (h : ∀ n, |a n| ≤ C * K ^ n) (z : ℝ) :
    HasDerivAt (fun x => ∑' n, x ^ n / n ! * a n) (∑' n, z ^ n / n ! * a (n + 1)) z := by
  set r := |z| + 1 with hr
  have hz : z ∈ Metric.ball (0 : ℝ) r := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, hr]; exact lt_add_one _
  -- the term of index `0` is constant, so the derivative starts at the index `1`
  have hsplit : (fun x => ∑' n, x ^ n / n ! * a n)
      = fun x => a 0 + ∑' n, x ^ (n + 1) / (n + 1)! * a (n + 1) := by
    funext x
    rw [(summable_pow_div_factorial_mul h x).tsum_eq_zero_add]
    simp
  rw [hsplit]
  refine HasDerivAt.const_add _ ?_
  refine hasDerivAt_tsum_of_isPreconnected
    (u := fun n => C * |K| * ((r * |K|) ^ n / n !)) (t := Metric.ball (0 : ℝ) r)
    (g' := fun n x => x ^ n / n ! * a (n + 1))
    ((Real.summable_pow_div_factorial (r * |K|)).mul_left _) Metric.isOpen_ball
    (convex_ball _ _).isPreconnected (fun n x _ => ?_) (fun n x hx => ?_) hz ?_ hz
  · refine (((hasDerivAt_pow (n + 1) x).div_const _).mul_const _).congr_deriv ?_
    rw [Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast
    field_simp
  · have hx' : |x| ≤ r := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hx; exact hx.le
    have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (h 0)
    have hm : ∀ m, |a (m + 1)| ≤ C * |K| * |K| ^ m := fun m => by
      refine (h (m + 1)).trans ?_
      have : K ^ (m + 1) ≤ |K| ^ (m + 1) := by
        rw [← abs_pow]; exact le_abs_self _
      exact (mul_le_mul_of_nonneg_left this hC).trans_eq (by rw [pow_succ]; ring)
    exact (norm_term_le hm hx' n).trans_eq (by rw [abs_abs])
  · exact ((summable_pow_div_factorial_mul h z).comp_injective (add_left_injective 1))

/-- The series of functions with a uniform bound may be integrated term by term. -/
theorem integral_tsum_pow_div_factorial_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (h : ∀ n t, |f n t| ≤ C * K ^ n) (z : ℝ) :
    ∫ t, ∑' n, z ^ n / n ! * f n t ∂μ = ∑' n, z ^ n / n ! * ∫ t, f n t ∂μ := by
  have hb : ∀ n t, ‖z ^ n / n ! * f n t‖ ≤ C * ((|z| * |K|) ^ n / n !) := fun n t =>
    norm_term_le (a := fun n => f n t) (fun n => h n t) le_rfl n
  have hi : ∀ n, Integrable (fun t => z ^ n / n ! * f n t) μ := fun n =>
    .of_bound ((hf n).const_mul _) _ (ae_of_all _ (hb n))
  rw [← integral_tsum_of_summable_integral_norm hi]
  · simp only [integral_const_mul]
  · refine .of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _) (fun n => ?_)
      (((Real.summable_pow_div_factorial (|z| * |K|)).mul_left C).mul_right (μ.real Set.univ))
    refine (integral_mono (hi n).norm (integrable_const _) (hb n)).trans_eq ?_
    rw [integral_const, smul_eq_mul, mul_comm]

/-- `∑ n z^n/n! a n = z ∑ z^n/n! a (n+1)`. -/
theorem tsum_mul_pow_div_factorial_mul (h : ∀ n, |a n| ≤ C * K ^ n) (z : ℝ) :
    ∑' n : ℕ, n * (z ^ n / n ! * a n) = z * ∑' n, z ^ n / n ! * a (n + 1) := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (h 0)
  have hterm : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * (z ^ (n + 1) / (n + 1)! * a (n + 1))
      = z * (z ^ n / n ! * a (n + 1)) := fun n => by
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
  have h' : ∀ n, |a (n + 1)| ≤ C * |K| * |K| ^ n := fun n => by
    refine (h (n + 1)).trans ?_
    have : K ^ (n + 1) ≤ |K| ^ (n + 1) := by
      rw [← abs_pow]; exact le_abs_self _
    exact (mul_le_mul_of_nonneg_left this hC).trans_eq (by rw [pow_succ]; ring)
  have hs : Summable fun n : ℕ => (n : ℝ) * (z ^ n / n ! * a n) := by
    rw [← summable_nat_add_iff 1]
    simp only [hterm]
    exact (summable_pow_div_factorial_mul h' z).mul_left z
  rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
  simp only [hterm, Nat.cast_zero, zero_mul, zero_add]

/-- **The product of exponential generating functions**: summing over `n` and the splittings of
`n` particles into `k` and `n - k` is summing over both numbers independently. -/
theorem tsum_pow_div_factorial_mul_sum_choose {a : ℕ → ℕ → ℝ} {L : ℝ}
    (h : ∀ k m, |a k m| ≤ C * K ^ k * L ^ m) (z : ℝ) :
    ∑' n, z ^ n / n ! * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a k (n - k)
      = ∑' k, z ^ k / k ! * ∑' m, z ^ m / m ! * a k m := by
  set T : ℕ × ℕ → ℝ := fun p => z ^ p.1 / p.1 ! * (z ^ p.2 / p.2 ! * a p.1 p.2) with hT
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (h 0 0)
  have hsT : Summable T := by
    have hb : ∀ p, ‖T p‖
        ≤ C * ((|z| * |K|) ^ p.1 / p.1 !) * ((|z| * |L|) ^ p.2 / p.2 !) := fun p => by
      have ha : |a p.1 p.2| ≤ C * |K| ^ p.1 * |L| ^ p.2 := by
        have := (h p.1 p.2).trans (le_abs_self _)
        rwa [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg hC] at this
      simp only [hT, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
      calc |z| ^ p.1 / p.1 ! * (|z| ^ p.2 / p.2 ! * |a p.1 p.2|)
          ≤ |z| ^ p.1 / p.1 ! * (|z| ^ p.2 / p.2 ! * (C * |K| ^ p.1 * |L| ^ p.2)) := by gcongr
        _ = _ := by rw [mul_pow, mul_pow]; ring
    exact .of_norm_bounded (((Real.summable_pow_div_factorial (|z| * |K|)).mul_left C).mul_of_nonneg
      (Real.summable_pow_div_factorial (|z| * |L|)) (fun _ => by positivity)
      fun _ => by positivity) hb
  have h1 : ∀ n : ℕ, z ^ n / n ! * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a k (n - k)
      = ∑ p ∈ Finset.antidiagonal n, T p := fun n => by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have h3 : (n.choose k : ℝ) = n ! / (k ! * (n - k)!) := Nat.cast_choose ℝ hk'
    have h4 : z ^ n = z ^ k * z ^ (n - k) := (pow_mul_pow_sub z hk').symm
    have h5 : (n ! : ℝ) ≠ 0 := by positivity
    simp only [hT]
    rw [h3, h4]
    field_simp
  have h2 : ∑' n, ∑ p ∈ Finset.antidiagonal n, T p = ∑' p, T p := by
    have h3 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).summable_iff.2 hsT
    rw [← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq T]
    refine Eq.trans ?_ (h3.tsum_sigma' fun _ => (hasSum_fintype _).summable).symm
    refine tsum_congr fun n => ?_
    rw [tsum_fintype, ← Finset.sum_coe_sort (Finset.antidiagonal n) T]
    rfl
  rw [tsum_congr h1, h2, hsT.tsum_prod]
  exact tsum_congr fun k => by simp only [hT, tsum_mul_left]

end PhysicsMath.Mathematics
