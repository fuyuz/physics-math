module

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import PhysicsMath.Mathematics.LegendrePolynomials

/-!
# The generating function of the Legendre polynomials

For `|x| ≤ 1` and `|t| < 1`, `∑ P_l(x) t^l = (1 - 2xt + t²)^{-1/2}`, and `|P_l(x)| ≤ 1`. Pure
mathematics.

With `x = Re w`, `|w| = 1`, the right side is the product of the binomial series of
`(1 - tw)^{-1/2}` and `(1 - t w̄)^{-1/2}`, whose Cauchy product has coefficients of modulus at most
one. They are the Legendre polynomials, as a rearrangement for small `t` shows.

## Main results
- `eval_legendrePoly_eq_sum`, `eval_legendrePoly_one`, `eval_legendrePoly_two`
- `hasSum_legendrePoly_mul_pow`
- `abs_eval_legendrePoly_le_one`

## References
- E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, ch. XV
-/

@[expose] public section

open Polynomial Complex
open scoped ComplexConjugate

namespace PhysicsMath.Mathematics

/-- Coefficients of a real power series that vanishes near `0` are zero. -/
theorem eq_zero_of_hasSum_mul_pow_zero {d : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t : ℝ, |t| < δ → HasSum (fun n => d n * t ^ n) 0) : d = 0 := by
  have hf : HasFPowerSeriesAt (0 : ℝ → ℝ) (FormalMultilinearSeries.ofScalars ℝ d) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
    simpa [FormalMultilinearSeries.coeff_ofScalars, mul_comm] using h t ht
  have h0 := hf.eq_zero
  exact (FormalMultilinearSeries.ofScalars_series_eq_zero ℝ).1 h0

/-- The coefficient `C(2n,n)/4ⁿ` of `(1 - z)^{-1/2}`. -/
private noncomputable def a (n : ℕ) : ℝ := n.centralBinom / 4 ^ n

private theorem a_nonneg (n : ℕ) : 0 ≤ a n := by
  unfold a
  positivity

private theorem a_le_one (n : ℕ) : a n ≤ 1 := by
  rw [a, div_le_one (by positivity)]
  have : n.centralBinom ≤ 4 ^ n := by
    rw [Nat.centralBinom_eq_two_mul_choose, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact Nat.choose_le_two_pow _ _
  exact_mod_cast this

private theorem choose_half (n : ℕ) : Ring.choose ((2 : ℂ)⁻¹ + n - 1) n = (a n : ℂ) := by
  have key : ∀ n : ℕ, (ascPochhammer ℕ n).smeval (2 : ℂ)⁻¹ = n.factorial * (a n : ℂ) := by
    intro n
    induction n with
    | zero => simp [a]
    | succ n ih =>
      have h : ((n + 1).centralBinom : ℂ) * (n + 1) = 2 * (2 * n + 1) * n.centralBinom := by
        have := congrArg (Nat.cast (R := ℂ)) (Nat.succ_mul_centralBinom_succ n)
        push_cast at this
        linear_combination this
      have e : (a (n + 1) : ℂ) * (n + 1) = a n * (n + 2⁻¹) := by
        simp only [a]
        push_cast
        rw [pow_succ]
        field_simp
        linear_combination 2 * h
      rw [ascPochhammer_succ_right, Polynomial.smeval_mul, ih, Polynomial.smeval_add,
        Polynomial.smeval_X, Polynomial.smeval_natCast, Nat.factorial_succ]
      simp only [pow_one, pow_zero, nsmul_eq_mul, mul_one]
      push_cast
      linear_combination -(n.factorial : ℂ) * e
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (2 : ℂ)⁻¹ n
  rw [key, nsmul_eq_mul] at h
  rw [← Ring.multichoose_eq]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero) h

private theorem summable_norm_a {z : ℂ} (hz : ‖z‖ < 1) : Summable fun n => ‖(a n : ℂ) * z ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one (norm_nonneg z) hz)
  rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (a_nonneg n)]
  exact mul_le_of_le_one_left (by positivity) (a_le_one n)

private theorem hasSum_a {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => (a n : ℂ) * z ^ n) (1 / (1 - z) ^ (2 : ℂ)⁻¹) := by
  have h := (one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (2 : ℂ)⁻¹).hasSum (y := z)
    (by
      rw [← ENNReal.ofReal_one, Metric.eball_ofReal, mem_ball_zero_iff]
      exact hz)
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, choose_half, smul_eq_mul, zero_add]
    using h

/-- The coefficient of `t^l` in `(1 - tw)^{-1/2} (1 - t w̄)^{-1/2}`. -/
private noncomputable def c (w : ℂ) (l : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (l + 1), (a k : ℂ) * w ^ k * ((a (l - k) : ℂ) * conj w ^ (l - k))

private theorem hasSum_c {w : ℂ} (hw : ‖w‖ = 1) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun l => c w l * (t : ℂ) ^ l)
      ((1 / (1 - t * w) ^ (2 : ℂ)⁻¹) * (1 / (1 - t * conj w) ^ (2 : ℂ)⁻¹)) := by
  have h1 : ‖(t : ℂ) * w‖ < 1 := by
    rwa [norm_mul, hw, mul_one, norm_real, Real.norm_eq_abs]
  have h2 : ‖(t : ℂ) * conj w‖ < 1 := by
    rwa [norm_mul, RCLike.norm_conj, hw, mul_one, norm_real, Real.norm_eq_abs]
  have h := hasSum_sum_range_mul_of_summable_norm (summable_norm_a h1) (summable_norm_a h2)
  rw [(hasSum_a h1).tsum_eq, (hasSum_a h2).tsum_eq] at h
  refine h.congr_fun fun l => ?_
  rw [c, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have e : (t : ℂ) ^ l = (t : ℂ) ^ k * (t : ℂ) ^ (l - k) := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
  rw [e, mul_pow, mul_pow]
  ring

/-- `∑_{k ≤ l} a_k a_{l-k} = 1`, the coefficients of `1/(1 - t)`. -/
private theorem sum_a_mul_a (l : ℕ) : ∑ k ∈ Finset.range (l + 1), a k * a (l - k) = 1 := by
  have h : (fun l => ∑ k ∈ Finset.range (l + 1), a k * a (l - k) - 1) = 0 := by
    refine eq_zero_of_hasSum_mul_pow_zero one_pos fun t ht => ?_
    have h1 := hasSum_c (w := 1) norm_one ht
    have h2 := hasSum_geometric_of_abs_lt_one ht
    have e : (1 / (1 - (t : ℂ) * 1) ^ (2 : ℂ)⁻¹) * (1 / (1 - (t : ℂ) * conj 1) ^ (2 : ℂ)⁻¹)
        = (((1 - t)⁻¹ : ℝ) : ℂ) := by
      rw [map_one, mul_one, div_mul_div_comm, one_mul, ← sq, cpow_ofNat_inv_pow, one_div]
      push_cast
      ring
    rw [e] at h1
    have h3 : HasSum (fun l => (∑ k ∈ Finset.range (l + 1), a k * a (l - k)) * t ^ l)
        (1 - t)⁻¹ := by
      refine hasSum_ofReal.1 (h1.congr_fun fun l => ?_)
      simp [c]
    simpa only [sub_mul, one_mul, sub_self] using h3.sub h2
  exact sub_eq_zero.1 (congrFun h l)

private theorem norm_c_le {w : ℂ} (hw : ‖w‖ = 1) (l : ℕ) : ‖c w l‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans (le_of_eq_of_le (Finset.sum_congr rfl fun k _ => ?_)
    (sum_a_mul_a l).le)
  simp only [norm_mul, norm_pow, RCLike.norm_conj, hw, one_pow, mul_one, norm_real,
    Real.norm_of_nonneg (a_nonneg _)]

private theorem product_eq_inv_sqrt {w : ℂ} (hw : ‖w‖ = 1) {t : ℝ} (ht : |t| < 1) :
    (1 / (1 - t * w) ^ (2 : ℂ)⁻¹) * (1 / (1 - t * conj w) ^ (2 : ℂ)⁻¹)
      = (((√(1 - 2 * w.re * t + t ^ 2))⁻¹ : ℝ) : ℂ) := by
  set z := 1 - (t : ℂ) * w with hz
  have hz' : 1 - (t : ℂ) * conj w = conj z := by simp [hz]
  have hre : 0 < z.re := by
    have h : |t * w.re| < 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg t) (hw ▸ abs_re_le_norm w)).trans_lt ht
    simp only [hz, sub_re, one_re, re_ofReal_mul, sub_pos]
    exact (le_abs_self _).trans_lt h
  have harg : z.arg ≠ Real.pi := fun h => (arg_eq_pi_iff.1 h).1.not_gt hre
  have e : (conj z) ^ (2 : ℂ)⁻¹ = conj (z ^ (2 : ℂ)⁻¹) := by
    rw [conj_cpow _ _ harg, map_inv₀, map_ofNat]
  have hn : normSq (z ^ (2 : ℂ)⁻¹) = ‖z‖ := by
    rw [normSq_eq_norm_sq, ← norm_pow, cpow_ofNat_inv_pow]
  have hz2 : ‖z‖ = √(1 - 2 * w.re * t + t ^ 2) := by
    have h1 : w.re * w.re + w.im * w.im = 1 := by
      rw [← normSq_apply, normSq_eq_norm_sq, hw, one_pow]
    rw [norm_def, normSq_apply]
    congr 1
    simp only [hz, sub_re, sub_im, one_re, one_im, re_ofReal_mul, im_ofReal_mul]
    linear_combination t ^ 2 * h1
  rw [hz', e, div_mul_div_comm, one_mul, mul_conj, hn, hz2, one_div, ofReal_inv]

/-- `P_l(x) = ∑_k (-1)^k C(l,k) C(l+k,k) ((1 - x)/2)^k`. -/
theorem eval_legendrePoly_eq_sum (l : ℕ) (x : ℝ) :
    (legendrePoly l).eval x = ∑ k ∈ Finset.range (l + 1),
      (-1) ^ k * (l.choose k) * ((l + k).choose k) * ((1 - x) / 2) ^ k := by
  simp only [legendrePoly, shiftedLegendre, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, map_X, map_C, sum_comp, mul_comp, C_comp, pow_comp, X_comp,
    eval_finsetSum, eval_mul, eval_pow, eval_C, eval_sub, eval_one, eval_X]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show ((l + k).choose k) = (l + k).choose l from (Nat.choose_symm_add).symm,
    show 1 / 2 * (1 - x) = (1 - x) / 2 by ring]
  simp

/-- `P_1(x) = x`. -/
theorem eval_legendrePoly_one (x : ℝ) : (legendrePoly 1).eval x = x := by
  rw [eval_legendrePoly_eq_sum]
  simp [Finset.sum_range_succ]
  ring

/-- `P_2(x) = (3x² - 1)/2`. -/
theorem eval_legendrePoly_two (x : ℝ) : (legendrePoly 2).eval x = (3 * x ^ 2 - 1) / 2 := by
  have h : Nat.choose 4 2 = 6 := by decide
  rw [eval_legendrePoly_eq_sum]
  simp [Finset.sum_range_succ, h]
  ring

theorem eval_legendrePoly_three (x : ℝ) :
    (legendrePoly 3).eval x = (5 * x ^ 3 - 3 * x) / 2 := by
  have h1 : Nat.choose 5 2 = 10 := by decide
  have h2 : Nat.choose 6 3 = 20 := by decide
  rw [eval_legendrePoly_eq_sum]
  simp [Finset.sum_range_succ, h1, h2]
  ring

/-- The generating function for small `t`, by rearranging a double series. -/
private theorem hasSum_legendrePoly_small {x t : ℝ} (hx : |x| ≤ 1) (ht : |t| < 1 / 8) :
    HasSum (fun l => (legendrePoly l).eval x * t ^ l) (√(1 - 2 * x * t + t ^ 2))⁻¹ := by
  set u := (1 - x) / 2 with hu
  have hu0 : 0 ≤ u := by
    have := (abs_le.1 hx).2
    rw [hu]
    linarith
  have hu1 : u ≤ 1 := by
    have := (abs_le.1 hx).1
    rw [hu]
    linarith
  have ht1 : ‖t‖ < 1 := by
    rw [Real.norm_eq_abs]
    linarith
  set F : ℕ × ℕ → ℝ := fun p => (p.1.centralBinom : ℝ) * (-(u * t)) ^ p.1
    * (((p.2 + 2 * p.1).choose (2 * p.1) : ℝ) * t ^ p.2) with hF
  have inner : ∀ (k : ℕ) (r : ℝ), ‖r‖ < 1 → HasSum
      (fun n => ((n + 2 * k).choose (2 * k) : ℝ) * r ^ n) (1 / (1 - r) ^ (2 * k + 1)) :=
    fun k r hr => hasSum_choose_mul_geometric_of_norm_lt_one (2 * k) hr
  -- absolute convergence
  have hs : Summable F := by
    refine Summable.of_norm ?_
    have e : ∀ p : ℕ × ℕ, ‖F p‖ = (p.1.centralBinom : ℝ) * (u * |t|) ^ p.1
        * (((p.2 + 2 * p.1).choose (2 * p.1) : ℝ) * |t| ^ p.2) := fun p => by
      simp only [hF, norm_mul, norm_pow, norm_neg, Real.norm_eq_abs, Nat.abs_cast,
        abs_of_nonneg hu0]
    simp only [e]
    have hta : ‖|t|‖ < 1 := by rwa [Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs]
    set G : ℕ × ℕ → ℝ := fun p => (p.1.centralBinom : ℝ) * (u * |t|) ^ p.1
      * (((p.2 + 2 * p.1).choose (2 * p.1) : ℝ) * |t| ^ p.2) with hG
    have hG0 : 0 ≤ G := fun p => by
      rw [hG]
      positivity
    have fiber : ∀ k, HasSum (fun n => G (k, n))
        ((k.centralBinom : ℝ) * (u * |t|) ^ k * (1 / (1 - |t|) ^ (2 * k + 1))) := fun k => by
      simp only [hG]
      exact (inner k _ hta).mul_left _
    refine (summable_prod_of_nonneg hG0).2 ⟨fun k => (fiber k).summable, ?_⟩
    simp only [fun k => (fiber k).tsum_eq]
    have h1 : 0 < 1 - |t| := by linarith
    set q := 4 * |t| / (1 - |t|) ^ 2 with hq
    have hq1 : q < 1 := by
      rw [hq, div_lt_one (by positivity)]
      nlinarith [abs_nonneg t]
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      ((summable_geometric_of_lt_one (by positivity) hq1).mul_right (1 - |t|)⁻¹)
    have hc : (k.centralBinom : ℝ) ≤ 4 ^ k := by
      have := a_le_one k
      rwa [a, div_le_one (by positivity)] at this
    have e : q ^ k * (1 - |t|)⁻¹ = 4 ^ k * |t| ^ k * (1 / (1 - |t|) ^ (2 * k + 1)) := by
      rw [hq, div_pow, mul_pow, ← pow_mul, pow_succ]
      field_simp
    rw [e]
    have : u * |t| ≤ |t| := mul_le_of_le_one_left (abs_nonneg t) hu1
    gcongr
  -- the sum, first over `n`
  have h1 : 0 < 1 - t := by linarith [le_abs_self t]
  set z := -(4 * u * t) / (1 - t) ^ 2 with hz
  have hz1 : |z| < 1 := by
    rw [hz, abs_div, abs_neg, abs_of_pos (pow_pos h1 2), div_lt_one (pow_pos h1 2), abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 4 * u)]
    have : 4 * u * |t| ≤ 4 * |t| := by
      have := mul_le_mul_of_nonneg_right hu1 (abs_nonneg t)
      linarith
    refine this.trans_lt ?_
    nlinarith [le_abs_self t, neg_abs_le t, abs_nonneg t]
  have hsum : HasSum F ((1 - t)⁻¹ * (1 / (1 - (z : ℂ)) ^ (2 : ℂ)⁻¹).re) := by
    have hz' : ‖(z : ℂ)‖ < 1 := by rwa [norm_real, Real.norm_eq_abs]
    have hre := hasSum_re (hasSum_a hz')
    simp only [← ofReal_pow, ← ofReal_mul, ofReal_re] at hre
    have houter : HasSum (fun k => (k.centralBinom : ℝ) * (-(u * t)) ^ k
        * (1 / (1 - t) ^ (2 * k + 1))) ((1 - t)⁻¹ * (1 / (1 - (z : ℂ)) ^ (2 : ℂ)⁻¹).re) := by
      refine (hre.mul_left _).congr_fun fun k => ?_
      have e : z ^ k = (-(u * t)) ^ k * 4 ^ k / (1 - t) ^ (2 * k) := by
        rw [hz, div_pow, ← mul_pow, pow_mul]
        ring
      rw [a, e, pow_succ]
      field_simp
    have fiber : ∀ k, HasSum (fun n => F (k, n))
        ((k.centralBinom : ℝ) * (-(u * t)) ^ k * (1 / (1 - t) ^ (2 * k + 1))) := fun k => by
      simp only [hF]
      exact (inner k t ht1).mul_left _
    have := hs.hasSum.prod_fiberwise fiber
    rw [← this.unique houter]
    exact hs.hasSum
  -- the value
  have hval : (1 - t)⁻¹ * (1 / (1 - (z : ℂ)) ^ (2 : ℂ)⁻¹).re = (√(1 - 2 * x * t + t ^ 2))⁻¹ := by
    have h2 : 0 ≤ 1 - z := by linarith [le_abs_self z]
    have e : (1 / (1 - (z : ℂ)) ^ (2 : ℂ)⁻¹) = (((√(1 - z))⁻¹ : ℝ) : ℂ) := by
      rw [show (1 - (z : ℂ)) = ((1 - z : ℝ) : ℂ) by push_cast; ring,
        show (2 : ℂ)⁻¹ = (((1 / 2 : ℝ)) : ℂ) by push_cast; ring, ← ofReal_cpow h2,
        ← Real.sqrt_eq_rpow, one_div, ofReal_inv]
    have e2 : 1 - 2 * x * t + t ^ 2 = (1 - t) ^ 2 * (1 - z) := by
      rw [hz, show x = 1 - 2 * u by rw [hu]; ring]
      field_simp
      ring
    rw [e, ofReal_re, e2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1.le, mul_inv]
  rw [hval] at hsum
  -- the sum along the antidiagonals
  have h := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.2 hsum
  refine h.sigma fun l => ?_
  have e : (legendrePoly l).eval x * t ^ l = ∑ p ∈ Finset.antidiagonal l, F p := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, eval_legendrePoly_eq_sum, ← hu,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkl : k ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hc : ((l + k).choose (2 * k) : ℝ) * k.centralBinom
        = (l.choose k) * ((l + k).choose k) := by
      have h := Nat.choose_mul (n := l + k) (k := 2 * k) (s := k) (by omega)
      rw [show l + k - k = l by omega, show 2 * k - k = k by omega,
        ← Nat.centralBinom_eq_two_mul_choose] at h
      rw [mul_comm (l.choose k : ℝ)]
      exact_mod_cast h
    have ht' : t ^ l = t ^ k * t ^ (l - k) := by rw [← pow_add, Nat.add_sub_cancel' hkl]
    simp only [hF]
    rw [show l - k + 2 * k = l + k by omega, ht', show -(u * t) = -1 * u * t by ring, mul_pow,
      mul_pow]
    linear_combination -((-1) ^ k * u ^ k * t ^ k * t ^ (l - k)) * hc
  rw [e, ← Finset.sum_coe_sort]
  exact hasSum_fintype _

/-- `|P_l(x)| ≤ 1` and the generating function. -/
private theorem eval_legendrePoly_eq_c {x : ℝ} (hx : |x| ≤ 1) (l : ℕ) :
    (legendrePoly l).eval x = (c ⟨x, √(1 - x ^ 2)⟩ l).re := by
  set w : ℂ := ⟨x, √(1 - x ^ 2)⟩ with hw
  have hw1 : ‖w‖ = 1 := by
    have h : 0 ≤ 1 - x ^ 2 := by
      have := sq_le_one_iff_abs_le_one x |>.2 hx
      linarith
    rw [norm_def, hw, normSq_mk, Real.mul_self_sqrt h, show x * x + (1 - x ^ 2) = 1 by ring,
      Real.sqrt_one]
  have key : (fun l => (c w l).re - (legendrePoly l).eval x) = 0 := by
    refine eq_zero_of_hasSum_mul_pow_zero (δ := 1 / 8) (by norm_num) fun t ht => ?_
    have ht1 : |t| < 1 := by linarith
    have h1 := hasSum_c hw1 ht1
    rw [product_eq_inv_sqrt hw1 ht1] at h1
    have h2 := hasSum_re h1
    simp only [← ofReal_pow, re_mul_ofReal, ofReal_re] at h2
    have hre : w.re = x := by rw [hw]
    rw [hre] at h2
    simpa only [sub_mul, sub_self] using h2.sub (hasSum_legendrePoly_small hx ht)
  exact (sub_eq_zero.1 (congrFun key l)).symm

/-- **The Legendre polynomials are bounded by one** on `[-1, 1]`. -/
theorem abs_eval_legendrePoly_le_one {x : ℝ} (hx : |x| ≤ 1) (l : ℕ) :
    |(legendrePoly l).eval x| ≤ 1 := by
  rw [eval_legendrePoly_eq_c hx]
  refine (abs_re_le_norm _).trans (norm_c_le ?_ l)
  have h : 0 ≤ 1 - x ^ 2 := by
    have := sq_le_one_iff_abs_le_one x |>.2 hx
    linarith
  rw [norm_def, normSq_mk, Real.mul_self_sqrt h, show x * x + (1 - x ^ 2) = 1 by ring,
    Real.sqrt_one]

/-- **The generating function**: `∑ P_l(x) t^l = (1 - 2xt + t²)^{-1/2}` for `|x| ≤ 1`,
`|t| < 1`. -/
theorem hasSum_legendrePoly_mul_pow {x t : ℝ} (hx : |x| ≤ 1) (ht : |t| < 1) :
    HasSum (fun l => (legendrePoly l).eval x * t ^ l) (√(1 - 2 * x * t + t ^ 2))⁻¹ := by
  set w : ℂ := ⟨x, √(1 - x ^ 2)⟩ with hw
  have hw1 : ‖w‖ = 1 := by
    have h : 0 ≤ 1 - x ^ 2 := by
      have := sq_le_one_iff_abs_le_one x |>.2 hx
      linarith
    rw [norm_def, hw, normSq_mk, Real.mul_self_sqrt h, show x * x + (1 - x ^ 2) = 1 by ring,
      Real.sqrt_one]
  have h1 := hasSum_c hw1 ht
  rw [product_eq_inv_sqrt hw1 ht] at h1
  have h2 := hasSum_re h1
  simp only [← ofReal_pow, re_mul_ofReal, ofReal_re] at h2
  have hre : w.re = x := by rw [hw]
  rw [hre] at h2
  refine h2.congr_fun fun l => ?_
  rw [eval_legendrePoly_eq_c hx]

end PhysicsMath.Mathematics
