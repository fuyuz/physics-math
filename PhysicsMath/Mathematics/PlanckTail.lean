module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.NumberTheory.ZetaValues
public import PhysicsMath.Mathematics.BoseFunction

/-!
# The number of photons above a threshold

`x ∫ₓ^∞ t²/(eᵗ - 1) dt = ∑_{k ≥ 1} ψ(kx)/k⁴` with `ψ(y) = e^{-y} (y³ + 2y² + 2y)`, and bounds for
its largest value: with `u(x) = (15/π⁴) x ∫ₓ^∞ t²/(eᵗ - 1) dt`, `u < 0.445` everywhere and
`u(2.17) > 0.438`. Pure analysis; no physical assumption is used.

## Main results
- `hasSum_thresholdPhotons`
- `thresholdYield_lt`, `lt_thresholdYield`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Real MeasureTheory Set Filter Finset
open scoped Topology

/-- `ψ(y) = e^{-y} (y³ + 2y² + 2y)`. -/
noncomputable def thresholdTerm (y : ℝ) : ℝ := exp (-y) * (y ^ 3 + 2 * y ^ 2 + 2 * y)

/-- `u(x) = (15/π⁴) x ∫ₓ^∞ t²/(eᵗ - 1) dt`. -/
noncomputable def thresholdYield (x : ℝ) : ℝ :=
  15 / π ^ 4 * (x * ∫ t in Ioi x, t ^ 2 / (exp t - 1))

private theorem tendsto_antiderivative {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t => -(exp (-(k * t)) * (t ^ 2 / k + 2 * t / k ^ 2 + 2 / k ^ 3))) atTop
      (𝓝 0) := by
  have mono : ∀ n : ℕ, Tendsto (fun t => t ^ n * exp (-(k * t))) atTop (𝓝 0) := by
    intro n
    have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (tendsto_id.const_mul_atTop hk)
    have h' := h.const_mul (k ^ n)⁻¹
    rw [mul_zero] at h'
    refine h'.congr fun t => ?_
    simp only [Function.comp_apply, id_eq, mul_pow]
    field_simp
  have := ((((mono 2).const_mul (1 / k)).add ((mono 1).const_mul (2 / k ^ 2))).add
    ((mono 0).const_mul (2 / k ^ 3))).neg
  rw [mul_zero, mul_zero, mul_zero, add_zero, add_zero, neg_zero] at this
  exact this.congr fun t => by ring

/-- `∫ₓ^∞ t² e^{-kt} dt = e^{-kx} (x²/k + 2x/k² + 2/k³)`, and the integrand is integrable. -/
private theorem integral_sq_mul_exp_Ioi {k x : ℝ} (hk : 0 < k) :
    IntegrableOn (fun t => t ^ 2 * exp (-(k * t))) (Ioi x)
      ∧ ∫ t in Ioi x, t ^ 2 * exp (-(k * t))
        = exp (-(k * x)) * (x ^ 2 / k + 2 * x / k ^ 2 + 2 / k ^ 3) := by
  have d : ∀ t : ℝ, HasDerivAt
      (fun t => -(exp (-(k * t)) * (t ^ 2 / k + 2 * t / k ^ 2 + 2 / k ^ 3)))
      (t ^ 2 * exp (-(k * t))) t := by
    intro t
    have e : HasDerivAt (fun t => exp (-(k * t))) (exp (-(k * t)) * -k) t :=
      (((hasDerivAt_id t).const_mul k).neg.congr_deriv (by ring)).exp
    have q := (((hasDerivAt_pow 2 t).div_const k).add
      (((hasDerivAt_id t).const_mul 2).div_const (k ^ 2))).add_const (2 / k ^ 3)
    refine (e.mul q).neg.congr_deriv ?_
    have := hk.ne'
    simp only [Pi.add_apply, id_eq]
    push_cast
    field_simp
    ring
  have nonneg : ∀ t ∈ Ioi x, 0 ≤ t ^ 2 * exp (-(k * t)) := fun t _ => by positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun t _ => d t) nonneg (tendsto_antiderivative hk),
    ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => d t) nonneg (tendsto_antiderivative hk),
    zero_sub, neg_neg]

/-- **The series** `x ∫ₓ^∞ t²/(eᵗ - 1) dt = ∑_{k ≥ 1} ψ(kx)/k⁴`; the index is `k = n + 1`. -/
theorem hasSum_thresholdPhotons {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => thresholdTerm ((n + 1) * x) / ((n : ℝ) + 1) ^ 4)
      (x * ∫ t in Ioi x, t ^ 2 / (exp t - 1)) := by
  set f : ℕ → ℝ → ℝ := fun n t => t ^ 2 * exp (-(((n : ℝ) + 1) * t)) with hf
  set c : ℕ → ℝ := fun n => thresholdTerm ((n + 1) * x) / ((n : ℝ) + 1) ^ 4 / x with hc
  have k0 : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  have value : ∀ n, ∫ t in Ioi x, f n t = c n := by
    intro n
    rw [(integral_sq_mul_exp_Ioi (k0 n)).2]
    have := (k0 n).ne'
    have := hx.ne'
    simp only [hc, thresholdTerm]
    field_simp
  have c0 : ∀ n, 0 ≤ c n := fun n => by
    have := k0 n
    simp only [hc, thresholdTerm]
    positivity
  have norms : ∀ n, ∫ t in Ioi x, ‖f n t‖ = c n := fun n => by
    rw [← value n]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => norm_of_nonneg (by positivity)
  -- `ψ` is bounded, so the series converges
  have bound : ∀ y : ℝ, 0 ≤ y → thresholdTerm y ≤ 32 := by
    intro y hy
    have h1 := sum_le_exp_of_nonneg hy 4
    simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h1
    norm_num at h1
    rw [thresholdTerm, exp_neg, inv_mul_eq_div, div_le_iff₀ (exp_pos _)]
    nlinarith [pow_nonneg hy 2, pow_nonneg hy 3]
  have summable : Summable c := by
    refine Summable.of_nonneg_of_le c0 (fun n => ?_)
      ((summable_one_div_nat_succ_rpow (s := 4) (by norm_num)).mul_left (32 / x))
    have e : ((n : ℝ) + 1) ^ (4 : ℝ) = ((n : ℝ) + 1) ^ 4 := by
      rw [← rpow_natCast]
      norm_num
    rw [e]
    have h := bound ((n + 1) * x) (mul_nonneg (k0 n).le hx.le)
    simp only [hc]
    rw [show 32 / x * (1 / ((n : ℝ) + 1) ^ 4) = 32 / ((n : ℝ) + 1) ^ 4 / x by ring]
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right h (pow_nonneg (k0 n).le 4)) hx.le
  have main := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi x))
    (F := f) (fun n => (integral_sq_mul_exp_Ioi (k0 n)).1)
    (summable.congr fun n => (norms n).symm)
  have tsum : ∫ t in Ioi x, ∑' n, f n t = ∫ t in Ioi x, t ^ 2 / (exp t - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have t0 : 0 < t := hx.trans ht
    have h := ((hasSum_exp_neg_nat_mul t0).mul_left (t ^ 2)).tsum_eq
    rw [mul_one_div] at h
    exact h
  rw [tsum] at main
  have := (main.congr_fun fun n => (value n).symm).mul_left x
  refine this.congr_fun fun n => ?_
  simp only [hc]
  rw [mul_div_cancel₀ _ hx.ne']

/-! ### The largest value of `ψ` -/

private theorem hasDerivAt_thresholdTerm (y : ℝ) :
    HasDerivAt thresholdTerm (exp (-y) * (-y ^ 3 + y ^ 2 + 2 * y + 2)) y := by
  have h := (hasDerivAt_neg y).exp.mul (((hasDerivAt_pow 3 y).add
    ((hasDerivAt_pow 2 y).const_mul 2)).add ((hasDerivAt_id y).const_mul 2))
  refine h.congr_deriv ?_
  simp only [Pi.add_apply, id_eq]
  push_cast
  ring

private theorem continuous_thresholdTerm : Continuous thresholdTerm :=
  continuous_iff_continuousAt.2 fun y => (hasDerivAt_thresholdTerm y).continuousAt

/-- `ψ` increases up to `2.269`. -/
private theorem monotoneOn_thresholdTerm : MonotoneOn thresholdTerm (Icc 0 2.269) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) continuous_thresholdTerm.continuousOn
    (fun y _ => (hasDerivAt_thresholdTerm y).differentiableAt.differentiableWithinAt)
    fun y hy => ?_
  rw [interior_Icc] at hy
  rw [(hasDerivAt_thresholdTerm y).deriv]
  refine mul_nonneg (exp_pos _).le ?_
  have := mul_nonneg (sub_nonneg.2 hy.2.le)
    (show 0 ≤ y ^ 2 + 1.269 * y + 0.879 by nlinarith [hy.1])
  nlinarith [hy.1]

/-- `ψ` decreases from `2.27` on. -/
private theorem antitoneOn_thresholdTerm : AntitoneOn thresholdTerm (Ici 2.27) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) continuous_thresholdTerm.continuousOn
    (fun y _ => (hasDerivAt_thresholdTerm y).differentiableAt.differentiableWithinAt)
    fun y hy => ?_
  rw [interior_Ici] at hy
  have hy' : (2.27 : ℝ) < y := hy
  rw [(hasDerivAt_thresholdTerm y).deriv]
  refine mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le ?_
  have := mul_nonneg (sub_nonneg.2 hy'.le)
    (show 0 ≤ y ^ 2 + 1.27 * y + 0.88 by nlinarith)
  nlinarith

/-- A bound of `ψ` from the Taylor polynomial of the exponential. -/
private theorem thresholdTerm_le_of_taylor {y c : ℝ} (hy : 0 ≤ y) (hc : 0 ≤ c) (n : ℕ)
    (h : y ^ 3 + 2 * y ^ 2 + 2 * y ≤ c * ∑ i ∈ range n, y ^ i / i.factorial) :
    thresholdTerm y ≤ c := by
  rw [thresholdTerm, exp_neg, inv_mul_eq_div, div_le_iff₀ (exp_pos _)]
  exact h.trans (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg hy n) hc)

/-- `ψ ≤ 2.75`; its largest value is `2.742`. -/
private theorem thresholdTerm_le {y : ℝ} (hy : 0 ≤ y) : thresholdTerm y ≤ 2.75 := by
  have left : thresholdTerm 2.269 ≤ 2.75 := by
    refine thresholdTerm_le_of_taylor (by norm_num) (by norm_num) 18 ?_
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    norm_num
  have right : thresholdTerm 2.27 ≤ 2.75 := by
    refine thresholdTerm_le_of_taylor (by norm_num) (by norm_num) 18 ?_
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    norm_num
  rcases le_total y 2.269 with h | h
  · exact (monotoneOn_thresholdTerm ⟨hy, h⟩ (right_mem_Icc.2 (by norm_num)) h).trans left
  rcases le_total (2.27 : ℝ) y with h' | h'
  · exact (antitoneOn_thresholdTerm self_mem_Ici h' h').trans right
  -- between the two, bound the factors separately
  have mid : exp (-2.269) * (2.27 ^ 3 + 2 * 2.27 ^ 2 + 2 * 2.27) ≤ (2.75 : ℝ) := by
    rw [exp_neg, inv_mul_eq_div, div_le_iff₀ (exp_pos _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2.269) 18) (by norm_num))
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    norm_num
  refine le_trans (mul_le_mul (exp_le_exp.2 (neg_le_neg h)) ?_ (by positivity)
    (exp_pos _).le) mid
  have := pow_le_pow_left₀ hy h' 3
  have := pow_le_pow_left₀ hy h' 2
  linarith

/-- The first three terms of the series are at most `2.868`. -/
private theorem thresholdTerm_three_le {x : ℝ} (hx : 0 ≤ x) :
    thresholdTerm x + thresholdTerm (2 * x) / 16 + thresholdTerm (3 * x) / 81 ≤ 2.868 := by
  have at_point : ∀ y c : ℝ, 0 ≤ y → 0 ≤ c →
      y ^ 3 + 2 * y ^ 2 + 2 * y ≤ c * ∑ i ∈ range 22, y ^ i / i.factorial →
      thresholdTerm y ≤ c := fun y c hy hc h => thresholdTerm_le_of_taylor hy hc 22 h
  have up : ∀ {b : ℝ}, x ≤ b → b ≤ 2.269 → thresholdTerm x ≤ thresholdTerm b := fun h h' =>
    monotoneOn_thresholdTerm ⟨hx, h.trans h'⟩ ⟨hx.trans h, h'⟩ h
  have down : ∀ {a y : ℝ}, 2.27 ≤ a → a ≤ y → thresholdTerm y ≤ thresholdTerm a := fun h h' =>
    antitoneOn_thresholdTerm h (h.trans h') h'
  have two := thresholdTerm_le (y := 2 * x) (by positivity)
  have three := thresholdTerm_le (y := 3 * x) (by positivity)
  have one := thresholdTerm_le hx
  -- the values at the ends of five intervals
  have numeric : ∀ y c : ℝ, 0 ≤ y → 0 ≤ c →
      y ^ 3 + 2 * y ^ 2 + 2 * y ≤ c * ∑ i ∈ range 22, y ^ i / i.factorial →
      thresholdTerm y ≤ c := at_point
  have p17 : thresholdTerm 1.7 ≤ 2.576 := by
    refine numeric _ _ (by norm_num) (by norm_num) ?_
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    norm_num
  have p185 : thresholdTerm 1.85 ≤ 2.656 := by
    refine numeric _ _ (by norm_num) (by norm_num) ?_
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    norm_num
  have p2 : thresholdTerm 2 ≤ 2.708 := by
    refine numeric _ _ (by norm_num) (by norm_num) ?_
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    norm_num
  have p215 : thresholdTerm 2.15 ≤ 2.736 := by
    refine numeric _ _ (by norm_num) (by norm_num) ?_
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    norm_num
  have p34 : thresholdTerm 3.4 ≤ 2.312 := by
    refine numeric _ _ (by norm_num) (by norm_num) ?_
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    norm_num
  have p37 : thresholdTerm 3.7 ≤ 2.115 := by
    refine numeric _ _ (by norm_num) (by norm_num) ?_
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    norm_num
  have p4 : thresholdTerm 4 ≤ 1.906 := by
    refine numeric _ _ (by norm_num) (by norm_num) ?_
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    norm_num
  have p43 : thresholdTerm 4.3 ≤ 1.7 := by
    refine numeric _ _ (by norm_num) (by norm_num) ?_
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    norm_num
  have p51 : thresholdTerm 5.1 ≤ 1.19 := by
    refine numeric _ _ (by norm_num) (by norm_num) ?_
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    norm_num
  have p555 : thresholdTerm 5.55 ≤ 0.95 := by
    refine numeric _ _ (by norm_num) (by norm_num) ?_
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    norm_num
  have p6 : thresholdTerm 6 ≤ 0.745 := by
    refine numeric _ _ (by norm_num) (by norm_num) ?_
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    norm_num
  have p645 : thresholdTerm 6.45 ≤ 0.578 := by
    refine numeric _ _ (by norm_num) (by norm_num) ?_
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    norm_num
  rcases le_total x 1.7 with h1 | h1
  · have := up h1 (by norm_num)
    linarith
  rcases le_total x 1.85 with h2 | h2
  · have := up h2 (by norm_num)
    have := down (a := 3.4) (y := 2 * x) (by norm_num) (by linarith)
    have := down (a := 5.1) (y := 3 * x) (by norm_num) (by linarith)
    linarith
  rcases le_total x 2 with h3 | h3
  · have := up h3 (by norm_num)
    have := down (a := 3.7) (y := 2 * x) (by norm_num) (by linarith)
    have := down (a := 5.55) (y := 3 * x) (by norm_num) (by linarith)
    linarith
  rcases le_total x 2.15 with h4 | h4
  · have := up h4 (by norm_num)
    have := down (a := 4) (y := 2 * x) (by norm_num) (by linarith)
    have := down (a := 6) (y := 3 * x) (by norm_num) (by linarith)
    linarith
  · have := down (a := 4.3) (y := 2 * x) (by norm_num) (by linarith)
    have := down (a := 6.45) (y := 3 * x) (by norm_num) (by linarith)
    linarith

private theorem hasSum_inv_succ_pow_four :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 4) (π ^ 4 / 90) := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_four
  simpa only [sum_range_one, Nat.cast_zero, zero_pow four_ne_zero, div_zero, sub_zero,
    Nat.cast_add, Nat.cast_one] using h

/-- **`u(x) < 0.445`** for every `x > 0`; its largest value is `0.4388`, at `x = 2.166`. -/
theorem thresholdYield_lt {x : ℝ} (hx : 0 < x) : thresholdYield x < 0.445 := by
  have series := hasSum_thresholdPhotons hx
  have tail := (hasSum_nat_add_iff' 3).2 series
  have zeta := (hasSum_nat_add_iff' 3).2 hasSum_inv_succ_pow_four
  have le := hasSum_le (fun n => ?_) tail (zeta.mul_left 2.75)
  swap
  · have k0 : (0 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) + 1 := by positivity
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (thresholdTerm_le (mul_nonneg k0 hx.le))
      (pow_nonneg k0 4)
  simp only [sum_range_succ, sum_range_zero] at le
  norm_num at le
  have three := thresholdTerm_three_le hx.le
  have pi1 := pi_gt_d4
  have pi2 := pi_lt_d4
  have hi : π ^ 4 ≤ 3.1416 ^ 4 := pow_le_pow_left₀ pi_pos.le pi2.le 4
  have lo : (3.1415 : ℝ) ^ 4 ≤ π ^ 4 := pow_le_pow_left₀ (by norm_num) pi1.le 4
  norm_num at hi lo
  have total : x * ∫ t in Ioi x, t ^ 2 / (exp t - 1) < 0.445 * π ^ 4 / 15 := by
    linarith
  unfold thresholdYield
  rw [div_mul_eq_mul_div, div_lt_iff₀ (pow_pos pi_pos 4)]
  linarith

/-- **`u(2.17) > 0.438`**, so the bound is close. -/
theorem lt_thresholdYield : 0.438 < thresholdYield 2.17 := by
  have series := hasSum_thresholdPhotons (x := 2.17) (by norm_num)
  have partial_le := sum_le_hasSum (range 3) (fun n _ => ?_) series
  swap
  · unfold thresholdTerm
    positivity
  have U : exp 2.17 ≤ 8.7583 := by
    have small : exp 0.17 ≤ 1.185305 := by
      have h := exp_bound' (x := 0.17) (by norm_num) (by norm_num) (n := 6) (by norm_num)
      simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h
      norm_num at h ⊢
      linarith
    have two : exp 2 ≤ 7.389057 := by
      have h := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 2
      rw [← exp_natCast_mul] at h
      norm_num at h ⊢
      linarith
    rw [show (2.17 : ℝ) = 2 + 0.17 by norm_num, exp_add]
    exact (mul_le_mul two small (exp_pos _).le (by norm_num)).trans (by norm_num)
  have low : ∀ n : ℕ, 0 < n → ((n * 2.17) ^ 3 + 2 * (n * 2.17) ^ 2 + 2 * (n * 2.17)) / 8.7583 ^ n
      ≤ thresholdTerm (n * 2.17) := by
    intro n _
    rw [thresholdTerm, exp_neg, inv_mul_eq_div, exp_natCast_mul]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos (exp_pos _) n)
      (pow_le_pow_left₀ (exp_pos _).le U n)
  have h1 := low 1 one_pos
  have h2 := low 2 two_pos
  have h3 := low 3 three_pos
  norm_num only at h1 h2 h3
  simp only [sum_range_succ, sum_range_zero] at partial_le
  norm_num only at partial_le
  have pi2 := pi_lt_d4
  have hi : π ^ 4 ≤ 3.1416 ^ 4 := pow_le_pow_left₀ pi_pos.le pi2.le 4
  norm_num only at hi
  have total : 0.438 * π ^ 4 / 15 < 2.17 * ∫ t in Ioi (2.17 : ℝ), t ^ 2 / (exp t - 1) := by
    linarith
  unfold thresholdYield
  rw [div_mul_eq_mul_div, lt_div_iff₀ (pow_pos pi_pos 4)]
  linarith

end PhysicsMath.Mathematics
