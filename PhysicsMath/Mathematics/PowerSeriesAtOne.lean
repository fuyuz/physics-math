module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Power series with nonnegative coefficients up to the radius one

For `a n ≥ 0` and `∑ a n x^n` convergent on `[0, 1)`: the series and its derivative are continuous
and differentiable there, and as `x → 1⁻` it tends to `∑ a n`, or to infinity if that diverges.
Pure analysis; no physical assumption is used.

## Main results
- `continuousOn_powerSeries`, `hasDerivAt_powerSeries`
- `tendsto_powerSeries_one`, `tendsto_powerSeries_one_atTop`
- `summable_nat_mul_powerSeries`
-/

@[expose] public section

open Filter Set Finset
open scoped Topology

namespace PhysicsMath.Mathematics

variable {a : ℕ → ℝ}

/-- The series is continuous on `[0, b]` if it converges at `b`. -/
theorem continuousOn_powerSeries (ha : ∀ n, 0 ≤ a n) {b : ℝ} (hb : Summable fun n => a n * b ^ n) :
    ContinuousOn (fun x => ∑' n, a n * x ^ n) (Icc 0 b) := by
  refine continuousOn_tsum (fun n => (continuousOn_const.mul (continuousOn_pow n))) hb
    fun n x hx => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (ha n) (pow_nonneg hx.1 n))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 n) (ha n)

/-- Convergence on `[0, 1)` is preserved by the factor `n`. -/
theorem summable_nat_mul_powerSeries (ha : ∀ n, 0 ≤ a n)
    (hs : ∀ x, 0 ≤ x → x < 1 → Summable fun n => a n * x ^ n) {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    Summable fun n => n * a n * x ^ n := by
  obtain ⟨c, hxc, hc1⟩ := exists_between h1
  have hc0 : 0 < c := h0.trans_lt hxc
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * (x / c) ^ n) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_abs_lt_one (by
      rw [abs_of_nonneg (div_nonneg h0 hc0.le)]
      exact (div_lt_one hc0).2 hxc)
  refine Summable.of_norm_bounded_eventually_nat (hs c hc0.le hc1) ?_
  filter_upwards [ht.eventually_le_const one_pos] with n hn
  have h2 : (n : ℝ) * a n * x ^ n = a n * c ^ n * (n * (x / c) ^ n) := by
    rw [div_pow]
    field_simp
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg n.cast_nonneg (ha n)) (pow_nonneg h0 n)), h2]
  exact mul_le_of_le_one_right (mul_nonneg (ha n) (pow_nonneg hc0.le n)) hn

/-- Termwise differentiation inside `(0, 1)`: `x f'(x) = ∑ n a n x^n`. -/
theorem hasDerivAt_powerSeries (ha : ∀ n, 0 ≤ a n)
    (hs : ∀ x, 0 ≤ x → x < 1 → Summable fun n => a n * x ^ n) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt (fun y => ∑' n, a n * y ^ n) ((∑' n, n * a n * x ^ n) / x) x := by
  obtain ⟨b, hxb, hb1⟩ := exists_between h1
  have hb0 : 0 < b := h0.trans hxb
  have hu : Summable fun n : ℕ => n * a n * b ^ n / b :=
    (summable_nat_mul_powerSeries ha hs hb0.le hb1).div_const b
  have hterm : ∀ (n : ℕ) (y : ℝ), y ≠ 0 →
      a n * (n * y ^ (n - 1)) = n * a n * y ^ n / y := by
    intro n y hy
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.add_sub_cancel, pow_succ]
      field_simp
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun n y => a n * y ^ n)
    (g' := fun n y => a n * (n * y ^ (n - 1))) hu isOpen_Ioo (isPreconnected_Ioo (a := 0) (b := b))
    (fun n y _ => (hasDerivAt_pow n y).const_mul (a n)) (fun n y hy => by
      rw [Real.norm_of_nonneg (mul_nonneg (ha n) (mul_nonneg n.cast_nonneg
        (pow_nonneg hy.1.le _)))]
      cases n with
      | zero => simp
      | succ n =>
        have h2 : (((n + 1 : ℕ) : ℝ) * a (n + 1) * b ^ (n + 1) / b)
            = a (n + 1) * ((n + 1 : ℕ) * b ^ n) := by
          rw [pow_succ]
          field_simp
        rw [h2, Nat.add_sub_cancel]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hy.1.le hy.2.le n) (Nat.cast_nonneg _)) (ha _))
    ⟨h0, hxb⟩ (hs x h0.le h1) ⟨h0, hxb⟩
  refine h.congr_deriv ?_
  rw [← tsum_div_const]
  exact tsum_congr fun n => hterm n x h0.ne'

/-- **Abel's theorem** for nonnegative coefficients: `∑ a n x^n → ∑ a n` as `x → 1⁻`. -/
theorem tendsto_powerSeries_one (ha : ∀ n, 0 ≤ a n) (hs : Summable a) :
    Tendsto (fun x => ∑' n, a n * x ^ n) (𝓝[<] 1) (𝓝 (∑' n, a n)) := by
  have hc := continuousOn_powerSeries ha (b := 1) (by simpa using hs)
  have h := (hc 1 ⟨zero_le_one, le_rfl⟩).tendsto
  simp only [one_pow, mul_one] at h
  refine h.mono_left (nhdsWithin_le_iff.2 ?_)
  exact mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self

/-- A divergent series with nonnegative coefficients: `∑ a n x^n → ∞` as `x → 1⁻`. -/
theorem tendsto_powerSeries_one_atTop (ha : ∀ n, 0 ≤ a n)
    (hs : ∀ x, 0 ≤ x → x < 1 → Summable fun n => a n * x ^ n) (hd : ¬Summable a) :
    Tendsto (fun x => ∑' n, a n * x ^ n) (𝓝[<] 1) atTop := by
  refine tendsto_atTop.2 fun M => ?_
  obtain ⟨N, hN⟩ := ((not_summable_iff_tendsto_nat_atTop_of_nonneg ha).1 hd
    |>.eventually_gt_atTop M).exists
  have hc : Tendsto (fun x : ℝ => ∑ n ∈ range N, a n * x ^ n) (𝓝[<] 1)
      (𝓝 (∑ n ∈ range N, a n)) := by
    have h : Continuous fun x : ℝ => ∑ n ∈ range N, a n * x ^ n := by fun_prop
    have h1 := h.tendsto 1
    simp only [one_pow, mul_one] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  filter_upwards [hc.eventually_const_lt hN, Ioo_mem_nhdsLT zero_lt_one] with x hx hx01
  exact hx.le.trans ((hs x hx01.1.le hx01.2).sum_le_tsum _
    fun n _ => mul_nonneg (ha n) (pow_nonneg hx01.1.le n))

end PhysicsMath.Mathematics
