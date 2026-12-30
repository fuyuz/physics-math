module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import PhysicsMath.Mathematics.AbelIdentity

/-!
# The tree function

`T(z) = ∑_{k ≥ 1} k^{k−1} z^k/k!`, the generating function of rooted labelled trees. It converges
for `0 ≤ z ≤ 1/e` and there solves `T e^{−T} = z` with `T ≤ 1`: `T(t e^{−t}) = t` for `0 ≤ t ≤ 1`.
Pure analysis; no physical assumption is used.

## Main results
- `summable_treeCoeff`: convergence up to `z = 1/e`
- `treeFunction_mul_exp_neg`: `T(t e^{−t}) = t` for `0 ≤ t ≤ 1`
- `strictMonoOn_mul_exp_neg`
- `treeFunction_mul_exp_neg_of_one_lt`: `T(t e^{−t}) < 1` for `t > 1`
-/

@[expose] public section

open Finset Set Real
open scoped Nat Topology

namespace PhysicsMath.Mathematics

/-- The coefficient `k^{k−1}/k!` of the tree function, `0` for `k = 0`. -/
noncomputable def treeCoeff (k : ℕ) : ℝ := if k = 0 then 0 else (k : ℝ) ^ (k - 1) / k !

/-- The tree function `∑ k^{k−1} z^k/k!`. -/
noncomputable def treeFunction (z : ℝ) : ℝ := ∑' k, treeCoeff k * z ^ k

theorem treeCoeff_nonneg (k : ℕ) : 0 ≤ treeCoeff k := by
  unfold treeCoeff
  split_ifs
  · exact le_rfl
  · positivity

/-- From Stirling's bound on the factorial. -/
theorem treeCoeff_le {k : ℕ} (hk : k ≠ 0) :
    treeCoeff k ≤ exp 1 ^ k / (k * √(2 * π * k)) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have h := Stirling.le_factorial_stirling k
  have hs : 0 < √(2 * π * k) := sqrt_pos.2 (by positivity)
  rw [treeCoeff, ite_eq_right hk, div_le_div_iff₀ (by positivity) (mul_pos hk0 hs)]
  have e : (k : ℝ) ^ (k - 1) * (k * √(2 * π * k))
      = exp 1 ^ k * (√(2 * π * k) * (k / exp 1) ^ k) := by
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk), div_pow]
    have := (exp_pos 1).ne'
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- The series of the tree function converges up to its radius `1/e`, the endpoint included. -/
theorem summable_treeCoeff {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ exp (-1)) :
    Summable fun k => treeCoeff k * z ^ k := by
  have hp : Summable fun k : ℕ => (k : ℝ) ^ (-(3 / 2) : ℝ) :=
    summable_nat_rpow.2 (by norm_num)
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (treeCoeff_nonneg k) (pow_nonneg hz k))
    (fun k => ?_) hp
  rcases eq_or_ne k 0 with rfl | hk
  · rw [treeCoeff, ite_eq_left rfl, zero_mul]
    exact rpow_nonneg (Nat.cast_nonneg 0) _
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have h1 : treeCoeff k * z ^ k ≤ 1 / (k * √(2 * π * k)) := by
    refine (mul_le_mul (treeCoeff_le hk) (pow_le_pow_left₀ hz hz' k) (pow_nonneg hz k)
      (by positivity)).trans_eq ?_
    rw [div_mul_eq_mul_div, ← mul_pow, ← exp_add, add_neg_cancel, exp_zero, one_pow]
  have h2 : √(k : ℝ) ≤ √(2 * π * k) := by
    refine sqrt_le_sqrt (le_mul_of_one_le_left hk0.le ?_)
    have := two_le_pi
    linarith
  have h3 : (k : ℝ) ^ (-(3 / 2) : ℝ) = 1 / (k * √(k : ℝ)) := by
    rw [rpow_neg hk0.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hk0, rpow_one,
      ← sqrt_eq_rpow, one_div]
  rw [h3]
  exact h1.trans (one_div_le_one_div_of_le (mul_pos hk0 (sqrt_pos.2 hk0))
    (mul_le_mul_of_nonneg_left h2 hk0.le))

theorem treeFunction_zero : treeFunction 0 = 0 := by
  refine (tsum_congr fun k => ?_).trans tsum_zero
  rcases eq_or_ne k 0 with rfl | hk
  · rw [treeCoeff, ite_eq_left rfl, zero_mul]
  · rw [zero_pow hk, mul_zero]

theorem treeFunction_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ treeFunction z :=
  tsum_nonneg fun k => mul_nonneg (treeCoeff_nonneg k) (pow_nonneg hz k)

theorem continuousOn_treeFunction : ContinuousOn treeFunction (Icc 0 (exp (-1))) := by
  refine continuousOn_tsum (fun k => (continuous_const.mul (continuous_pow k)).continuousOn)
    (summable_treeCoeff (exp_pos _).le le_rfl) fun k z hz => ?_
  rw [norm_of_nonneg (mul_nonneg (treeCoeff_nonneg k) (pow_nonneg hz.1 k))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.1 hz.2 k) (treeCoeff_nonneg k)

/-- The series of `k^{k−2} z^k/k!`, with `z S' = T`. -/
private noncomputable def forestCoeff (k : ℕ) : ℝ := treeCoeff k / k

private noncomputable def forest (z : ℝ) : ℝ := ∑' k, forestCoeff k * z ^ k

/-- The series of the derivatives converges uniformly on smaller discs. -/
private theorem summable_deriv_bound {r : ℝ} (hr : 0 < r) (hr' : r < exp (-1)) :
    Summable fun k : ℕ => k * treeCoeff k * r ^ (k - 1) := by
  have hq : exp 1 * r < 1 := by
    have := mul_lt_mul_of_pos_left hr' (exp_pos 1)
    rwa [← exp_add, add_neg_cancel, exp_zero] at this
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg
    (mul_nonneg (Nat.cast_nonneg k) (treeCoeff_nonneg k)) (pow_nonneg hr.le _)) (fun k => ?_)
    ((summable_geometric_of_lt_one (mul_nonneg (exp_pos 1).le hr.le) hq).mul_left r⁻¹)
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [Nat.cast_zero, zero_mul, pow_zero, mul_one]
    exact inv_nonneg.2 hr.le
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have hs : 1 ≤ √(2 * π * k) := by
    rw [one_le_sqrt]
    have h1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hk)
    have := two_le_pi
    nlinarith
  have h : k * treeCoeff k ≤ exp 1 ^ k := by
    refine (mul_le_mul_of_nonneg_left (treeCoeff_le hk) hk0.le).trans ?_
    rw [mul_div_assoc', mul_div_mul_left _ _ hk0.ne']
    exact div_le_self (pow_nonneg (exp_pos 1).le k) hs
  refine (mul_le_mul_of_nonneg_right h (pow_nonneg hr.le _)).trans_eq ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, mul_pow, pow_succ r]
  field_simp

private theorem hasDerivAt_series {a : ℕ → ℝ} (ha0 : ∀ k, 0 ≤ a k)
    (ha : ∀ k, a k ≤ treeCoeff k) {r z : ℝ} (hr : 0 < r) (hr' : r < exp (-1)) (hz : |z| < r) :
    HasDerivAt (fun z => ∑' k, a k * z ^ k) (∑' k, a k * (k * z ^ (k - 1))) z := by
  have h0 : Summable fun k => a k * (0 : ℝ) ^ k := by
    refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
    rw [zero_pow (by simpa using hk), mul_zero]
  refine hasDerivAt_tsum_of_isPreconnected (summable_deriv_bound hr hr') Metric.isOpen_ball
    (convex_ball (0 : ℝ) r).isPreconnected (fun k y _ => (hasDerivAt_pow k y).const_mul (a k))
    (fun k y hy => ?_) (Metric.mem_ball_self hr) h0 (by simpa using hz)
  rw [mem_ball_zero_iff, norm_eq_abs] at hy
  rw [norm_mul, norm_mul, norm_pow, norm_of_nonneg (ha0 k), RCLike.norm_natCast, norm_eq_abs,
    ← mul_assoc, mul_comm (a k)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ha k) (Nat.cast_nonneg k))
    (pow_le_pow_left₀ (abs_nonneg _) hy.le _) (pow_nonneg (abs_nonneg _) _)
    (mul_nonneg (Nat.cast_nonneg k) (treeCoeff_nonneg k))

private theorem forestCoeff_nonneg (k : ℕ) : 0 ≤ forestCoeff k :=
  div_nonneg (treeCoeff_nonneg k) (Nat.cast_nonneg k)

private theorem forestCoeff_le (k : ℕ) : forestCoeff k ≤ treeCoeff k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [forestCoeff, treeCoeff]
  exact div_le_self (treeCoeff_nonneg k)
    (Nat.one_le_cast.2 (Nat.pos_of_ne_zero hk))

/-- The identity of Abel for the coefficients: `T² = 2T − 2S`. -/
private theorem sum_antidiagonal_treeCoeff (n : ℕ) :
    ∑ p ∈ antidiagonal n, treeCoeff p.1 * treeCoeff p.2
      = 2 * treeCoeff n - 2 * forestCoeff n := by
  rcases n with _ | m
  · simp [forestCoeff, treeCoeff]
  set n := m + 1 with hn
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => treeCoeff i * treeCoeff j),
    sum_range_succ, sum_range_eq_add_Ico _ (by omega : 0 < n), Nat.sub_self]
  have h0 : treeCoeff 0 = 0 := ite_eq_left rfl
  rw [h0, zero_mul, mul_zero, zero_add, add_zero]
  have hterm : ∀ i ∈ Finset.Ico 1 n, treeCoeff i * treeCoeff (n - i)
      = (n.choose i : ℝ) * (i : ℝ) ^ (i - 1) * ((n - i : ℕ) : ℝ) ^ (n - i - 1) / n ! := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [treeCoeff, treeCoeff, ite_eq_right (by omega : i ≠ 0),
      ite_eq_right (by omega : n - i ≠ 0), Nat.cast_choose ℝ hi.2.le]
    have : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    have : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 i.factorial_ne_zero
    have : ((n - i)! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (n - i).factorial_ne_zero
    field_simp
  rw [sum_congr rfl hterm, ← sum_div, sum_choose_pow_mul_pow, forestCoeff, treeCoeff,
    ite_eq_right (by omega : n ≠ 0)]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  rcases m with _ | j
  · simp [hn]
  have e1 : n - 1 = (n - 2) + 1 := by omega
  have e2 : ((n - 2 + 1 : ℕ) : ℝ) = n - 1 := by
    rw [← e1, Nat.cast_sub (by omega), Nat.cast_one]
  rw [e1, e2, pow_succ]
  field_simp

private theorem treeFunction_sq {z : ℝ} (hz : |z| < exp (-1)) :
    treeFunction z ^ 2 = 2 * treeFunction z - 2 * forest z := by
  have habs : ∀ a : ℕ → ℝ, (∀ k, 0 ≤ a k) → (∀ k, a k ≤ treeCoeff k) →
      Summable fun k => ‖a k * z ^ k‖ := by
    intro a ha0 ha
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
      (summable_treeCoeff (abs_nonneg z) hz.le)
    rw [norm_mul, norm_pow, norm_of_nonneg (ha0 k), norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (ha k) (pow_nonneg (abs_nonneg z) k)
  have ht := habs treeCoeff treeCoeff_nonneg fun _ => le_rfl
  have hf := habs forestCoeff forestCoeff_nonneg forestCoeff_le
  rw [sq, treeFunction, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ht ht, forest,
    ← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_sub (ht.of_norm.mul_left 2) (hf.of_norm.mul_left 2)]
  refine tsum_congr fun n => ?_
  have e : ∀ p ∈ antidiagonal n, treeCoeff p.1 * z ^ p.1 * (treeCoeff p.2 * z ^ p.2)
      = treeCoeff p.1 * treeCoeff p.2 * z ^ n := by
    intro p hp
    rw [← mem_antidiagonal.1 hp, pow_add]
    ring
  rw [sum_congr rfl e, ← sum_mul, sum_antidiagonal_treeCoeff]
  ring

/-- The differential equation `y T' (1 − T) = T` of the tree function, with `T'(0) = 1`. -/
private theorem exists_hasDerivAt_treeFunction {r y : ℝ} (hr : 0 < r) (hr' : r < exp (-1))
    (hy : |y| < r) :
    ∃ d, HasDerivAt treeFunction d y ∧ y * (d * (1 - treeFunction y)) = treeFunction y ∧
      (y = 0 → d = 1) := by
  have hT : HasDerivAt treeFunction (∑' k, treeCoeff k * (k * y ^ (k - 1))) y :=
    hasDerivAt_series treeCoeff_nonneg (fun _ => le_rfl) hr hr' hy
  have hS : HasDerivAt forest (∑' k, forestCoeff k * (k * y ^ (k - 1))) y :=
    hasDerivAt_series forestCoeff_nonneg forestCoeff_le hr hr' hy
  set d := ∑' k, treeCoeff k * (k * y ^ (k - 1)) with hd
  set S' := ∑' k, forestCoeff k * (k * y ^ (k - 1)) with hS'
  -- differentiating `T² = 2T − 2S`
  have hmul : d * (1 - treeFunction y) = S' := by
    have h1 := hT.pow 2
    have h2 := (hT.const_mul 2).sub (hS.const_mul 2)
    have he : (fun w => treeFunction w ^ 2) =ᶠ[𝓝 y]
        fun w => 2 * treeFunction w - 2 * forest w := by
      filter_upwards [(isOpen_Iio.preimage continuous_abs).mem_nhds hy] with w hw
      exact treeFunction_sq (lt_trans hw hr')
    have h := h1.unique (h2.congr_of_eventuallyEq he)
    push_cast at h
    linear_combination -h / 2
  refine ⟨d, hT, ?_, fun h0 => ?_⟩
  · rw [hmul, hS', treeFunction, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rcases k with _ | k
    · simp [forestCoeff, treeCoeff]
    have : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.succ_ne_zero
    rw [forestCoeff, Nat.add_sub_cancel, pow_succ]
    field_simp
  · have hS1 : S' = 1 := by
      rw [hS', h0]
      refine (tsum_eq_single 1 fun k hk => ?_).trans (by simp [forestCoeff, treeCoeff])
      rcases k with _ | _ | k
      · simp [forestCoeff]
      · exact absurd rfl hk
      · simp
    rw [h0, treeFunction_zero, sub_zero, mul_one] at hmul
    rw [hmul, hS1]

/-- `T(z) e^{−T(z)} = z`. -/
private theorem treeFunction_mul_exp_neg_self {z : ℝ} (hz : 0 < z) (hz' : z < exp (-1)) :
    treeFunction z * exp (-treeFunction z) = z := by
  obtain ⟨r, hzr, hr'⟩ := exists_between hz'
  have hr : 0 < r := hz.trans hzr
  set h := fun y => treeFunction y * exp (-treeFunction y) - y with hh
  have hd : ∀ y, |y| < r → ∃ h', HasDerivAt h h' y ∧ y * h' = h y ∧ (y = 0 → h' = 0) := by
    intro y hy
    obtain ⟨d, hT, hode, hd0⟩ := exists_hasDerivAt_treeFunction hr hr' hy
    refine ⟨d * (1 - treeFunction y) * exp (-treeFunction y) - 1, ?_, ?_, fun h0 => ?_⟩
    · refine ((hT.mul hT.neg.exp).sub (hasDerivAt_id y)).congr_deriv ?_
      simp only [Pi.neg_apply]
      ring
    · simp only [hh]
      linear_combination exp (-treeFunction y) * hode
    · rw [hd0 h0, h0, treeFunction_zero]
      simp
  have h00 : h 0 = 0 := by simp [hh, treeFunction_zero]
  have habs : ∀ y ∈ Icc 0 z, |y| < r := fun y hy => by
    rw [abs_of_nonneg hy.1]
    exact hy.2.trans_lt hzr
  -- `h(y)/y` is constant and tends to `h'(0) = 0`
  have hratio : ∀ y ∈ Ioc 0 z, HasDerivAt (fun y => h y / y) 0 y := by
    intro y hy
    obtain ⟨h', hder, hode, _⟩ := hd y (habs y ⟨hy.1.le, hy.2⟩)
    refine (hder.div (hasDerivAt_id y) hy.1.ne').congr_deriv ?_
    rw [id_eq, mul_comm, hode, mul_one, sub_self, zero_div]
  have hlim : Filter.Tendsto (fun y => h y / y) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨h', hder, _, h'0⟩ := hd 0 (by simpa using hr)
    rw [h'0 rfl] at hder
    have h0 := hasDerivAt_iff_tendsto_slope.1 hder
    refine (h0.mono_left (nhdsWithin_mono 0 fun y hy => ne_of_gt hy)).congr fun y => ?_
    rw [slope_def_field, h00, sub_zero, sub_zero]
  have hconst : ∀ y ∈ Ioc 0 z, h y / y = h z / z := by
    intro y hy
    have hsub : Icc y z ⊆ Ioc 0 z := fun w hw => ⟨hy.1.trans_le hw.1, hw.2⟩
    exact (constant_of_has_deriv_right_zero
      (fun w hw => (hratio w (hsub hw)).continuousAt.continuousWithinAt)
      (fun w hw => (hratio w (hsub (Ico_subset_Icc_self hw))).hasDerivWithinAt) z
      (right_mem_Icc.2 hy.2)).symm
  have hzz : h z / z = 0 := by
    refine tendsto_nhds_unique ?_ hlim
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hz] with y hy using (hconst y hy).symm
  have := (div_eq_zero_iff.1 hzz).resolve_right hz.ne'
  exact sub_eq_zero.1 this

/-- `x e^{−x}` increases strictly on `[0, 1]`. -/
theorem strictMonoOn_mul_exp_neg : StrictMonoOn (fun x => x * exp (-x)) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (by fun_prop) fun x hx => ?_
  rw [interior_Icc] at hx
  have h : HasDerivAt (fun x => x * exp (-x)) ((1 - x) * exp (-x)) x := by
    refine ((hasDerivAt_id x).mul (hasDerivAt_neg x).exp).congr_deriv ?_
    simp only [id_eq]
    ring
  rw [h.deriv]
  exact mul_pos (sub_pos.2 hx.2) (exp_pos _)

/-- `t e^{−t} < 1/e` for `t ≠ 1`. -/
theorem mul_exp_neg_lt_exp_neg_one {t : ℝ} (ht : t ≠ 1) : t * exp (-t) < exp (-1) := by
  have h := add_one_lt_exp (sub_ne_zero.2 ht)
  rw [sub_add_cancel] at h
  have := mul_lt_mul_of_pos_right h (exp_pos (-t))
  rwa [← exp_add, show t - 1 + -t = -1 by ring] at this

/-- Below `1/e` the tree function is smaller than `1`. -/
private theorem treeFunction_lt_one {z : ℝ} (hz : 0 ≤ z) (hz' : z < exp (-1)) :
    treeFunction z < 1 := by
  by_contra h
  push Not at h
  obtain ⟨y, hy, hy1⟩ := intermediate_value_Icc hz
    (continuousOn_treeFunction.mono (Icc_subset_Icc_right hz'.le))
    (show (1 : ℝ) ∈ Icc (treeFunction 0) (treeFunction z) by
      rw [treeFunction_zero]; exact ⟨zero_le_one, h⟩)
  have hy0 : 0 < y := hy.1.lt_of_ne fun e => by
    rw [← e, treeFunction_zero] at hy1
    exact zero_ne_one hy1
  have := treeFunction_mul_exp_neg_self hy0 (hy.2.trans_lt hz')
  rw [hy1, one_mul] at this
  exact (hy.2.trans_lt hz').ne this.symm

private theorem treeFunction_mul_exp_neg_of_lt_one {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    treeFunction (t * exp (-t)) = t := by
  rcases ht.eq_or_lt with rfl | ht0
  · rw [zero_mul, treeFunction_zero]
  have hz : 0 < t * exp (-t) := mul_pos ht0 (exp_pos _)
  have hz' := mul_exp_neg_lt_exp_neg_one ht1.ne
  exact strictMonoOn_mul_exp_neg.injOn
    ⟨treeFunction_nonneg hz.le, (treeFunction_lt_one hz.le hz').le⟩ ⟨ht, ht1.le⟩
    (treeFunction_mul_exp_neg_self hz hz')

/-- **`T(t e^{−t}) = t`** for `0 ≤ t ≤ 1`. -/
theorem treeFunction_mul_exp_neg {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    treeFunction (t * exp (-t)) = t := by
  rcases ht1.lt_or_eq with h | rfl
  · exact treeFunction_mul_exp_neg_of_lt_one ht h
  -- at `t = 1` by continuity
  have hc : ContinuousOn (fun t => treeFunction (t * exp (-t))) (Icc 0 1) := by
    refine continuousOn_treeFunction.comp (by fun_prop) fun s hs => ?_
    refine ⟨mul_nonneg hs.1 (exp_pos _).le, ?_⟩
    rcases eq_or_ne s 1 with rfl | h
    · rw [one_mul]
    · exact (mul_exp_neg_lt_exp_neg_one h).le
  have heq : EqOn (fun t => treeFunction (t * exp (-t))) id (Ico 0 1) := fun s hs =>
    treeFunction_mul_exp_neg_of_lt_one hs.1 hs.2
  have := heq.of_subset_closure hc continuousOn_id Ico_subset_Icc_self
    (by rw [closure_Ico zero_ne_one])
  exact this (right_mem_Icc.2 zero_le_one)

/-- Beyond `t = 1` the tree function is on the other branch: `T(t e^{−t}) < 1 < t`. -/
theorem treeFunction_mul_exp_neg_of_one_lt {t : ℝ} (ht : 1 < t) :
    treeFunction (t * exp (-t)) < 1 :=
  treeFunction_lt_one (mul_nonneg (zero_le_one.trans ht.le) (exp_pos _).le)
    (mul_exp_neg_lt_exp_neg_one ht.ne')

end PhysicsMath.Mathematics
