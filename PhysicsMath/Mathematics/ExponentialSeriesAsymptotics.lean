module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The series `∑ nᵏ e^{-nx}` for `k ≤ 2` and their behaviour as `x → 0`

The sums in closed form and the first terms of the expansions that are needed for regularized
sums. Pure mathematics; no physical assumption is used.

## Main results
- `hasSum_exp_neg`, `hasSum_mul_exp_neg`, `hasSum_sq_mul_exp_neg`
- `tendsto_inv_two_cosh_sub_one`: `1/(2 (cosh x - 1)) - 1/x² → -1/12`
- `tendsto_coth_combination`
-/

@[expose] public section

open Filter Real
open scoped Topology Nat

namespace PhysicsMath.Mathematics

section Sums

variable {x : ℝ}

private theorem norm_exp_neg_lt_one (hx : 0 < x) : ‖exp (-x)‖ < 1 := by
  rw [Real.norm_of_nonneg (exp_nonneg _), exp_lt_one_iff, neg_lt_zero]
  exact hx

private theorem exp_neg_nat_add_one (n : ℕ) (x : ℝ) :
    exp (-(((n : ℝ) + 1) * x)) = exp (-x) * exp (-x) ^ n := by
  rw [← pow_succ', ← exp_natCast_mul]
  congr 1
  push_cast
  ring

private theorem cosh_sinh_exp_neg (x : ℝ) (h : exp (-x) ≠ 1) :
    cosh x - 1 = (1 - exp (-x)) ^ 2 / (2 * exp (-x)) ∧
      sinh x = (1 - exp (-x)) * (1 + exp (-x)) / (2 * exp (-x)) ∧ 1 - exp (-x) ≠ 0 := by
  have h0 : exp (-x) ≠ 0 := (exp_pos _).ne'
  have he : exp x = (exp (-x))⁻¹ := by rw [exp_neg, inv_inv]
  refine ⟨?_, ?_, sub_ne_zero.2 h.symm⟩
  · rw [cosh_eq, he]
    field_simp
    ring
  · rw [sinh_eq, he]
    field_simp
    ring

private theorem exp_neg_ne_one (hx : 0 < x) : exp (-x) ≠ 1 :=
  (exp_lt_one_iff.2 (neg_lt_zero.2 hx)).ne

/-- `∑_{n ≥ 1} e^{-nx} = (coth(x/2) - 1) / 2`. -/
theorem hasSum_exp_neg (hx : 0 < x) :
    HasSum (fun n : ℕ => exp (-(((n : ℝ) + 1) * x)))
      ((sinh x / (cosh x - 1) - 1) / 2) := by
  obtain ⟨hc, hs, h1⟩ := cosh_sinh_exp_neg x (exp_neg_ne_one hx)
  have h := (hasSum_geometric_of_norm_lt_one (norm_exp_neg_lt_one hx)).mul_left (exp (-x))
  have e : (sinh x / (cosh x - 1) - 1) / 2 = exp (-x) * (1 - exp (-x))⁻¹ := by
    have h0 : exp (-x) ≠ 0 := (exp_pos _).ne'
    rw [hc, hs]
    field_simp
    ring
  rw [e]
  simpa only [exp_neg_nat_add_one] using h

/-- `∑_{n ≥ 1} n e^{-nx} = 1 / (2 (cosh x - 1))`. -/
theorem hasSum_mul_exp_neg (hx : 0 < x) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * exp (-(((n : ℝ) + 1) * x)))
      (1 / (2 * (cosh x - 1))) := by
  obtain ⟨hc, _, h1⟩ := cosh_sinh_exp_neg x (exp_neg_ne_one hx)
  have h := ((hasSum_choose_mul_geometric_of_norm_lt_one 1 (norm_exp_neg_lt_one hx)).mul_left
    (exp (-x)))
  have e : 1 / (2 * (cosh x - 1)) = exp (-x) * (1 / (1 - exp (-x)) ^ (1 + 1)) := by
    have h0 : exp (-x) ≠ 0 := (exp_pos _).ne'
    rw [hc]
    field_simp
  rw [e]
  refine h.congr_fun fun n => ?_
  rw [exp_neg_nat_add_one, Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
  ring

/-- `∑_{n ≥ 1} n² e^{-nx} = sinh x / (2 (cosh x - 1)²)`. -/
theorem hasSum_sq_mul_exp_neg (hx : 0 < x) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * exp (-(((n : ℝ) + 1) * x)))
      (sinh x / (2 * (cosh x - 1) ^ 2)) := by
  obtain ⟨hc, hs, h1⟩ := cosh_sinh_exp_neg x (exp_neg_ne_one hx)
  have h := (((hasSum_choose_mul_geometric_of_norm_lt_one 2 (norm_exp_neg_lt_one hx)).mul_left
    (2 * exp (-x))).sub (hasSum_mul_exp_neg hx))
  have e : sinh x / (2 * (cosh x - 1) ^ 2)
      = 2 * exp (-x) * (1 / (1 - exp (-x)) ^ (2 + 1)) - 1 / (2 * (cosh x - 1)) := by
    have h0 : exp (-x) ≠ 0 := (exp_pos _).ne'
    rw [hc, hs]
    field_simp
    ring
  rw [e]
  refine h.congr_fun fun n => ?_
  have h2 : (((n + 2).choose 2 : ℕ) : ℝ) = ((n : ℝ) + 2) * ((n : ℝ) + 1) / 2 := by
    rw [Nat.cast_choose_two]
    push_cast
    ring
  rw [exp_neg_nat_add_one, h2]
  ring

end Sums

/-! ### The expansions at zero -/

/-- The remainder of `cosh x - 1` after the term of order `x⁶`, divided by `x⁸`. -/
private noncomputable def coshRemainder (x : ℝ) : ℝ :=
  (cosh x - 1 - (x ^ 2 / 2 + x ^ 4 / 24 + x ^ 6 / 720)) / x ^ 8

/-- The remainder of `sinh x` after the term of order `x⁵`, divided by `x⁷`. -/
private noncomputable def sinhRemainder (x : ℝ) : ℝ :=
  (sinh x - (x + x ^ 3 / 6 + x ^ 5 / 120)) / x ^ 7

private theorem isBoundedUnder_remainders :
    IsBoundedUnder (· ≤ ·) (𝓝[≠] (0 : ℝ)) (norm ∘ coshRemainder) ∧
      IsBoundedUnder (· ≤ ·) (𝓝[≠] (0 : ℝ)) (norm ∘ sinhRemainder) := by
  have hb : ∀ᶠ x : ℝ in 𝓝[≠] 0, |x| ≤ 1 ∧ x ≠ 0 := by
    refine Filter.Eventually.and ?_ self_mem_nhdsWithin
    refine nhdsWithin_le_nhds ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with x hx
    simpa using hx
  have key : ∀ (n : ℕ) (hn : 0 < n), ∃ C : ℝ, ∀ x : ℝ, |x| ≤ 1 →
      |exp x - ∑ m ∈ Finset.range n, x ^ m / m !| ≤ |x| ^ n * C ∧
      |exp (-x) - ∑ m ∈ Finset.range n, (-x) ^ m / m !| ≤ |x| ^ n * C := by
    intro n hn
    refine ⟨(n.succ : ℝ) / (n ! * n), fun x hx => ⟨exp_bound hx hn, ?_⟩⟩
    have h := exp_bound (x := -x) (by rwa [abs_neg]) hn
    rwa [abs_neg] at h
  constructor
  · obtain ⟨C, hC⟩ := key 8 (by norm_num)
    refine isBoundedUnder_of_eventually_le (a := C) ?_
    filter_upwards [hb] with x ⟨hx, hx0⟩
    obtain ⟨h1, h2⟩ := hC x hx
    have e : cosh x - 1 - (x ^ 2 / 2 + x ^ 4 / 24 + x ^ 6 / 720)
        = ((exp x - ∑ m ∈ Finset.range 8, x ^ m / m !)
          + (exp (-x) - ∑ m ∈ Finset.range 8, (-x) ^ m / m !)) / 2 := by
      rw [cosh_eq]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast
      ring
    have h8 : 0 < |x| ^ 8 := pow_pos (abs_pos.2 hx0) 8
    rw [Function.comp_apply, coshRemainder, norm_div, norm_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, div_le_iff₀ h8, e, abs_div, abs_two, div_le_iff₀ two_pos]
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  · obtain ⟨C, hC⟩ := key 7 (by norm_num)
    refine isBoundedUnder_of_eventually_le (a := C) ?_
    filter_upwards [hb] with x ⟨hx, hx0⟩
    obtain ⟨h1, h2⟩ := hC x hx
    have e : sinh x - (x + x ^ 3 / 6 + x ^ 5 / 120)
        = ((exp x - ∑ m ∈ Finset.range 7, x ^ m / m !)
          - (exp (-x) - ∑ m ∈ Finset.range 7, (-x) ^ m / m !)) / 2 := by
      rw [sinh_eq]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast
      ring
    have h7 : 0 < |x| ^ 7 := pow_pos (abs_pos.2 hx0) 7
    rw [Function.comp_apply, sinhRemainder, norm_div, norm_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, div_le_iff₀ h7, e, abs_div, abs_two, div_le_iff₀ two_pos]
    exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- `(cosh x - 1) / x²` near zero. -/
private noncomputable def coshPart (x : ℝ) : ℝ :=
  1 / 2 + x ^ 2 / 24 + x ^ 4 / 720 + x ^ 6 * coshRemainder x

/-- `sinh x / x` near zero. -/
private noncomputable def sinhPart (x : ℝ) : ℝ :=
  1 + x ^ 2 / 6 + x ^ 4 / 120 + x ^ 6 * sinhRemainder x

private theorem cosh_sub_one_eq {x : ℝ} (hx : x ≠ 0) : cosh x - 1 = x ^ 2 * coshPart x := by
  rw [coshPart, coshRemainder]
  field_simp
  ring

private theorem sinh_eq_mul_sinhPart {x : ℝ} (hx : x ≠ 0) : sinh x = x * sinhPart x := by
  rw [sinhPart, sinhRemainder]
  field_simp
  ring

private theorem tendsto_pow_zero {n : ℕ} (hn : n ≠ 0) :
    Tendsto (fun x : ℝ => x ^ n) (𝓝[≠] 0) (𝓝 0) := by
  have h := ((continuous_pow n).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rwa [zero_pow hn] at h

private theorem tendsto_parts :
    Tendsto coshPart (𝓝[≠] 0) (𝓝 (1 / 2)) ∧ Tendsto sinhPart (𝓝[≠] 0) (𝓝 1) := by
  obtain ⟨hc, hs⟩ := isBoundedUnder_remainders
  have h6 := tendsto_pow_zero (n := 6) (by norm_num)
  have h2 := tendsto_pow_zero (n := 2) two_ne_zero
  have h4 := tendsto_pow_zero (n := 4) (by norm_num)
  constructor
  · have h := (((h2.div_const 24).const_add (1 / 2)).add (h4.div_const 720)).add
      (h6.zero_mul_isBoundedUnder_le hc)
    simp only [zero_div, add_zero] at h
    exact h
  · have h := (((h2.div_const 6).const_add 1).add (h4.div_const 120)).add
      (h6.zero_mul_isBoundedUnder_le hs)
    simp only [zero_div, add_zero] at h
    exact h

/-- `1/(2 (cosh x - 1)) - 1/x² → -1/12`. -/
theorem tendsto_inv_two_cosh_sub_one :
    Tendsto (fun x : ℝ => 1 / (2 * (cosh x - 1)) - 1 / x ^ 2) (𝓝[≠] 0) (𝓝 (-(1 / 12))) := by
  obtain ⟨hc, _⟩ := isBoundedUnder_remainders
  obtain ⟨hA, _⟩ := tendsto_parts
  have h2 := tendsto_pow_zero (n := 2) two_ne_zero
  have h4 := tendsto_pow_zero (n := 4) (by norm_num)
  have hnum : Tendsto (fun x : ℝ => -(1 / 12) - x ^ 2 / 360 - 2 * (x ^ 4 * coshRemainder x))
      (𝓝[≠] 0) (𝓝 (-(1 / 12))) := by
    have h := ((h2.div_const 360).const_sub (-(1 / 12))).sub
      ((h4.zero_mul_isBoundedUnder_le hc).const_mul 2)
    simp only [zero_div, mul_zero, sub_zero] at h
    exact h
  have h := hnum.div (hA.const_mul 2) (by norm_num)
  have e : -(1 / 12 : ℝ) / (2 * (1 / 2)) = -(1 / 12) := by norm_num
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hA.eventually_ne (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    with x hx hA0
  rw [Pi.div_apply, cosh_sub_one_eq hx]
  have hx0 : x ≠ 0 := hx
  field_simp
  rw [coshPart]
  ring

/-- The expansion `coth(x/2) + x/(cosh x - 1) + x² sinh x / (2 (cosh x - 1)²)
= 6/x - x³/360 + o(x³)`. -/
theorem tendsto_coth_combination :
    Tendsto (fun x : ℝ => (sinh x / (cosh x - 1) + x / (cosh x - 1)
      + x ^ 2 * sinh x / (2 * (cosh x - 1) ^ 2) - 6 / x) / x ^ 3) (𝓝[≠] 0)
      (𝓝 (-(1 / 360))) := by
  obtain ⟨hc, hs⟩ := isBoundedUnder_remainders
  obtain ⟨hA, hB⟩ := tendsto_parts
  have h2 := tendsto_pow_zero (n := 2) two_ne_zero
  have h6 := tendsto_pow_zero (n := 6) (by norm_num)
  set P : ℝ → ℝ := fun x => 1 / 2 + x ^ 2 / 24 + x ^ 4 / 720 with hP
  set Q : ℝ → ℝ := fun x => 1 + x ^ 2 / 6 + x ^ 4 / 120 with hQ
  have hPt : Tendsto P (𝓝[≠] 0) (𝓝 (1 / 2)) := by
    have h := ((h2.div_const 24).const_add (1 / 2)).add
      ((tendsto_pow_zero (n := 4) (by norm_num)).div_const 720)
    simp only [zero_div, add_zero] at h
    exact h
  have hQt : Tendsto Q (𝓝[≠] 0) (𝓝 1) := by
    have h := ((h2.div_const 6).const_add 1).add
      ((tendsto_pow_zero (n := 4) (by norm_num)).div_const 120)
    simp only [zero_div, add_zero] at h
    exact h
  -- the remainder terms vanish
  have hr : Tendsto (fun x => x ^ 2 * coshRemainder x) (𝓝[≠] 0) (𝓝 0) :=
    h2.zero_mul_isBoundedUnder_le hc
  have hq : Tendsto (fun x => x ^ 2 * sinhRemainder x) (𝓝[≠] 0) (𝓝 0) :=
    h2.zero_mul_isBoundedUnder_le hs
  have hR : Tendsto (fun x => x ^ 2 * coshRemainder x * (2 * Q x + 2 - 24 * P x)
      + x ^ 2 * sinhRemainder x * (2 * P x + 1)
      + x ^ 4 * (x ^ 2 * coshRemainder x) * (x ^ 2 * sinhRemainder x) * 2
      - 12 * (x ^ 2 * coshRemainder x) * (x ^ 2 * coshRemainder x) * x ^ 4)
      (𝓝[≠] 0) (𝓝 0) := by
    have h := ((((hr.mul (((hQt.const_mul 2).add_const 2).sub (hPt.const_mul 24))).add
      (hq.mul ((hPt.const_mul 2).add_const 1))).add
      ((((tendsto_pow_zero (n := 4) (by norm_num)).mul hr).mul hq).mul_const 2)).sub
      (((hr.const_mul 12).mul hr).mul (tendsto_pow_zero (n := 4) (by norm_num))))
    simp only [zero_mul, mul_zero, add_zero, sub_zero] at h
    exact h
  have hnum : Tendsto (fun x : ℝ => -(1 / 720) - x ^ 2 / 4320
      + (x ^ 2 * coshRemainder x * (2 * Q x + 2 - 24 * P x)
      + x ^ 2 * sinhRemainder x * (2 * P x + 1)
      + x ^ 4 * (x ^ 2 * coshRemainder x) * (x ^ 2 * sinhRemainder x) * 2
      - 12 * (x ^ 2 * coshRemainder x) * (x ^ 2 * coshRemainder x) * x ^ 4))
      (𝓝[≠] 0) (𝓝 (-(1 / 720))) := by
    have h := ((h2.div_const 4320).const_sub (-(1 / 720))).add hR
    simp only [zero_div, sub_zero, add_zero] at h
    exact h
  have h := hnum.div ((hA.pow 2).const_mul 2) (by norm_num)
  have e : -(1 / 720 : ℝ) / (2 * (1 / 2) ^ 2) = -(1 / 360) := by norm_num
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hA.eventually_ne (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    with x hx hA0
  have hx0 : x ≠ 0 := hx
  rw [Pi.div_apply, cosh_sub_one_eq hx0, sinh_eq_mul_sinhPart hx0]
  field_simp
  simp only [coshPart, sinhPart, hP, hQ]
  ring

end PhysicsMath.Mathematics
