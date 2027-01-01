module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Inequalities for hyperbolic functions

Pure analysis; no physical assumption is used.

## Main results
- `sinh_lt_mul_cosh`: `sinh x < x cosh x` for `x > 0`
- `sinh_div_sinh_le`: `sinh x / sinh y ≤ e^{x-y}` for `x ≤ y`, `y > 0`
- `strictMonoOn_mul_tanh`, `exists_mul_tanh_eq_one`: `x tanh x = 1` has exactly one positive
  solution, between `1.195` and `1.205`
- `mul_cosh_lt_mul_sinh`: `μ cosh μ < (0.1024 + 1 + μ²/4) sinh μ`
-/

@[expose] public section

open Set Real

namespace PhysicsMath.Mathematics

/-- `tanh x < x` for `x > 0`, in the form `sinh x < x cosh x`. -/
theorem sinh_lt_mul_cosh {x : ℝ} (hx : 0 < x) : sinh x < x * cosh x := by
  have d : ∀ y : ℝ, HasDerivAt (fun y => y * cosh y - sinh y) (y * sinh y) y := fun y =>
    (((hasDerivAt_id y).mul (hasDerivAt_cosh y)).sub (hasDerivAt_sinh y)).congr_deriv
      (by simp only [id_eq]; ring)
  have h := strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
    (f := fun y => y * cosh y - sinh y)
    (fun y _ => (d y).continuousAt.continuousWithinAt) (fun y hy => by
      rw [interior_Ici] at hy
      rw [(d y).deriv]
      exact mul_pos hy (sinh_pos_iff.2 hy))
    self_mem_Ici (mem_Ici.2 hx.le) hx
  simp only [zero_mul, sinh_zero, sub_zero] at h
  linarith

theorem strictMono_tanh' : StrictMono tanh := by
  intro a b hab
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, div_lt_div_iff₀ (cosh_pos a) (cosh_pos b)]
  have h := sinh_pos_iff.2 (sub_pos.2 hab)
  rw [sinh_sub] at h
  linarith

/-- `x tanh x` is strictly increasing for `x ≥ 0`. -/
theorem strictMonoOn_mul_tanh : StrictMonoOn (fun x => x * tanh x) (Ici 0) := by
  intro a ha b _ hab
  have hb : 0 < b := lt_of_le_of_lt ha hab
  have hta : 0 ≤ tanh a := by simpa using strictMono_tanh'.monotone (show (0 : ℝ) ≤ a from ha)
  exact (mul_le_mul_of_nonneg_right hab.le hta).trans_lt
    (mul_lt_mul_of_pos_left (strictMono_tanh' hab) hb)

private theorem mul_tanh_eq (x : ℝ) : x * tanh x = x * (exp (2 * x) - 1) / (exp (2 * x) + 1) := by
  have h : exp (2 * x) = exp x * exp x := by rw [two_mul, exp_add]
  have e : exp (-x) * exp x = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have p := exp_pos x
  have q := exp_pos (-x)
  rw [tanh_eq, h, mul_div_assoc]
  congr 1
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-(2 * exp x)) * e

private theorem exp_bounds_cutoff : exp 2.39 < 11.1 ∧ 10.9 < exp 2.41 := by
  have h1 := exp_one_lt_d9
  have h2 := exp_one_gt_d9
  have two : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
  have lo : exp 0.39 ≤ 1.478 := by
    have h := exp_bound' (x := 0.39) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    refine h.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hi : 1.5 ≤ exp 0.41 := by
    have h := sum_le_exp_of_nonneg (x := 0.41) (by norm_num) 5
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have p := exp_pos 0.39
  constructor
  · rw [show (2.39 : ℝ) = 2 + 0.39 by norm_num, exp_add, two]
    have h3 : exp 1 * exp 1 < 7.3891 := by nlinarith [exp_pos 1]
    nlinarith
  · rw [show (2.41 : ℝ) = 2 + 0.41 by norm_num, exp_add, two]
    have h3 : 7.389 < exp 1 * exp 1 := by nlinarith [exp_pos 1]
    nlinarith

/-- `x tanh x = 1` has a positive solution between `1.195` and `1.205`, and no other one. -/
theorem exists_mul_tanh_eq_one :
    ∃ x, 1.195 < x ∧ x < 1.205 ∧ x * tanh x = 1 ∧ ∀ y, 0 ≤ y → y * tanh y = 1 → y = x := by
  obtain ⟨b1, b2⟩ := exp_bounds_cutoff
  have lo : (1.195 : ℝ) * tanh 1.195 < 1 := by
    rw [mul_tanh_eq, div_lt_one (by positivity), show (2 : ℝ) * 1.195 = 2.39 by norm_num]
    linarith
  have hi : 1 < (1.205 : ℝ) * tanh 1.205 := by
    rw [mul_tanh_eq, one_lt_div (by positivity), show (2 : ℝ) * 1.205 = 2.41 by norm_num]
    linarith
  have c : Continuous fun x : ℝ => x * tanh x := by
    have : (fun x : ℝ => x * tanh x) = fun x => x * (sinh x / cosh x) := by
      funext x
      rw [tanh_eq_sinh_div_cosh]
    rw [this]
    exact continuous_id.mul (continuous_sinh.div continuous_cosh fun x => (cosh_pos x).ne')
  obtain ⟨x, hx, h⟩ := intermediate_value_Ioo (by norm_num : (1.195 : ℝ) ≤ 1.205) c.continuousOn
    ⟨lo, hi⟩
  refine ⟨x, hx.1, hx.2, h, fun y hy e => ?_⟩
  have h0 : (0 : ℝ) ≤ x := le_trans (by norm_num) hx.1.le
  exact strictMonoOn_mul_tanh.injOn hy h0 (e.trans h.symm)

/-- `μ cosh μ < (1.1024 + μ²/4) sinh μ` for `μ > 0`. -/
theorem mul_cosh_lt_mul_sinh {x : ℝ} (hx : 0 < x) :
    x * cosh x < (1.1024 + x ^ 2 / 4) * sinh x := by
  set f : ℕ → ℝ := fun n => x ^ (2 * n + 1) / (2 * n + 1).factorial with hf
  have hs : HasSum f (sinh x) := hasSum_sinh x
  -- `x² sinh x / 4` as a series in the same powers
  set g : ℕ → ℝ := fun n => (2 * n) * (2 * n + 1) / 4 * f n with hg
  have hg1 : ∀ n, g (n + 1) = x ^ 2 / 4 * f n := by
    intro n
    have e : ((2 * (n + 1) + 1).factorial : ℝ)
        = (2 * n + 3) * (2 * n + 2) * (2 * n + 1).factorial := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by ring, Nat.factorial_succ,
        Nat.factorial_succ]
      push_cast
      ring
    have p : x ^ (2 * (n + 1) + 1) = x ^ 2 * x ^ (2 * n + 1) := by
      rw [← pow_add]
      ring_nf
    have h0 : ((2 * n + 1).factorial : ℝ) ≠ 0 := by positivity
    simp only [hg, hf, e, p]
    push_cast
    field_simp
    ring
  have hgs : HasSum g (x ^ 2 / 4 * sinh x) := by
    have h : HasSum (fun n => g (n + 1)) (x ^ 2 / 4 * sinh x) := by
      simp only [hg1]
      exact hs.mul_left _
    have := (hasSum_nat_add_iff 1).1 h
    simpa [hg] using this
  have hc : HasSum (fun n => (2 * n + 1) * f n) (x * cosh x) := by
    have e : ∀ n : ℕ, (2 * n + 1 : ℝ) * f n = x * (x ^ (2 * n) / (2 * n).factorial) := by
      intro n
      have h0 : ((2 * n).factorial : ℝ) ≠ 0 := by positivity
      simp only [hf, Nat.factorial_succ, pow_succ]
      push_cast
      field_simp
    simp only [e]
    exact (hasSum_cosh x).mul_left x
  have h := ((hs.mul_left 1.1024).add hgs).sub hc
  have pos : ∀ n ∉ Finset.range 4,
      0 ≤ 1.1024 * f n + g n - (2 * n + 1) * f n := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hfn : 0 ≤ f n := by positivity
    have e : 1.1024 * f n + g n - (2 * n + 1) * f n
        = (1.1024 + (2 * n + 1) * (n - 2) / 2) * f n := by
      simp only [hg]
      ring
    rw [e]
    refine mul_nonneg ?_ hfn
    have : 0 ≤ (2 * (n : ℝ) + 1) * (n - 2) := mul_nonneg (by positivity) (by linarith)
    linarith
  have le := sum_le_hasSum (Finset.range 4) pos h
  have s : 0 < x ^ 2 := by positivity
  have poly : 0 < 0.1024 - 0.3976 / 6 * x ^ 2 + 1.1024 / 120 * (x ^ 2) ^ 2
      + 4.6024 / 5040 * (x ^ 2) ^ 3 := by
    nlinarith [mul_nonneg s.le (sq_nonneg (x ^ 2 - 2.8)), sq_nonneg (x ^ 2 - 2.8)]
  have sum : ∑ n ∈ Finset.range 4, (1.1024 * f n + g n - (2 * n + 1) * f n)
      = x * (0.1024 - 0.3976 / 6 * x ^ 2 + 1.1024 / 120 * (x ^ 2) ^ 2
        + 4.6024 / 5040 * (x ^ 2) ^ 3) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hg, hf, Nat.factorial]
    push_cast
    ring
  rw [sum] at le
  have := mul_pos hx poly
  nlinarith

/-- `sinh x / sinh y ≤ e^{x-y}` for `x ≤ y` and `y > 0`. -/
theorem sinh_div_sinh_le {x y : ℝ} (hxy : x ≤ y) (hy : 0 < y) :
    sinh x / sinh y ≤ exp (x - y) := by
  rw [div_le_iff₀ (sinh_pos_iff.2 hy), sinh_eq, sinh_eq, ← mul_div_assoc,
    div_le_div_iff_of_pos_right zero_lt_two, mul_sub, ← exp_add, ← exp_add,
    sub_add_cancel]
  refine sub_le_sub_left (exp_le_exp.2 ?_) _
  linarith

end PhysicsMath.Mathematics
