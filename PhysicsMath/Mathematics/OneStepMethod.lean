module

public import Mathlib.Analysis.ODE.DiscreteGronwall
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-step methods for linear differential equations

Let `Y' = A(x) Y` with a continuous and bounded `A`, and let `y (j+1)` follow from `y j` by a step
that is equal to `1 + ∫ A` over an interval of the length `h`, up to an error `ε h ‖y j‖`. Then
after `N` steps the distance between `y` and `Y` is at most a constant times the initial distance
plus `ε + K² h`, where the constant depends only on the length `N h` and the bound `K` of `‖A‖`.
Pure mathematics; no physical assumption is used.

## Main results
- `norm_le_mul_exp_of_linear`: the growth of a solution
- `norm_sub_le_of_one_step`: **the error of a one-step method**
-/

@[expose] public section

open MeasureTheory Set

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : ℝ → E →L[ℝ] E} {Y : ℝ → E}
  {K : ℝ}

/-- A solution of `Y' = A Y` with `‖A‖ ≤ K` grows at most as `e^{Kx}`. -/
theorem norm_le_mul_exp_of_linear (hY : ∀ x, HasDerivAt Y (A x (Y x)) x) (hK : ∀ x, ‖A x‖ ≤ K)
    {x : ℝ} (hx : 0 ≤ x) : ‖Y x‖ ≤ ‖Y 0‖ * Real.exp (K * x) := by
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := Y) (f' := fun x => A x (Y x))
    (δ := ‖Y 0‖) (K := K) (ε := 0) (a := 0) (b := x)
    (fun t _ => (hY t).continuousAt.continuousWithinAt) (fun t _ => (hY t).hasDerivWithinAt) le_rfl
    (fun t _ => by
      rw [add_zero]
      exact (A t).le_of_opNorm_le (hK t) _) x (right_mem_Icc.2 hx)
  rwa [gronwallBound_ε0, sub_zero] at h

variable [CompleteSpace E]

/-- **The error after one step** from `s` to `s + h`: if the solution is at most `B` there and `y'`
differs by at most `ε h ‖y‖` from one step of Euler from `y`, then the error grows by the factor
`1 + (K + ε) h` and by at most `h B (ε + K² h)`. -/
private theorem norm_oneStep_error_le (hA : Continuous A) (hY : ∀ x, HasDerivAt Y (A x (Y x)) x)
    (hK : ∀ x, ‖A x‖ ≤ K) {ε h s B : ℝ} (hε : 0 ≤ ε) (hh : 0 ≤ h)
    (hB : ∀ x ∈ Icc s (s + h), ‖Y x‖ ≤ B) {y y' : E}
    (hy : ‖y' - y - ∫ x in s..s + h, A x y‖ ≤ ε * h * ‖y‖) :
    ‖y' - Y (s + h)‖ ≤ (1 + (K + ε) * h) * ‖y - Y s‖ + h * (B * (ε + K ^ 2 * h)) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hs : s ≤ s + h := le_add_of_nonneg_right hh
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB s (left_mem_Icc.2 hs))
  have hYc : Continuous Y := continuous_iff_continuousAt.2 fun x => (hY x).continuousAt
  have hint : ∀ x : ℝ, ∫ t in s..x, A t (Y t) = Y x - Y s := fun x =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hY t)
      ((hA.clm_apply hYc).intervalIntegrable _ _)
  -- the solution changes by at most `K B h`
  have hosc : ∀ x ∈ Icc s (s + h), ‖Y x - Y s‖ ≤ K * B * h := fun x hx => by
    rw [← hint x]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K * B) fun t ht => ?_).trans
      (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK0 hB0))
    · rw [uIoc_of_le hx.1] at ht
      exact (A t).le_of_opNorm_le_of_le (hK t) (hB t ⟨ht.1.le, ht.2.trans hx.2⟩)
    · rw [abs_of_nonneg (sub_nonneg.2 hx.1)]
      linarith [hx.2]
  have h1 : y' - Y (s + h)
      = (y' - y - ∫ x in s..s + h, A x y) + (y - Y s) + (∫ x in s..s + h, A x (y - Y s))
        - ∫ x in s..s + h, A x (Y x - Y s) := by
    simp only [map_sub]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub, hint]
    · abel
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hw : |s + h - s| = h := by rw [add_sub_cancel_left, abs_of_nonneg hh]
  have h2 : ‖∫ x in s..s + h, A x (y - Y s)‖ ≤ K * ‖y - Y s‖ * h := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t _ =>
      (A t).le_of_opNorm_le (hK t) _).trans_eq ?_
    rw [hw]
  have h3 : ‖∫ x in s..s + h, A x (Y x - Y s)‖ ≤ K * (K * B * h) * h := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht =>
      (A t).le_of_opNorm_le_of_le (hK t) (hosc t ?_)).trans_eq ?_
    · rw [uIoc_of_le hs] at ht
      exact ⟨ht.1.le, ht.2⟩
    · rw [hw]
  have h4 : ‖y‖ ≤ ‖y - Y s‖ + B := by
    have := norm_add_le (y - Y s) (Y s)
    rw [sub_add_cancel] at this
    linarith [hB s (left_mem_Icc.2 hs)]
  have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hε hh)
  rw [h1]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) h2)) h3).trans ?_)
  linarith

/-- **The error of a one-step method** for `Y' = A Y`. -/
theorem norm_sub_le_of_one_step (hA : Continuous A) (hY : ∀ x, HasDerivAt Y (A x (Y x)) x)
    (hK : ∀ x, ‖A x‖ ≤ K) {ε h : ℝ} (hε : 0 ≤ ε) (hh : 0 ≤ h) {N : ℕ} {y : ℕ → E}
    (hy : ∀ j < N, ‖y (j + 1) - y j - ∫ x in j * h..(j + 1) * h, A x (y j)‖ ≤ ε * h * ‖y j‖)
    {j : ℕ} (hj : j ≤ N) :
    ‖y j - Y (j * h)‖ ≤ (‖y 0 - Y 0‖ + N * h * (‖Y 0‖ * Real.exp (K * (N * h)) * (ε + K ^ 2 * h)))
      * Real.exp (N * h * (K + ε)) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  set B := ‖Y 0‖ * Real.exp (K * (N * h)) with hB
  have hB0 : 0 ≤ B := by positivity
  have hYB : ∀ x ∈ Icc 0 (N * h), ‖Y x‖ ≤ B := fun x hx =>
    (norm_le_mul_exp_of_linear hY hK hx.1).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx.2 hK0)) (norm_nonneg _))
  have hYc : Continuous Y := continuous_iff_continuousAt.2 fun x => (hY x).continuousAt
  have hcell : ∀ i < N, ∀ x ∈ Icc (i * h) (i * h + h), x ∈ Icc 0 (N * h) := fun i hi x hx => by
    have h1 : ((i : ℝ) + 1) ≤ N := by exact_mod_cast hi
    refine ⟨(by positivity : 0 ≤ i * h).trans hx.1, hx.2.trans ?_⟩
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right h1 hh
  have hstep : ∀ i < N, ‖y (i + 1) - Y ((i + 1 : ℕ) * h)‖
      ≤ (1 + (K + ε) * h) * ‖y i - Y (i * h)‖ + h * (B * (ε + K ^ 2 * h)) := fun i hi => by
    have hw : ((i + 1 : ℕ) : ℝ) * h = i * h + h := by
      push_cast
      ring
    rw [hw]
    refine norm_oneStep_error_le hA hY hK hε hh (fun x hx => hYB x (hcell i hi x hx)) ?_
    rw [← hw, Nat.cast_add_one]
    exact hy i hi
  -- the sequence of the errors, continued by zero after the last step
  have hg := discrete_gronwall (n₀ := 0)
    (u := fun i => if i ≤ N then ‖y i - Y (i * h)‖ else 0)
    (c := fun _ => (K + ε) * h) (b := fun _ => h * (B * (ε + K ^ 2 * h))) (by
      simp only [Nat.zero_le, ite_true]
      positivity) (fun i _ => by
        by_cases hi : i + 1 ≤ N
        · rw [ite_eq_left hi, ite_eq_left (by omega)]
          exact hstep i hi
        · rw [ite_eq_right hi]
          have : 0 ≤ if i ≤ N then ‖y i - Y (i * h)‖ else 0 := by split_ifs <;> positivity
          positivity) (fun _ _ => by positivity) (fun _ _ => by positivity) (Nat.zero_le j)
  simp only [ite_eq_left hj, Nat.zero_le, ite_true, Nat.cast_zero, zero_mul, Finset.sum_const,
    Nat.card_Ico, tsub_zero, nsmul_eq_mul] at hg
  have hjN : (j : ℝ) ≤ N := Nat.cast_le.2 hj
  refine hg.trans (mul_le_mul (add_le_add le_rfl ?_) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    (by positivity))
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hjN hh) (by positivity)
  · calc (j : ℝ) * ((K + ε) * h) ≤ N * ((K + ε) * h) :=
          mul_le_mul_of_nonneg_right hjN (by positivity)
      _ = N * h * (K + ε) := by ring

end PhysicsMath.Mathematics
