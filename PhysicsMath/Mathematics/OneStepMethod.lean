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
  have hcell : ∀ i < N, ∀ x ∈ Icc (i * h) ((i + 1) * h), x ∈ Icc 0 (N * h) := fun i hi x hx => by
    have h1 : ((i : ℝ) + 1) ≤ N := by exact_mod_cast hi
    exact ⟨(by positivity : 0 ≤ i * h).trans hx.1, hx.2.trans (mul_le_mul_of_nonneg_right h1 hh)⟩
  have hle : ∀ i : ℕ, (i : ℝ) * h ≤ (i + 1) * h := fun i => by linarith
  have hint : ∀ (i : ℕ) (x : ℝ), (i : ℝ) * h ≤ x → ∫ t in i * h..x, A t (Y t) = Y x - Y (i * h) :=
    fun i x _ => intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hY t)
      ((hA.clm_apply hYc).intervalIntegrable _ _)
  -- the solution changes by at most `K B h` on a cell
  have hosc : ∀ i < N, ∀ x ∈ Icc (i * h) ((i + 1) * h), ‖Y x - Y (i * h)‖ ≤ K * B * h :=
    fun i hi x hx => by
      rw [← hint i x hx.1]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K * B) fun t ht => ?_).trans
        (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK0 hB0))
      · rw [uIoc_of_le hx.1] at ht
        exact (A t).le_of_opNorm_le_of_le (hK t) (hYB t (hcell i hi t ⟨ht.1.le, ht.2.trans hx.2⟩))
      · rw [abs_of_nonneg (sub_nonneg.2 hx.1)]
        linarith [hx.2]
  have hstep : ∀ i < N, ‖y (i + 1) - Y ((i + 1 : ℕ) * h)‖
      ≤ (1 + (K + ε) * h) * ‖y i - Y (i * h)‖ + h * (B * (ε + K ^ 2 * h)) := fun i hi => by
    have h1 : y (i + 1) - Y ((i + 1 : ℕ) * h)
        = (y (i + 1) - y i - ∫ x in i * h..(i + 1) * h, A x (y i))
          + (y i - Y (i * h)) + (∫ x in i * h..(i + 1) * h, A x (y i - Y (i * h)))
          - ∫ x in i * h..(i + 1) * h, A x (Y x - Y (i * h)) := by
      simp only [map_sub]
      rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub, hint i _ (hle i)]
      · push_cast
        abel
      all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
    have hw : |(i + 1) * h - i * h| = h := by rw [← sub_mul, add_sub_cancel_left, one_mul,
      abs_of_nonneg hh]
    have h2 : ‖∫ x in i * h..(i + 1) * h, A x (y i - Y (i * h))‖ ≤ K * ‖y i - Y (i * h)‖ * h := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t _ =>
        (A t).le_of_opNorm_le (hK t) _).trans_eq ?_
      rw [hw]
    have h3 : ‖∫ x in i * h..(i + 1) * h, A x (Y x - Y (i * h))‖ ≤ K * (K * B * h) * h := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht =>
        (A t).le_of_opNorm_le_of_le (hK t) (hosc i hi t ?_)).trans_eq ?_
      · rw [uIoc_of_le (hle i)] at ht
        exact ⟨ht.1.le, ht.2⟩
      · rw [hw]
    have h4 : ‖y i‖ ≤ ‖y i - Y (i * h)‖ + B := by
      have := norm_add_le (y i - Y (i * h)) (Y (i * h))
      rw [sub_add_cancel] at this
      linarith [hYB _ (hcell i hi _ (left_mem_Icc.2 (hle i)))]
    have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hε hh)
    rw [h1]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) h2)) h3).trans ?_)
    linarith [hy i hi]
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
