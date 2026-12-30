module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import PhysicsMath.ClassicalMechanics.Oscillations.ShakenPendulum
public import PhysicsMath.Mathematics.UnimodularRecurrence

/-!
# Stability of the shaken inverted pendulum

The motions of the shaken inverted pendulum of `ShakenPendulum.lean` follow the matrix over one
period, whose determinant is one. All motions are bounded if `|trace| < 2`, and some are unbounded
if `|trace| > 2`.

## Inputs
Those of `ShakenPendulum.lean`.

## Main results
- `IsShakenPendulumMotion.bounded_of_abs_trace_lt`
- `exists_unbounded_of_two_lt_abs_trace`

## Not covered
The boundary `|trace| = 2`.

## References
- V. I. Arnold, *Mathematical Methods of Classical Mechanics*
-/

@[expose] public section

open Matrix Real Set Filter
open scoped Topology

namespace PhysicsMath.ClassicalMechanics.Oscillations

open PhysicsMath.Mathematics

variable {ω₀ d s : ℝ} {x v : ℝ → ℝ}

open scoped Matrix.Norms.Operator in
/-- **All motions are bounded if `|trace| < 2`.** -/
theorem IsShakenPendulumMotion.bounded_of_abs_trace_lt (h : IsShakenPendulumMotion ω₀ d s x v)
    (hd : ω₀ ^ 2 < d ^ 2) (hs : 0 < s) (ht : |(periodMatrix ω₀ d s).trace| < 2) :
    ∃ C, ∀ t, |x t| ≤ C ∧ |v t| ≤ C := by
  set P := periodMatrix ω₀ d s with hP
  set κ := growthRate ω₀ d with hκ
  set ν := shakenFrequency ω₀ d with hν
  -- the states at the beginning of the periods obey a recurrence
  set z : ℤ → Fin 2 → ℝ := fun n => ![x (2 * n * s), v (2 * n * s)] with hz
  have hstep : ∀ n, z (n + 1) = P *ᵥ z n := fun n => h.state_period hd hs.le n
  have hrec : ∀ n, z (n + 1) + z (n - 1) = P.trace • z n := fun n => by
    have h1 : z n = P *ᵥ z (n - 1) := by rw [← hstep, sub_add_cancel]
    have hCH := mul_self_add_det_smul_one P
    rw [det_periodMatrix hd, one_smul] at hCH
    rw [hstep n, h1, mulVec_mulVec, ← smul_mulVec, ← hCH, add_mulVec, one_mulVec]
  obtain ⟨Y, hY⟩ := exists_norm_le_of_recurrence ht hrec
  -- the flows within one period are bounded
  have hbound : ∀ F : ℝ → Matrix (Fin 2) (Fin 2) ℝ, Continuous F →
      ∃ B, ∀ τ ∈ Icc 0 s, ‖F τ‖ ≤ B := fun F hF =>
    isCompact_Icc.exists_bound_of_continuousOn hF.continuousOn
  obtain ⟨A, hA⟩ := hbound (hyperbolicFlow κ) <| by
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [hyperbolicFlow] <;> fun_prop
  obtain ⟨B, hB⟩ := hbound (oscillatorFlow ν) <| by
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [oscillatorFlow] <;> fun_prop
  have h0 : (0 : ℝ) ∈ Icc 0 s := left_mem_Icc.2 hs.le
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 h0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 h0)
  have hY0 : 0 ≤ Y := (norm_nonneg _).trans (hY 0)
  have happly : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ) (m c : ℝ), 0 ≤ m →
      ‖M‖ ≤ m → ‖w‖ ≤ c → ‖M *ᵥ w‖ ≤ m * c := fun M w m c hm hM hw =>
    (linfty_opNorm_mulVec M w).trans (mul_le_mul hM hw (norm_nonneg _) hm)
  refine ⟨max (A * Y) (B * (A * Y)), fun t => ?_⟩
  suffices hsuff : ‖![x t, v t]‖ ≤ max (A * Y) (B * (A * Y)) from
    ⟨(norm_le_pi_norm ![x t, v t] 0).trans hsuff, (norm_le_pi_norm ![x t, v t] 1).trans hsuff⟩
  set n : ℤ := ⌊t / (2 * s)⌋ with hn
  have h1 : (n : ℝ) * (2 * s) ≤ t := (le_div_iff₀ (by positivity)).1 (Int.floor_le _)
  have h2 : t < (n + 1) * (2 * s) :=
    (div_lt_iff₀ (by positivity)).1 (Int.lt_floor_add_one _)
  rcases le_or_gt (t - 2 * n * s) s with hτ | hτ
  · have hτ' : t - 2 * n * s ∈ Icc 0 s := ⟨by linear_combination h1, hτ⟩
    have h3 := h.state_first (growthRate_pos hd).ne' n hτ'
    rw [add_sub_cancel] at h3
    rw [h3]
    exact (happly _ _ A Y hA0 (hA _ hτ') (hY n)).trans (le_max_left _ _)
  · have hτ' : t - (2 * n + 1) * s ∈ Icc 0 s := ⟨by linear_combination hτ.le,
      by linear_combination h2.le⟩
    have h3 := h.state_second hd n hτ'
    have h4 := h.state_first (growthRate_pos hd).ne' n (right_mem_Icc.2 hs.le)
    rw [add_sub_cancel] at h3
    rw [show 2 * n * s + s = (2 * n + 1) * s by ring] at h4
    rw [h3, h4]
    exact (happly _ _ B (A * Y) hB0 (hB _ hτ')
      (happly _ _ A Y hA0 (hA _ (right_mem_Icc.2 hs.le)) (hY n))).trans (le_max_right _ _)

/-- **Some motion is unbounded if `|trace| > 2`.** -/
theorem exists_unbounded_of_two_lt_abs_trace (hd : ω₀ ^ 2 < d ^ 2) (hs : 0 < s)
    (ht : 2 < |(periodMatrix ω₀ d s).trace|) :
    ∃ x v, IsShakenPendulumMotion ω₀ d s x v ∧ ∀ C, ∃ t, 0 ≤ t ∧ C < |x t| := by
  set P := periodMatrix ω₀ d s with hP
  set T := P.trace with hT
  -- a real eigenvalue of modulus larger than one
  obtain ⟨lam, hroot, hlam⟩ : ∃ lam : ℝ, lam ^ 2 - T * lam + 1 = 0 ∧ 1 < |lam| := by
    have hD : 0 ≤ T ^ 2 - 4 := by
      have := sq_abs T
      nlinarith
    have hr := sq_sqrt hD
    have hr0 := sqrt_nonneg (T ^ 2 - 4)
    rcases le_total 0 T with h0 | h0
    · rw [abs_of_nonneg h0] at ht
      refine ⟨(T + √(T ^ 2 - 4)) / 2, by linear_combination hr / 4, ?_⟩
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    · rw [abs_of_nonpos h0] at ht
      refine ⟨(T - √(T ^ 2 - 4)) / 2, by linear_combination hr / 4, ?_⟩
      exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  have hsing : (P - lam • 1).det = 0 := by
    have hdet : P.det = 1 := det_periodMatrix hd s
    rw [det_fin_two] at hdet
    rw [hT, trace_fin_two] at hroot
    rw [det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one,
      one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), one_apply_ne (show (1 : Fin 2) ≠ 0 by decide),
      mul_zero, sub_zero]
    linear_combination hroot + hdet
  obtain ⟨y, hy, hPy⟩ := exists_mulVec_eq_zero_iff.2 hsing
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hPy
  obtain ⟨x, v, h, hx0, hv0⟩ := exists_isShakenPendulumMotion hd hs y
  have hstate : ∀ n : ℕ, ![x (2 * n * s), v (2 * n * s)] = lam ^ n • y := by
    intro n
    induction n with
    | zero =>
      ext i
      fin_cases i <;> simp [hx0, hv0]
    | succ n ih =>
      have h1 := h.state_period hd hs.le n
      simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, ← hP] at h1
      rw [Nat.cast_succ, h1, ih, mulVec_smul, hPy, smul_smul, pow_succ]
  -- a time within the period at which the eigenvector gives a nonzero angle
  obtain ⟨τ, hτ, c, hc, hxc⟩ : ∃ τ, 0 ≤ τ ∧ ∃ c : ℝ, c ≠ 0 ∧
      ∀ n : ℕ, x (2 * n * s + τ) = lam ^ n * c := by
    by_cases hy0 : y 0 = 0
    · have hy1 : y 1 ≠ 0 := fun h1 => hy (funext fun i => by
        fin_cases i
        exacts [hy0, h1])
      have hκ := growthRate_pos hd
      refine ⟨s, hs.le, sinh (growthRate ω₀ d * s) / growthRate ω₀ d * y 1,
        mul_ne_zero (div_ne_zero (sinh_pos_iff.2 (mul_pos hκ hs)).ne' hκ.ne') hy1, fun n => ?_⟩
      have h1 := h.state_first (growthRate_pos hd).ne' n (right_mem_Icc.2 hs.le)
      rw [Int.cast_natCast, hstate] at h1
      have h2 := congrFun h1 0
      simp only [hyperbolicFlow, mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
        smul_eq_mul, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, hy0,
        mul_zero, zero_add] at h2
      rw [h2]
      ring
    · refine ⟨0, le_rfl, y 0, hy0, fun n => ?_⟩
      have h1 := congrFun (hstate n) 0
      rwa [add_zero]
  refine ⟨x, v, h, fun C => ?_⟩
  have h1 : Tendsto (fun n : ℕ => |lam| ^ n * |c|) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hlam).atTop_mul_const (abs_pos.2 hc)
  obtain ⟨n, hn⟩ := (h1.eventually_gt_atTop C).exists
  refine ⟨2 * n * s + τ, by positivity, ?_⟩
  rwa [hxc, abs_mul, abs_pow]

end PhysicsMath.ClassicalMechanics.Oscillations
