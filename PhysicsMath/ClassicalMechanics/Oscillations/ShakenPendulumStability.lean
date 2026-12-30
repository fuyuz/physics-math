module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import PhysicsMath.ClassicalMechanics.Oscillations.ShakenPendulum

/-!
# Stability of the shaken inverted pendulum

The motions of the shaken inverted pendulum of `ShakenPendulum.lean` follow the matrix over one
period, whose determinant is one. All motions are bounded if `|trace| < 2`, and some are unbounded
if `|trace| > 2`.

## Physical assumptions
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

variable {ω₀ d s : ℝ} {x v : ℝ → ℝ}

/-- **All motions are bounded if `|trace| < 2`.** -/
theorem IsShakenPendulumMotion.bounded_of_abs_trace_lt (h : IsShakenPendulumMotion ω₀ d s x v)
    (hd : ω₀ ^ 2 < d ^ 2) (hs : 0 < s) (ht : |(periodMatrix ω₀ d s).trace| < 2) :
    ∃ C, ∀ t, |x t| ≤ C ∧ |v t| ≤ C := by
  set P := periodMatrix ω₀ d s with hP
  set κ := growthRate ω₀ d with hκ
  set ν := shakenFrequency ω₀ d with hν
  have hdet : P 0 0 * P 1 1 - P 0 1 * P 1 0 = 1 := by
    rw [← det_fin_two, hP, det_periodMatrix hd]
  rw [trace_fin_two] at ht
  have hD : 0 < 4 - (P 0 0 + P 1 1) ^ 2 := by
    have := abs_lt.1 ht
    nlinarith
  -- an invariant quadratic form of the period map
  set q : ℝ → ℝ → ℝ := fun a b => P 1 0 * a ^ 2 + (P 1 1 - P 0 0) * a * b - P 0 1 * b ^ 2 with hq
  have hinv : ∀ n : ℤ, q (x (2 * n * s)) (v (2 * n * s)) = q (x 0) (v 0) := by
    have hstep : ∀ n : ℤ, q (x (2 * (n + 1 : ℤ) * s)) (v (2 * (n + 1 : ℤ) * s))
        = q (x (2 * n * s)) (v (2 * n * s)) := fun n => by
      have h1 := h.state_period hd hs.le n
      have e0 := congrFun h1 0
      have e1 := congrFun h1 1
      simp only [mulVec, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one,
        cons_val_fin_one, ← hP] at e0 e1
      rw [e0, e1]
      simp only [hq]
      linear_combination (P 1 0 * x (2 * n * s) ^ 2
        + (P 1 1 - P 0 0) * x (2 * n * s) * v (2 * n * s) - P 0 1 * v (2 * n * s) ^ 2) * hdet
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [hstep, ih]
    | pred n ih =>
      have h1 := hstep (-(n : ℤ) - 1)
      rw [sub_add_cancel] at h1
      rw [← h1, ih]
  set Q := q (x 0) (v 0) with hQ
  set Y := √(-(4 * P 0 1 * Q) / (4 - (P 0 0 + P 1 1) ^ 2))
    + √(4 * P 1 0 * Q / (4 - (P 0 0 + P 1 1) ^ 2)) with hY
  have hstate : ∀ n : ℤ, |x (2 * n * s)| ≤ Y ∧ |v (2 * n * s)| ≤ Y := by
    intro n
    have h1 := hinv n
    set a := x (2 * n * s)
    set b := v (2 * n * s)
    simp only [hq] at h1
    have ha : a ^ 2 ≤ -(4 * P 0 1 * Q) / (4 - (P 0 0 + P 1 1) ^ 2) := by
      rw [le_div_iff₀ hD, ← h1]
      refine le_of_sub_nonneg ?_
      have e : -(4 * P 0 1 * (P 1 0 * a ^ 2 + (P 1 1 - P 0 0) * a * b - P 0 1 * b ^ 2))
          - a ^ 2 * (4 - (P 0 0 + P 1 1) ^ 2) = (2 * P 0 1 * b - (P 1 1 - P 0 0) * a) ^ 2 := by
        linear_combination (4 * a ^ 2) * hdet
      rw [e]
      exact sq_nonneg _
    have hb : b ^ 2 ≤ 4 * P 1 0 * Q / (4 - (P 0 0 + P 1 1) ^ 2) := by
      rw [le_div_iff₀ hD, ← h1]
      refine le_of_sub_nonneg ?_
      have e : 4 * P 1 0 * (P 1 0 * a ^ 2 + (P 1 1 - P 0 0) * a * b - P 0 1 * b ^ 2)
          - b ^ 2 * (4 - (P 0 0 + P 1 1) ^ 2) = (2 * P 1 0 * a + (P 1 1 - P 0 0) * b) ^ 2 := by
        linear_combination (4 * b ^ 2) * hdet
      rw [e]
      exact sq_nonneg _
    exact ⟨(abs_le_sqrt ha).trans (le_add_of_nonneg_right (sqrt_nonneg _)),
      (abs_le_sqrt hb).trans (le_add_of_nonneg_left (sqrt_nonneg _))⟩
  -- the flows within one period are bounded
  have hcont : Continuous fun τ => (hyperbolicFlow κ τ, oscillatorFlow ν τ) := by
    refine Continuous.prodMk ?_ ?_
    · refine continuous_matrix fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [hyperbolicFlow] <;> fun_prop
    · refine continuous_matrix fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [oscillatorFlow] <;> fun_prop
  obtain ⟨B, hB⟩ : ∃ B, ∀ τ ∈ Icc 0 s, ∀ i j,
      |hyperbolicFlow κ τ i j| ≤ B ∧ |oscillatorFlow ν τ i j| ≤ B := by
    have hf : Continuous fun τ => ∑ i, ∑ j,
        (|hyperbolicFlow κ τ i j| + |oscillatorFlow ν τ i j|) :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        ((hcont.fst.matrix_elem i j).abs).add ((hcont.snd.matrix_elem i j).abs)
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 s) hf.continuousOn
    refine ⟨B, fun τ hτ i j => ?_⟩
    have h1 : |hyperbolicFlow κ τ i j| + |oscillatorFlow ν τ i j| ≤ B := by
      refine le_trans ?_ ((le_abs_self _).trans (hB τ hτ))
      refine le_trans ?_ (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ =>
        add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i))
      exact Finset.single_le_sum
        (f := fun l => |hyperbolicFlow κ τ i l| + |oscillatorFlow ν τ i l|)
        (fun l _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j)
    exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans h1,
      (le_add_of_nonneg_left (abs_nonneg _)).trans h1⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (left_mem_Icc.2 hs.le) 0 0).1
  have hY0 : 0 ≤ Y := by positivity
  have happly : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ) (m c : ℝ), 0 ≤ m →
      (∀ i j, |M i j| ≤ m) → (∀ j, |w j| ≤ c) → ∀ i, |(M *ᵥ w) i| ≤ 2 * m * c := by
    intro M w m c hm hM hw i
    rw [mulVec, dotProduct, Fin.sum_univ_two]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul (hM i 0) (hw 0) (abs_nonneg _) hm
    have h2 := mul_le_mul (hM i 1) (hw 1) (abs_nonneg _) hm
    linarith
  refine ⟨2 * B * Y + 2 * B * (2 * B * Y), fun t => ?_⟩
  suffices hsuff : ∀ i : Fin 2, |![x t, v t] i| ≤ 2 * B * Y + 2 * B * (2 * B * Y) from
    ⟨hsuff 0, hsuff 1⟩
  intro i
  set n : ℤ := ⌊t / (2 * s)⌋ with hn
  have h1 : (n : ℝ) * (2 * s) ≤ t := (le_div_iff₀ (by positivity)).1 (Int.floor_le _)
  have h2 : t < (n + 1) * (2 * s) :=
    (div_lt_iff₀ (by positivity)).1 (Int.lt_floor_add_one _)
  have hw : ∀ j, |![x (2 * n * s), v (2 * n * s)] j| ≤ Y := fun j => by
    fin_cases j
    exacts [(hstate n).1, (hstate n).2]
  have hfirst : 0 ≤ 2 * B * Y := by positivity
  rcases le_or_gt (t - 2 * n * s) s with hτ | hτ
  · have hτ' : t - 2 * n * s ∈ Icc 0 s := ⟨by linear_combination h1, hτ⟩
    have h3 := h.state_first hd n hτ'
    rw [add_sub_cancel] at h3
    rw [h3]
    refine (happly _ _ B Y hB0 (fun i j => (hB _ hτ' i j).1) hw i).trans ?_
    exact le_add_of_nonneg_right (by positivity)
  · have hτ' : t - (2 * n + 1) * s ∈ Icc 0 s := ⟨by linear_combination hτ.le,
      by linear_combination h2.le⟩
    have h3 := h.state_second hd n hτ'
    have h4 := h.state_first hd n (right_mem_Icc.2 hs.le)
    rw [add_sub_cancel] at h3
    rw [show 2 * n * s + s = (2 * n + 1) * s by ring] at h4
    rw [h3, h4]
    refine (happly _ _ B (2 * B * Y) hB0 (fun i j => (hB _ hτ' i j).2)
      (happly _ _ B Y hB0 (fun i j => (hB _ (right_mem_Icc.2 hs.le) i j).1) hw) i).trans ?_
    exact le_add_of_nonneg_left hfirst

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
      have h1 := h.state_first hd n (right_mem_Icc.2 hs.le)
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
