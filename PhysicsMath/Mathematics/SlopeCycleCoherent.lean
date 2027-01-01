module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import PhysicsMath.Mathematics.SlopeCycleCalculus

/-!
# The sharp inequality for a slope cycle with a small ratio `ρ`

For a slope cycle with `ρ Θ ≤ 1` the sum `Λ = ∑ (w i / p i - w (i+1) / e i)` is at most
`ρ ∑ log (e i / p i)`. The proof has two parts. The weights on the cycle cannot differ too much:
`(1 + w) (1 + ρ² - ρ² E) ≤ (1 + ρ²) E` with `E = exp (ρ Θ)`. In this range of weights the
certificate of `SlopeCycleCalculus` with the constant `C = 0` applies.

Pure mathematics; no physical assumption is used.

## Main results
- `le_bondWeight`: on a bond the weight is smallest at one of the ends
- `IsSlopeCycle.one_add_bondWeight_le`: the range of the weights
- `static_certificate`
- `IsSlopeCycle.sum_le_of_rho_mul_le_one`: **`Λ ≤ ρ ∑ log (e i / p i)` if `2π ≤ Θ ≤ 1/ρ`**
-/

@[expose] public section

open Finset Real Set

namespace PhysicsMath.Mathematics

/-- A function with a positive derivative on a closed interval grows from end to end. -/
theorem apply_lt_apply_of_hasDerivAt_pos {f f' : ℝ → ℝ} {p e : ℝ} (hpe : p < e)
    (hf : ∀ t ∈ Icc p e, HasDerivAt f (f' t) t) (h0 : ∀ t ∈ Icc p e, 0 < f' t) : f p < f e := by
  refine strictMonoOn_of_deriv_pos (convex_Icc p e)
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt) (fun t ht => ?_)
    (left_mem_Icc.2 hpe.le) (right_mem_Icc.2 hpe.le) hpe
  rw [(hf t (interior_subset ht)).deriv]
  exact h0 t (interior_subset ht)

/-- **On a bond the weight is smallest at one of the ends.** -/
theorem le_bondWeight {ρ κ p e t m : ℝ} (hm : 0 ≤ m) (hpe : p < e) (ht : t ∈ Icc p e)
    (h1 : m ≤ bondWeight ρ κ p) (h2 : m ≤ bondWeight ρ κ e) : m ≤ bondWeight ρ κ t := by
  rw [bondWeight, le_div_iff₀ (slopeQuad_pos ρ _)] at *
  have h3 := mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 h1)
  have h4 := mul_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 h2)
  have h5 := mul_nonneg (mul_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 ht.2))
    (mul_nonneg (by linarith : 0 ≤ 1 + m) (sub_pos.2 hpe).le)
  refine le_of_mul_le_mul_left (sub_nonneg.1 ?_) (sub_pos.2 hpe)
  refine (add_nonneg (add_nonneg h3 h4) h5).trans_eq ?_
  unfold slopeQuad
  ring

/-- Along a bond `log (1 + w)` decreases at most by the integral of the slope over the angle. -/
theorem log_one_add_bondWeight_sub_le {ρ κ p e : ℝ} (hp : 0 < p) (hpe : p ≤ e) (hκ : e < κ) :
    log (1 + bondWeight ρ κ p) - log (1 + bondWeight ρ κ e)
      ≤ (log (slopeQuad ρ e) - log (slopeQuad ρ p)) / 2
        + ρ * (arctan (e - ρ) - arctan (p - ρ)) := by
  have hpos : ∀ t ∈ Icc p e, 0 < t ∧ 0 < bondWeight ρ κ t := fun t ht =>
    ⟨hp.trans_le ht.1, bondWeight_pos (hp.trans_le ht.1) (ht.2.trans_lt hκ)⟩
  have key := apply_le_apply_of_hasDerivAt_nonneg (f := fun t => log (1 + bondWeight ρ κ t)
      + 1 / 2 * log (slopeQuad ρ t) + ρ * arctan (t - ρ)) hpe
    (fun t ht => ((((hasDerivAt_bondWeight (hpos t ht).1.ne').const_add 1).log
      (by linarith [(hpos t ht).2])).add ((hasDerivAt_log_slopeQuad ρ t).const_mul _)).add
      ((hasDerivAt_arctan_sub ρ t).const_mul ρ))
    (fun t ht => by
      obtain ⟨ht0, hw⟩ := hpos t ht
      have hQ := slopeQuad_pos ρ t
      have h2 : 0 ≤ (1 + ρ ^ 2) * bondWeight ρ κ t
          / (t * slopeQuad ρ t * (1 + bondWeight ρ κ t)) := by positivity
      refine h2.trans_eq ?_
      field_simp
      ring)
  linarith

theorem bond_length_nonneg {ρ p e : ℝ} (hp : 0 < p) (hpe : p ≤ e) :
    0 ≤ (log (slopeQuad ρ e) - log (slopeQuad ρ p)) / 2
      + ρ * (arctan (e - ρ) - arctan (p - ρ)) := by
  have key := apply_le_apply_of_hasDerivAt_nonneg (f := fun t =>
      1 / 2 * log (slopeQuad ρ t) + ρ * arctan (t - ρ)) hpe
    (fun t ht => ((hasDerivAt_log_slopeQuad ρ t).const_mul _).add
      ((hasDerivAt_arctan_sub ρ t).const_mul ρ))
    (fun t ht => by
      have ht0 := hp.trans_le ht.1
      have hQ := slopeQuad_pos ρ t
      have h2 : 0 ≤ t / slopeQuad ρ t := by positivity
      refine h2.trans_eq ?_
      field_simp
      ring)
  linarith

/-- **The static certificate.** With `μ = 3ρ + 1/ρ` and a suitable number `s` the inequality of
`bond_le_of_certificate` holds with `C = 0`, if the slope `P` with `P² = (1 + ρ²) w / (1 + w)`
satisfies `(1 + 3ρ²) P² + 2ρ (1 + ρ²) P ≤ (1 + ρ²)²`. -/
theorem static_certificate {ρ t w P : ℝ} (hρ : 0 < ρ) (ht : 0 < t) (hw : 0 < w) (hP : 0 < P)
    (hPw : P ^ 2 * (1 + w) = (1 + ρ ^ 2) * w)
    (h : (1 + 3 * ρ ^ 2) * P ^ 2 + 2 * ρ * (1 + ρ ^ 2) * P ≤ (1 + ρ ^ 2) ^ 2) :
    0 + (1 + ρ ^ 2) + 2 * w + (3 * ρ + 1 / ρ) * ρ
      ≤ t * ((3 * ρ + 1 / ρ) + 1 / 2 * (ρ * (1 + ρ ^ 2 + 2 * w) / ((1 + ρ ^ 2) * w)
          - (3 * ρ + 1 / ρ) / (1 + w)) * (1 + w))
        + (ρ * (1 + ρ ^ 2 + 2 * w) - 1 / 2 * (ρ * (1 + ρ ^ 2 + 2 * w) / ((1 + ρ ^ 2) * w)
          - (3 * ρ + 1 / ρ) / (1 + w)) * ((1 + ρ ^ 2) * w)) / t := by
  have hd : 0 < 1 + ρ ^ 2 - P ^ 2 := by
    refine pos_of_mul_pos_left (b := 1 + w) ?_ (by positivity)
    have : (1 + ρ ^ 2 - P ^ 2) * (1 + w) = 1 + ρ ^ 2 := by linear_combination -hPw
    rw [this]
    positivity
  have hw' : w = P ^ 2 / (1 + ρ ^ 2 - P ^ 2) := by
    rw [eq_div_iff hd.ne']
    linear_combination -hPw
  have h1 : 1 + w = (1 + ρ ^ 2) / (1 + ρ ^ 2 - P ^ 2) := by
    rw [hw']
    field_simp
    ring
  have h2 : 0 ≤ (1 / 2 * ((3 * ρ + 1 / ρ) + ρ * (1 + ρ ^ 2 + 2 * w) / P ^ 2)) * (t - P) ^ 2 / t
      + (P - ρ) ^ 2 * ((1 + ρ ^ 2) ^ 2 - ((1 + 3 * ρ ^ 2) * P ^ 2 + 2 * ρ * (1 + ρ ^ 2) * P))
        / (ρ * P * (1 + ρ ^ 2 - P ^ 2)) :=
    add_nonneg (by positivity) (div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.2 h))
      (by positivity))
  refine sub_nonneg.1 (h2.trans_eq ?_)
  rw [h1, hw']
  field_simp
  ring

namespace IsSlopeCycle

variable {N : ℕ} [NeZero N] {ρ Θ : ℝ} {p e w : ZMod N → ℝ}

/-- Some site has a small weight compared with an upper bound `M` of all weights. -/
theorem exists_weight_le (h : IsSlopeCycle ρ Θ p e w) {M : ℝ}
    (hM : ∀ i, ∀ t ∈ Icc (p i) (e i), bondWeight ρ (bondConstant ρ p w i) t ≤ M) :
    ∃ j, (1 + ρ ^ 2) * w j ≤ ρ ^ 2 * (1 + M) := by
  by_contra hcon
  push Not at hcon
  have hM0 : 0 < 1 + M := by
    have h1 := hM 0 (p 0) (left_mem_Icc.2 (h.lt 0).le)
    rw [h.bondWeight_start] at h1
    linarith [h.w_pos 0]
  have hc : 0 < 1 + ρ ^ 2 := by positivity
  have hlow : ∀ i, ∀ t ∈ Icc (p i) (e i),
      ρ ^ 2 * (1 + M) < (1 + ρ ^ 2) * bondWeight ρ (bondConstant ρ p w i) t := fun i t ht => by
    have h1 := le_bondWeight (κ := bondConstant ρ p w i) (ρ := ρ)
      (le_min (h.w_pos i).le (h.w_pos (i + 1)).le) (h.lt i) ht
      (by rw [h.bondWeight_start]; exact min_le_left _ _)
      (by rw [h.bondWeight_end]; exact min_le_right _ _)
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h1 hc.le)
    rcases min_choice (w i) (w (i + 1)) with h2 | h2 <;> rw [h2] <;> exact hcon _
  have key : ∀ i, w i + (1 + M) * log (slopeQuad ρ (p i))
      < w (i + 1) + (1 + M) * log (slopeQuad ρ (e i)) := fun i => by
    have h1 := apply_lt_apply_of_hasDerivAt_pos (f := fun t =>
        bondWeight ρ (bondConstant ρ p w i) t + (1 + M) * log (slopeQuad ρ t)) (h.lt i)
      (fun t ht => (hasDerivAt_bondWeight ((h.p_pos i).trans_le ht.1).ne').add
        ((hasDerivAt_log_slopeQuad ρ t).const_mul _))
      (fun t ht => by
        have ht0 := (h.p_pos i).trans_le ht.1
        have hQ := slopeQuad_pos ρ t
        have h1 := hlow i t ht
        have h2 := hM i t ht
        set v := bondWeight ρ (bondConstant ρ p w i) t
        have h3 : 0 < (((1 + ρ ^ 2) * v - ρ ^ 2 * (1 + M)) + (1 + M) * (t - ρ) ^ 2
            + t ^ 2 * (M - v)) / (t * slopeQuad ρ t) := by
          refine div_pos (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (sub_pos.2 h1) ?_) ?_)
            (by positivity)
          · positivity
          · exact mul_nonneg (sq_nonneg t) (sub_nonneg.2 h2)
        refine h3.trans_eq ?_
        field_simp
        ring)
    rwa [h.bondWeight_start, h.bondWeight_end] at h1
  have h1 := sum_lt_sum_of_nonempty Finset.univ_nonempty fun i (_ : i ∈ Finset.univ) => key i
  rw [sum_add_distrib, sum_add_distrib, sum_cyclic_succ w, ← mul_sum, ← mul_sum] at h1
  have h2 := h.sum_log
  rw [sum_sub_distrib, sub_eq_zero] at h2
  rw [h2] at h1
  exact h1.false

/-- **The weights on a slope cycle do not differ too much**: with `E = exp (ρ Θ)` every weight
satisfies `(1 + w) (1 + ρ² - ρ² E) ≤ (1 + ρ²) E`. -/
theorem one_add_bondWeight_le (h : IsSlopeCycle ρ Θ p e w) (i : ZMod N) {t : ℝ}
    (ht : t ∈ Icc (p i) (e i)) :
    (1 + bondWeight ρ (bondConstant ρ p w i) t) * (1 + ρ ^ 2 - ρ ^ 2 * exp (ρ * Θ))
      ≤ (1 + ρ ^ 2) * exp (ρ * Θ) := by
  have hcont : ∀ i, ContinuousOn (bondWeight ρ (bondConstant ρ p w i)) (Icc (p i) (e i)) :=
    fun i t ht => (hasDerivAt_bondWeight ((h.p_pos i).trans_le ht.1).ne').continuousAt
      |>.continuousWithinAt
  choose τ hτ hmax using fun i =>
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (h.lt i).le) (hcont i)
  obtain ⟨k, hk⟩ := Finite.exists_max fun i => bondWeight ρ (bondConstant ρ p w i) (τ i)
  set M := bondWeight ρ (bondConstant ρ p w k) (τ k) with hM
  have hle : ∀ i, ∀ t ∈ Icc (p i) (e i), bondWeight ρ (bondConstant ρ p w i) t ≤ M :=
    fun i t ht => (hmax i ht).trans (hk i)
  have hc : 0 < 1 + ρ ^ 2 := by positivity
  have hM0 : 0 < M := bondWeight_pos ((h.p_pos k).trans_le (hτ k).1)
    ((hτ k).2.trans_lt (h.lt_bondConstant k))
  obtain ⟨j, hj⟩ := h.exists_weight_le hle
  set T : ZMod N → ℝ := fun i => (log (slopeQuad ρ (e i)) - log (slopeQuad ρ (p i))) / 2
    + ρ * (arctan (e i - ρ) - arctan (p i - ρ)) with hT
  have hsum : ∑ i, T i = ρ * Θ := by
    rw [hT, sum_add_distrib, ← sum_div, h.sum_log, ← mul_sum, h.sum_angle, zero_div, zero_add]
  have h1 : log (1 + w (k + 1)) - log (1 + w j) ≤ ∑ i, T i - T k :=
    cyclic_sub_le (x := fun i => log (1 + w i))
      (fun i => bond_length_nonneg (h.p_pos i) (h.lt i).le)
      (fun i => by
        have := log_one_add_bondWeight_sub_le (ρ := ρ) (h.p_pos i) (h.lt i).le
          (h.lt_bondConstant i)
        rwa [h.bondWeight_start, h.bondWeight_end] at this) k j
  have h2 := log_one_add_bondWeight_sub_le (ρ := ρ) ((h.p_pos k).trans_le (hτ k).1) (hτ k).2
    (h.lt_bondConstant k)
  have h3 := bond_length_nonneg (ρ := ρ) (h.p_pos k) (hτ k).1
  rw [h.bondWeight_end, ← hM] at h2
  have h4 : log (1 + M) ≤ ρ * Θ + log (1 + w j) := by
    rw [hsum] at h1
    simp only [hT] at h1
    linarith
  have h5 : 1 + M ≤ exp (ρ * Θ) * (1 + w j) := by
    rw [← exp_log (by linarith [h.w_pos j] : 0 < 1 + w j), ← exp_add,
      ← log_le_iff_le_exp (by linarith)]
    exact h4
  have h6 : (1 + M) * (1 + ρ ^ 2 - ρ ^ 2 * exp (ρ * Θ)) ≤ (1 + ρ ^ 2) * exp (ρ * Θ) := by
    have h7 := mul_le_mul_of_nonneg_left h5 hc.le
    have h8 := mul_le_mul_of_nonneg_left hj (exp_pos (ρ * Θ)).le
    linarith
  have h9 := hle i t ht
  rcases le_or_gt 0 (1 + ρ ^ 2 - ρ ^ 2 * exp (ρ * Θ)) with h10 | h10
  · exact (mul_le_mul_of_nonneg_right (by linarith) h10).trans h6
  · have h11 : 0 < 1 + bondWeight ρ (bondConstant ρ p w i) t := by
      have := bondWeight_pos (ρ := ρ) ((h.p_pos i).trans_le ht.1)
        (ht.2.trans_lt (h.lt_bondConstant i))
      linarith
    exact (mul_neg_of_pos_of_neg h11 h10).le.trans (by positivity)

/-- **The sharp inequality for a small ratio `ρ`**: if the total angle `Θ` is at least `2π` and
`ρ Θ ≤ 1`, then `∑ (w i / p i - w (i+1) / e i) ≤ ρ ∑ log (e i / p i)`. -/
theorem sum_le_of_rho_mul_le_one (h : IsSlopeCycle ρ Θ p e w) (hΘ : 2 * π ≤ Θ)
    (hρΘ : ρ * Θ ≤ 1) :
    ∑ i, (w i / p i - w (i + 1) / e i) ≤ ρ * ∑ i, log (e i / p i) := by
  have hρ := h.rho_pos
  have hc : 0 < 1 + ρ ^ 2 := by positivity
  have hρ1 : ρ ≤ 0.1592 := by
    have h1 := pi_gt_d4
    have h2 : ρ * 6.283 ≤ 1 := le_trans (mul_le_mul_of_nonneg_left (by linarith) hρ.le) hρΘ
    linarith
  set E := exp (ρ * Θ) with hE
  have hE0 : 0 < E := exp_pos _
  have hE1 : E ≤ 2.7183 := (exp_le_exp.2 hρΘ).trans (exp_one_lt_d9.le.trans (by norm_num))
  have hρ2 : ρ ^ 2 ≤ 0.02535 := by nlinarith
  suffices 0 * Θ ≤ ρ * ∑ i, log (e i / p i) - ∑ i, (w i / p i - w (i + 1) / e i) by
    rw [zero_mul] at this
    linarith
  have hpos : ∀ i, ∀ t ∈ Icc (p i) (e i), 0 < bondWeight ρ (bondConstant ρ p w i) t :=
    fun i t ht => bondWeight_pos ((h.p_pos i).trans_le ht.1) (ht.2.trans_lt (h.lt_bondConstant i))
  refine h.le_of_certificate (μ := 3 * ρ + 1 / ρ)
    (S := fun v => 1 / 2 * (ρ * log v + 2 * ρ / (1 + ρ ^ 2) * v - (3 * ρ + 1 / ρ) * log (1 + v)))
    (s := fun v => 1 / 2 * (ρ * (1 + ρ ^ 2 + 2 * v) / ((1 + ρ ^ 2) * v)
      - (3 * ρ + 1 / ρ) / (1 + v))) (fun i t ht => ?_) (fun i t ht => ?_)
  · have hv := hpos i t ht
    set v := bondWeight ρ (bondConstant ρ p w i) t
    have h1 := ((((hasDerivAt_log hv.ne').const_mul ρ).add
      ((hasDerivAt_id v).const_mul (2 * ρ / (1 + ρ ^ 2)))).sub
      ((((hasDerivAt_id v).const_add 1).log (by simp only [id_eq]; linarith)).const_mul
        (3 * ρ + 1 / ρ))).const_mul (1 / 2)
    refine h1.congr_deriv ?_
    simp only [id_eq]
    field_simp
  · have hv := hpos i t ht
    have hb := h.one_add_bondWeight_le i ht
    rw [← hE] at hb
    set v := bondWeight ρ (bondConstant ρ p w i) t
    have hq : 0 < (1 + ρ ^ 2) * v / (1 + v) := by positivity
    refine static_certificate hρ ((h.p_pos i).trans_le ht.1) hv (sqrt_pos.2 hq) ?_ ?_
    · rw [sq_sqrt hq.le]
      field_simp
    · have h2 : (1 + ρ ^ 2) * v / (1 + v) ≤ 0.6741 := by
        rw [div_le_iff₀ (by linarith)]
        have h3 : (1 + v) * (1 + ρ ^ 2 - ρ ^ 2 * E) ≤ (1 + ρ ^ 2) * 2.7183 :=
          hb.trans (mul_le_mul_of_nonneg_left hE1 hc.le)
        have h4 : ρ ^ 2 * E ≤ 0.02535 * 2.7183 := mul_le_mul hρ2 hE1 hE0.le (by norm_num)
        nlinarith
      have h3 := sq_sqrt hq.le
      have h4 := sqrt_nonneg ((1 + ρ ^ 2) * v / (1 + v))
      set P := √((1 + ρ ^ 2) * v / (1 + v))
      have h5 : P ≤ 0.8211 := by nlinarith
      have h6 : 2 * ρ * (1 + ρ ^ 2) * P ≤ 2 * 0.1592 * 1.02535 * 0.8211 := by
        refine mul_le_mul (mul_le_mul ?_ ?_ hc.le ?_) h5 h4 ?_ <;> linarith
      have h7 : (1 + 3 * ρ ^ 2) * P ^ 2 ≤ (1 + 3 * 0.02535) * 0.6741 :=
        mul_le_mul (by linarith) (h3.trans_le h2) (sq_nonneg _) (by norm_num)
      nlinarith [sq_nonneg ρ]

end IsSlopeCycle

end PhysicsMath.Mathematics
