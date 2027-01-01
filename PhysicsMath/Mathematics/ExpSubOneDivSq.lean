module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The minimum of `(eᶻ - 1)/z²`

On `z > 0` the function tends to infinity at both ends and has exactly one minimum, at the positive
root `z*` of `z/2 = 1 - e^{-z}`. Here `1.593 < z* < 1.594`, and the minimal value is
`1/(z* (2 - z*))`, between `1.542` and `1.546`. Pure mathematics; no physical assumption is used.

## Main results
- `tendsto_expSubOneDivSq_zero`, `tendsto_expSubOneDivSq_atTop`
- `exists_minimum_expSubOneDivSq`
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- The function tends to infinity as `z → 0+`. -/
theorem tendsto_expSubOneDivSq_zero :
    Tendsto (fun z : ℝ => (exp z - 1) / z ^ 2) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_inv_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [mem_Ioi] at hz
  rw [le_div_iff₀ (pow_pos hz 2), sq, inv_mul_cancel_left₀ hz.ne']
  linarith [add_one_le_exp z]

/-- The function tends to infinity as `z → ∞`. -/
theorem tendsto_expSubOneDivSq_atTop :
    Tendsto (fun z : ℝ => (exp z - 1) / z ^ 2) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 6))
  filter_upwards [eventually_gt_atTop 0] with z hz
  have h := sum_le_exp_of_nonneg hz.le 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  rw [id_eq, le_div_iff₀ (pow_pos hz 2)]
  have : 0 ≤ z ^ 2 := sq_nonneg z
  linear_combination h + (1 / 2 : ℝ) * this + hz.le

/-- The sign of the derivative: `h z = z - 2 + 2 e^{-z}`. -/
private theorem hasDerivAt_sign (z : ℝ) :
    HasDerivAt (fun z => z - 2 + 2 * exp (-z)) (1 - 2 * exp (-z)) z := by
  refine (((hasDerivAt_id z).sub_const 2).add ((hasDerivAt_neg z).exp.const_mul 2)).congr_deriv ?_
  ring

private theorem exp_bounds_for_root :
    exp (-1.593) < 1 - 1.593 / 2 ∧ 1 - 1.594 / 2 < exp (-1.594) := by
  have e1 : (1.593 : ℝ) = 1593 / 1000 := by norm_num
  have e2 : (1.594 : ℝ) = 797 / 1000 + 797 / 1000 := by norm_num
  constructor
  · have h := sum_le_exp_of_nonneg (x := 1593 / 1000) (by norm_num) 12
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    rw [e1, exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
    refine lt_of_lt_of_le ?_ h
    norm_num
  · have h := exp_bound' (x := 797 / 1000) (by norm_num) (by norm_num) (n := 10) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    rw [e2, exp_neg, lt_inv_comm₀ (by norm_num) (exp_pos _), exp_add]
    refine lt_of_le_of_lt (mul_le_mul h h (exp_pos _).le (by norm_num)) ?_
    norm_num

/-- The sign of the derivative changes once on `z > 0`, at its root `z > 1`. -/
private theorem sign_of_root {z : ℝ} (hz1 : 1 < z) (hz0 : z - 2 + 2 * exp (-z) = 0) :
    (∀ x ∈ Ioo 0 z, x - 2 + 2 * exp (-x) < 0) ∧ ∀ x, z < x → 0 < x - 2 + 2 * exp (-x) := by
  set h : ℝ → ℝ := fun z => z - 2 + 2 * exp (-z) with hh
  have hc : Continuous h := by fun_prop
  have hlog : log 2 < 1 := by
    have := log_two_lt_d9
    linarith
  have hdec : StrictAntiOn h (Icc 0 (log 2)) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _) hc.continuousOn
      (fun x _ => (hasDerivAt_sign x).hasDerivWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    have h3 : exp (-log 2) < exp (-x) := exp_lt_exp.2 (neg_lt_neg hx.2)
    rw [exp_neg, exp_log two_pos] at h3
    linarith
  have hinc : StrictMonoOn h (Ici (log 2)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _) hc.continuousOn
      (fun x _ => (hasDerivAt_sign x).hasDerivWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    have h3 : exp (-x) < exp (-log 2) := exp_lt_exp.2 (neg_lt_neg hx)
    rw [exp_neg (log 2), exp_log two_pos] at h3
    linarith
  have h00 : h 0 = 0 := by simp [hh]
  have hz0' : h z = 0 := hz0
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · change h x < 0
    rcases le_or_gt x (log 2) with hx2 | hx2
    · rw [← h00]
      exact hdec ⟨le_rfl, (log_pos one_lt_two).le⟩ ⟨hx.1.le, hx2⟩ hx.1
    · rw [← hz0']
      exact hinc (mem_Ici.2 hx2.le) (mem_Ici.2 (hlog.trans hz1).le) hx.2
  · change 0 < h x
    rw [← hz0']
    exact hinc (mem_Ici.2 (hlog.trans hz1).le) (mem_Ici.2 ((hlog.trans hz1).trans hx).le) hx

/-- The value at a root of `z/2 = 1 - e^{-z}` near `1.5935`. -/
private theorem value_at_root {z : ℝ} (hz : z ∈ Ioo (1.593 : ℝ) 1.594)
    (hroot : z / 2 = 1 - exp (-z)) :
    (exp z - 1) / z ^ 2 = 1 / (z * (2 - z)) ∧ (exp z - 1) / z ^ 2 ∈ Ioo (1.542 : ℝ) 1.546 := by
  have h2z : 0 < 2 - z := by linarith [hz.2]
  have hzpos : 0 < z := lt_trans (by norm_num) hz.1
  have hval : (exp z - 1) / z ^ 2 = 1 / (z * (2 - z)) := by
    have e : exp z = 2 / (2 - z) := by
      have e1 : exp (-z) = (2 - z) / 2 := by linarith
      rw [← inv_div, ← e1, exp_neg, inv_inv]
    have := h2z.ne'
    have := hzpos.ne'
    rw [e]
    field_simp
    ring
  have hd : 0 < z * (2 - z) := mul_pos hzpos h2z
  refine ⟨hval, ?_⟩
  rw [hval]
  constructor
  · rw [lt_div_iff₀ hd]
    nlinarith [hz.1, hz.2]
  · rw [div_lt_iff₀ hd]
    nlinarith [hz.1, hz.2]

/-- **One minimum**: there is a `z* ∈ (1.593, 1.594)` with `z*/2 = 1 - e^{-z*}`, it is the only
positive root of this equation, every other `z > 0` gives a larger value, and the minimal value is
between `1.542` and `1.546`. -/
theorem exists_minimum_expSubOneDivSq :
    ∃ z ∈ Ioo (1.593 : ℝ) 1.594, z / 2 = 1 - exp (-z) ∧
      (∀ w, 0 < w → w / 2 = 1 - exp (-w) → w = z) ∧
      (∀ w, 0 < w → w ≠ z → (exp z - 1) / z ^ 2 < (exp w - 1) / w ^ 2) ∧
      (exp z - 1) / z ^ 2 = 1 / (z * (2 - z)) ∧
      (exp z - 1) / z ^ 2 ∈ Ioo (1.542 : ℝ) 1.546 := by
  set h : ℝ → ℝ := fun z => z - 2 + 2 * exp (-z) with hh
  have hc : Continuous h := by fun_prop
  obtain ⟨hlo, hhi⟩ := exp_bounds_for_root
  have h1 : h 1.593 < 0 := by simp only [hh]; linarith
  have h2 : 0 < h 1.594 := by simp only [hh]; linarith
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo (by norm_num : (1.593 : ℝ) ≤ 1.594)
    hc.continuousOn ⟨h1, h2⟩
  have hz1 : (1 : ℝ) < z := lt_trans (by norm_num) hz.1
  obtain ⟨hneg, hpos⟩ := sign_of_root hz1 hz0
  have hzpos : 0 < z := one_pos.trans hz1
  have hroot : z / 2 = 1 - exp (-z) := by
    simp only [hh] at hz0
    linarith
  set g : ℝ → ℝ := fun z => (exp z - 1) / z ^ 2 with hg
  have hgd : ∀ x, 0 < x → HasDerivAt g (exp x * h x / x ^ 3) x := fun x hx => by
    refine (((hasDerivAt_exp x).sub_const 1).div (hasDerivAt_pow 2 x)
      (pow_ne_zero 2 hx.ne')).congr_deriv ?_
    have := hx.ne'
    simp only [hh, exp_neg]
    field_simp
    ring
  have hgc : ContinuousOn g (Ioi 0) := fun x hx => (hgd x hx).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn g (Ioc 0 z) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun x => exp x * h x / x ^ 3)
      (convex_Ioc _ _) (hgc.mono Ioc_subset_Ioi_self) (fun x hx => ?_) fun x hx => ?_
    all_goals rw [interior_Ioc] at hx
    · exact (hgd x hx.1).hasDerivWithinAt
    · exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (exp_pos _) (hneg x hx))
        (pow_pos hx.1 3)
  have hmono : StrictMonoOn g (Ici z) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun x => exp x * h x / x ^ 3)
      (convex_Ici _) (hgc.mono fun x hx => hzpos.trans_le hx) (fun x hx => ?_) fun x hx => ?_
    all_goals rw [interior_Ici] at hx
    · exact (hgd x (hzpos.trans hx)).hasDerivWithinAt
    · exact div_pos (mul_pos (exp_pos _) (hpos x hx)) (pow_pos (hzpos.trans hx) 3)
  obtain ⟨hval, hbounds⟩ := value_at_root hz hroot
  refine ⟨z, hz, hroot, fun w hw hwr => ?_, fun w hw hwz => ?_, hval, ?_⟩
  · have hw0 : h w = 0 := by
      simp only [hh]
      linarith
    rcases lt_trichotomy w z with h3 | h3 | h3
    · exact absurd hw0 (hneg w ⟨hw, h3⟩).ne
    · exact h3
    · exact absurd hw0 (hpos w h3).ne'
  · rcases lt_or_gt_of_ne hwz with h3 | h3
    · exact hanti ⟨hw, h3.le⟩ ⟨hzpos, le_rfl⟩ h3
    · exact hmono (mem_Ici.2 le_rfl) (mem_Ici.2 h3.le) h3
  · exact hbounds

end PhysicsMath.Mathematics
