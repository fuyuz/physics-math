module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import PhysicsMath.Mathematics.CoinTosses

/-!
# The entropy of independent coin tosses

The entropy of the outcomes of independent coins is the sum of the binary entropies, and the
binary entropy is at least `4 log 2` times the variance `p (1 - p)` of one coin. Pure
mathematics; no physical assumption is used.

## Main results
- `sum_negMulLog_coinWeight`: `-∑_S w(S) log w(S) = ∑ i, η (p i)`
- `four_mul_log_two_mul_le_binEntropy`: `4 log 2 · p (1 - p) ≤ η p` for `0 ≤ p ≤ 1`
-/

@[expose] public section

open Finset Real

namespace PhysicsMath.Mathematics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem negMulLog_prod (s : Finset ι) (f : ι → ℝ) :
    negMulLog (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * negMulLog (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, negMulLog_mul, ih, sum_insert ha, erase_insert ha, mul_sum]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hai : a ≠ i := fun h => ha (h ▸ hi)
    rw [erase_insert_of_ne hai, prod_insert fun h => ha (mem_of_mem_erase h)]
    ring

/-- **The entropy of independent coins** is the sum of their binary entropies. -/
theorem sum_negMulLog_coinWeight (p : ι → ℝ) :
    ∑ S, negMulLog (coinWeight p S) = ∑ i, binEntropy (p i) := by
  set f : Finset ι → ι → ℝ := fun S j => if j ∈ S then p j else 1 - p j with hf
  have hw : ∀ S, coinWeight p S = ∏ j, f S j := by
    intro S
    rw [coinWeight, hf]
    simp only [prod_ite, filter_univ_mem, filter_notMem_eq_sdiff, ← compl_eq_univ_sdiff]
  simp only [hw, negMulLog_prod]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  set a := Function.update p i (negMulLog (p i)) with ha
  set b := Function.update (fun j => 1 - p j) i (negMulLog (1 - p i)) with hb
  have hterm : ∀ S : Finset ι, (∏ j ∈ univ.erase i, f S j) * negMulLog (f S i)
      = (∏ j ∈ S, a j) * ∏ j ∈ Sᶜ, b j := by
    intro S
    have h : ∏ j, Function.update (f S) i (negMulLog (f S i)) j
        = (∏ j ∈ S, a j) * ∏ j ∈ Sᶜ, b j := by
      rw [← prod_mul_prod_compl S]
      congr 1
      · refine prod_congr rfl fun j hj => ?_
        rcases eq_or_ne j i with rfl | hji
        · simp [ha, hf, hj]
        · simp [ha, hf, hj, hji]
      · refine prod_congr rfl fun j hj => ?_
        rw [mem_compl] at hj
        rcases eq_or_ne j i with rfl | hji
        · simp [hb, hf, hj]
        · simp [hb, hf, hj, hji]
    rw [← h, prod_update_of_mem (mem_univ i), ← erase_eq, mul_comm]
  simp only [hterm]
  rw [← Fintype.prod_add, prod_eq_single i]
  · simp [ha, hb, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  · intro j _ hj
    simp [ha, hb, hj]
  · simp

private theorem four_mul_log_two_mul_le_binEntropy_of_le_half {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 2⁻¹) : 4 * log 2 * (p * (1 - p)) ≤ binEntropy p := by
  set f : ℝ → ℝ := fun x => binEntropy x - 4 * log 2 * (x * (1 - x)) with hf
  set f' : ℝ → ℝ := fun x => log (1 - x) - log x - 4 * log 2 * (1 - 2 * x) with hf'
  set f'' : ℝ → ℝ := fun x => 8 * log 2 - (x * (1 - x))⁻¹ with hf''
  have hcont : Continuous f := by rw [hf]; fun_prop
  have hderiv : ∀ x, 0 < x → x < 1 → HasDerivAt f (f' x) x := by
    intro x hx0 hx1
    have h := (hasDerivAt_binEntropy hx0.ne' hx1.ne).sub
      (((hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub 1)).const_mul (4 * log 2))
    refine h.congr_deriv ?_
    rw [hf']
    ring
  have hderiv' : ∀ x, 0 < x → x < 1 → HasDerivAt f' (f'' x) x := by
    intro x hx0 hx1
    have hx1' : 1 - x ≠ 0 := (sub_pos.2 hx1).ne'
    have h := ((((hasDerivAt_id' x).const_sub 1).log hx1').sub (hasDerivAt_log hx0.ne')).sub
      ((((hasDerivAt_id' x).const_mul 2).const_sub 1).const_mul (4 * log 2))
    refine h.congr_deriv ?_
    rw [hf'']
    have hx0' := hx0.ne'
    field_simp
    ring
  have hf0 : f 0 = 0 := by simp [hf]
  have hfh : f 2⁻¹ = 0 := by
    simp only [hf, binEntropy_two_inv]
    ring
  have hf'h : f' 2⁻¹ = 0 := by
    have h : (1 : ℝ) - 2⁻¹ = 2⁻¹ := by norm_num
    simp [hf', h]
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (s := Set.Icc (0 : ℝ) 2⁻¹)
    ⟨0, by norm_num⟩ hcont.continuousOn
  suffices 0 ≤ f x from sub_nonneg.1 (this.trans (hmin ⟨h0, h1⟩))
  by_contra hneg
  rw [not_le] at hneg
  have hx0 : 0 < x := lt_of_le_of_ne hx.1 fun h => by rw [← h, hf0] at hneg; exact hneg.false
  have hxh : x < 2⁻¹ := lt_of_le_of_ne hx.2 fun h => by rw [h, hfh] at hneg; exact hneg.false
  have hx1 : x < 1 := hxh.trans (by norm_num)
  have hf'x : f' x = 0 :=
    (hmin.isLocalMin (Icc_mem_nhds hx0 hxh)).hasDerivAt_eq_zero (hderiv x hx0 hx1)
  have hmono : ∀ y z : ℝ, y ≤ z → z ≤ 2⁻¹ → y * (1 - y) ≤ z * (1 - z) := by
    intro y z hyz hz
    have h : 0 ≤ (z - y) * (1 - y - z) :=
      mul_nonneg (sub_nonneg.2 hyz) (by norm_num at hz; linarith)
    linear_combination h
  have hpos : 0 < x * (1 - x) := mul_pos hx0 (sub_pos.2 hx1)
  rcases lt_or_ge (8 * log 2 * (x * (1 - x))) 1 with hc | hc
  · have hanti : AntitoneOn f' (Set.Ioc 0 x) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f'') (convex_Ioc 0 x)
        (fun y hy => (hderiv' y hy.1 (hy.2.trans_lt hx1)).continuousAt.continuousWithinAt)
        (fun y hy => ?_) (fun y hy => ?_)
      all_goals rw [interior_Ioc] at hy
      · exact (hderiv' y hy.1 (hy.2.trans hx1)).hasDerivWithinAt
      · have hy0 : 0 < y * (1 - y) := mul_pos hy.1 (sub_pos.2 (hy.2.trans hx1))
        have h8 : 0 ≤ 8 * log 2 := mul_nonneg (by norm_num) (log_nonneg one_le_two)
        have h := (mul_le_mul_of_nonneg_left (hmono y x hy.2.le hxh.le) h8).trans hc.le
        rw [hf'']
        refine sub_nonpos.2 ?_
        rw [inv_eq_one_div, le_div_iff₀ hy0]
        exact h
    have hinc : MonotoneOn f (Set.Icc 0 x) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc 0 x)
        hcont.continuousOn (fun y hy => ?_) (fun y hy => ?_)
      all_goals rw [interior_Icc] at hy
      · exact (hderiv y hy.1 (hy.2.trans hx1)).hasDerivWithinAt
      · exact hf'x ▸ hanti ⟨hy.1, hy.2.le⟩ ⟨hx0, le_rfl⟩ hy.2.le
    have h := hinc ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0.le
    rw [hf0] at h
    exact h.not_gt hneg
  · have hsm : StrictMonoOn f' (Set.Icc x 2⁻¹) := by
      have hlt : ∀ y ∈ Set.Icc x (2⁻¹ : ℝ), 0 < y ∧ y < 1 := fun y hy =>
        ⟨hx0.trans_le hy.1, hy.2.trans_lt (by norm_num)⟩
      refine strictMonoOn_of_hasDerivWithinAt_pos (f' := f'') (convex_Icc x 2⁻¹)
        (fun y hy => (hderiv' y (hlt y hy).1 (hlt y hy).2).continuousAt.continuousWithinAt)
        (fun y hy => ?_) (fun y hy => ?_)
      all_goals rw [interior_Icc] at hy
      · have h := hlt y ⟨hy.1.le, hy.2.le⟩
        exact (hderiv' y h.1 h.2).hasDerivWithinAt
      · have h := hlt y ⟨hy.1.le, hy.2.le⟩
        have hy0 : 0 < y * (1 - y) := mul_pos h.1 (sub_pos.2 h.2)
        have hlt' : x * (1 - x) < y * (1 - y) := by
          have h' : 0 < (y - x) * (1 - x - y) := by
            have := hy.2
            norm_num at this
            exact mul_pos (sub_pos.2 hy.1) (by linarith [hy.1])
          linear_combination h'
        have h8 : 0 < 8 * log 2 := mul_pos (by norm_num) (log_pos one_lt_two)
        have h'' := hc.trans_lt (mul_lt_mul_of_pos_left hlt' h8)
        rw [hf'']
        refine sub_pos.2 ?_
        rw [inv_eq_one_div, div_lt_iff₀ hy0]
        exact h''
    have h := hsm ⟨le_rfl, hxh.le⟩ ⟨hxh.le, le_rfl⟩ hxh
    rw [hf'x, hf'h] at h
    exact h.false

/-- **The binary entropy bounds the variance of a coin**: `4 log 2 · p (1 - p) ≤ η p`. -/
theorem four_mul_log_two_mul_le_binEntropy {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    4 * log 2 * (p * (1 - p)) ≤ binEntropy p := by
  rcases le_total p 2⁻¹ with h | h
  · exact four_mul_log_two_mul_le_binEntropy_of_le_half h0 h
  · have h' := four_mul_log_two_mul_le_binEntropy_of_le_half (sub_nonneg.2 h1)
      (show 1 - p ≤ 2⁻¹ by norm_num at h ⊢; linarith)
    rwa [binEntropy_one_sub, sub_sub_cancel, mul_comm (1 - p)] at h'

end PhysicsMath.Mathematics
