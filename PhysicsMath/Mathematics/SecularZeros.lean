module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Order.Field

/-!
# The zeros of `e + ∑ c_j / (x_j - t)`

For distinct poles `x_j`, positive weights `c_j` and `e > 0` the rational function
`e + ∑ j, c_j / (x_j - t)` increases between its poles. It has exactly one zero above each pole
and below the next one, and the product of the zeros is given by the value at `0`. Pure
mathematics; no physical assumption is used.

## Main definitions
- `secularSum`

## Main results
- `secularSum_lt_secularSum`, `existsUnique_secularSum_eq_zero`
- `mul_prod_zeros_eq`: `e ∏ z_j = f(0) ∏ x_j`
-/

@[expose] public section

open Finset Set Polynomial

namespace PhysicsMath.Mathematics

variable {ι : Type*} [Fintype ι]

/-- The function `e + ∑ j, c j / (x j - t)`. -/
noncomputable def secularSum (e : ℝ) (c x : ι → ℝ) (t : ℝ) : ℝ := e + ∑ j, c j / (x j - t)

variable {e : ℝ} {c x : ι → ℝ}

/-- The function increases on every interval without poles. -/
theorem secularSum_lt_secularSum [Nonempty ι] (hc : ∀ j, 0 < c j) {a b : ℝ} (hab : a < b)
    (hx : ∀ j, x j ∉ Icc a b) : secularSum e c x a < secularSum e c x b := by
  refine add_lt_add_right (sum_lt_sum_of_nonempty univ_nonempty fun j _ => ?_) e
  have h := hx j
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · have e : ∀ t, c j / (x j - t) = -(c j / (t - x j)) := fun t => by
      rw [← neg_sub t (x j), div_neg]
    rw [e a, e b, neg_lt_neg_iff]
    exact div_lt_div_of_pos_left (hc j) (by linarith) (by linarith)
  · exact div_lt_div_of_pos_left (hc j) (by linarith) (by linarith)

/-- Below all poles the function is positive. -/
theorem secularSum_pos (he : 0 < e) (hc : ∀ j, 0 ≤ c j) {t : ℝ} (ht : ∀ j, t < x j) :
    0 < secularSum e c x t :=
  add_pos_of_pos_of_nonneg he (sum_nonneg fun j _ => div_nonneg (hc j) (sub_nonneg.mpr (ht j).le))

/-- The function multiplied by the denominators, a polynomial in `t`. -/
private noncomputable def numerator [DecidableEq ι] (e : ℝ) (c x : ι → ℝ) (t : ℝ) : ℝ :=
  e * ∏ j, (x j - t) + ∑ j, c j * ∏ i ∈ univ.erase j, (x i - t)

private theorem numerator_eq [DecidableEq ι] {t : ℝ} (ht : ∀ j, x j ≠ t) :
    numerator e c x t = secularSum e c x t * ∏ j, (x j - t) := by
  rw [numerator, secularSum, add_mul, sum_mul]
  refine congrArg _ (sum_congr rfl fun j _ => ?_)
  rw [← mul_prod_erase univ _ (Finset.mem_univ j), ← mul_assoc,
    div_mul_cancel₀ _ (sub_ne_zero.mpr (ht j))]

private theorem numerator_pole [DecidableEq ι] (j : ι) :
    numerator e c x (x j) = c j * ∏ i ∈ univ.erase j, (x i - x j) := by
  rw [numerator, prod_eq_zero (Finset.mem_univ j) (sub_self _), mul_zero, zero_add]
  refine sum_eq_single j (fun k _ hk => ?_) (by simp)
  rw [prod_eq_zero (mem_erase.mpr ⟨hk.symm, Finset.mem_univ j⟩) (sub_self _), mul_zero]

private theorem exists_zero_of_numerator [DecidableEq ι] {a b : ℝ} (hab : a < b)
    (hx : ∀ j, x j ∉ Ioo a b) (h : numerator e c x a * numerator e c x b < 0) :
    ∃ z ∈ Ioo a b, secularSum e c x z = 0 := by
  have hcont : Continuous (numerator e c x) := by
    unfold numerator
    fun_prop
  have hz : ∃ z ∈ Ioo a b, numerator e c x z = 0 := by
    rcases mul_neg_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact intermediate_value_Ioo' hab.le hcont.continuousOn ⟨hb, ha⟩
    · exact intermediate_value_Ioo hab.le hcont.continuousOn ⟨ha, hb⟩
  obtain ⟨z, hz, h0⟩ := hz
  have hne : ∀ j, x j ≠ z := fun j h => hx j (h ▸ hz)
  rw [numerator_eq hne, mul_eq_zero] at h0
  exact ⟨z, hz, h0.resolve_right (prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hne j))⟩

/-- **Between a pole and the next one, or above the last one, there is exactly one zero.** -/
theorem existsUnique_secularSum_eq_zero (he : 0 < e) (hc : ∀ j, 0 < c j)
    (hx : Function.Injective x) (a : ι) :
    ∃! z, x a < z ∧ (∀ i, x a < x i → z < x i) ∧ secularSum e c x z = 0 := by
  classical
  have : Nonempty ι := ⟨a⟩
  have uniq : ∀ z w, x a < z → (∀ i, x a < x i → z < x i) → x a < w →
      (∀ i, x a < x i → w < x i) → z < w → secularSum e c x z < secularSum e c x w := by
    intro z w hz _ _ hw hzw
    refine secularSum_lt_secularSum hc hzw fun j hj => ?_
    have h := hw j (hz.trans_le hj.1)
    exact absurd hj.2 (not_le.mpr h)
  have ex : ∃ z, x a < z ∧ (∀ i, x a < x i → z < x i) ∧ secularSum e c x z = 0 := by
    set A : Finset ι := univ.filter fun i => x a < x i with hA
    by_cases hne : A.Nonempty
    · obtain ⟨b, hbA, hmin⟩ := A.exists_min_image x hne
      have hab : x a < x b := (mem_filter.mp hbA).2
      have hgap : ∀ j, x j ∉ Ioo (x a) (x b) := fun j hj =>
        absurd (hmin j (mem_filter.mpr ⟨Finset.mem_univ j, hj.1⟩)) (not_le.mpr hj.2)
      have hsign : numerator e c x (x a) * numerator e c x (x b) < 0 := by
        have hba : b ≠ a := fun h => hab.ne (by rw [h])
        have hbm : b ∈ univ.erase a := mem_erase.mpr ⟨hba, Finset.mem_univ b⟩
        have ham : a ∈ univ.erase b := mem_erase.mpr ⟨hba.symm, Finset.mem_univ a⟩
        rw [numerator_pole, numerator_pole, ← mul_prod_erase _ _ hbm, ← mul_prod_erase _ _ ham,
          erase_right_comm (a := b)]
        have hpos : 0 < ∏ i ∈ (univ.erase a).erase b, (x i - x a) * (x i - x b) := by
          refine prod_pos fun i hi => ?_
          have hib : i ≠ b := (mem_erase.mp hi).1
          have hia : i ≠ a := (mem_erase.mp (mem_erase.mp hi).2).1
          rcases lt_or_gt_of_ne (hx.ne hia) with h | h
          · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
          · have h' : x b < x i := lt_of_le_of_ne (hmin i (mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
              (hx.ne hib.symm)
            exact mul_pos (by linarith) (by linarith)
        rw [prod_mul_distrib] at hpos
        have h1 : (x b - x a) * (x a - x b) < 0 :=
          mul_neg_of_pos_of_neg (by linarith) (by linarith)
        have h2 := mul_neg_of_neg_of_pos h1 (mul_pos (mul_pos (hc a) (hc b)) hpos)
        refine lt_of_eq_of_lt ?_ h2
        ring
      obtain ⟨z, hz, h0⟩ := exists_zero_of_numerator hab hgap hsign
      exact ⟨z, hz.1, fun i hi =>
        hz.2.trans_le (hmin i (mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)), h0⟩
    · have hlast : ∀ i, x i ≤ x a := fun i => not_lt.mp fun h =>
        hne ⟨i, mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩
      set C := ∑ j, c j with hC
      have hC0 : 0 < C := sum_pos (fun j _ => hc j) univ_nonempty
      set T := x a + C / e + 1 with hT
      have haT : x a < T := by
        have := div_pos hC0 he
        linarith
      have hxT : ∀ j, x j < T := fun j => (hlast j).trans_lt haT
      have hfT : 0 < secularSum e c x T := by
        have h1 : ∀ j ∈ (univ : Finset ι), -(c j / (T - x a)) ≤ c j / (x j - T) := fun j _ => by
          rw [← neg_sub T (x j), div_neg, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (hc j).le (sub_pos.mpr haT) (by linarith [hlast j])
        have h2 := sum_le_sum h1
        rw [sum_neg_distrib, ← Finset.sum_div, ← hC] at h2
        have h3 : C / (T - x a) < e := by
          rw [div_lt_iff₀ (sub_pos.mpr haT), hT]
          have : e * (x a + C / e + 1 - x a) = C + e := by
            field_simp
            ring
          linarith
        rw [secularSum]
        linarith
      have hsign : numerator e c x (x a) * numerator e c x T < 0 := by
        have ham : a ∈ (univ : Finset ι) := Finset.mem_univ a
        rw [numerator_pole, numerator_eq fun j => (hxT j).ne, ← mul_prod_erase _ _ ham]
        have hpos : 0 < ∏ i ∈ univ.erase a, (x i - x a) * (x i - T) := by
          refine prod_pos fun i hi => ?_
          have h : x i < x a :=
            lt_of_le_of_ne (hlast i) (hx.ne (mem_erase.mp hi).1)
          exact mul_pos_of_neg_of_neg (by linarith) (by linarith [hxT i])
        rw [prod_mul_distrib] at hpos
        have h2 := mul_neg_of_neg_of_pos (sub_neg.mpr haT)
          (mul_pos (mul_pos (hc a) hfT) hpos)
        refine lt_of_eq_of_lt ?_ h2
        ring
      obtain ⟨z, hz, h0⟩ := exists_zero_of_numerator haT
        (fun j hj => absurd (hlast j) (not_le.mpr hj.1)) hsign
      exact ⟨z, hz.1, fun i hi => absurd (hlast i) (not_le.mpr hi), h0⟩
  obtain ⟨z, hz⟩ := ex
  refine ⟨z, hz, fun w hw => ?_⟩
  rcases lt_trichotomy w z with h | h | h
  · exact absurd (uniq w z hw.1 hw.2.1 hz.1 hz.2.1 h) (by rw [hw.2.2, hz.2.2]; exact lt_irrefl 0)
  · exact h
  · exact absurd (uniq z w hz.1 hz.2.1 hw.1 hw.2.1 h) (by rw [hw.2.2, hz.2.2]; exact lt_irrefl 0)

/-- **The product of the zeros**: if `z` are as many distinct zeros as there are poles, none of
them a pole, then `e ∏ z_j = f(0) ∏ x_j`. -/
theorem mul_prod_zeros_eq {z : ι → ℝ} (hz : Function.Injective z) (hne : ∀ k j, x j ≠ z k)
    (h0 : ∀ k, secularSum e c x (z k) = 0) (hx0 : ∀ j, x j ≠ 0) :
    e * ∏ k, z k = secularSum e c x 0 * ∏ j, x j := by
  classical
  set A : ℝ[X] := ∏ j : ι, (X - C (x j)) with hA
  set B : ℝ[X] := ∏ j : ι, (X - C (z j)) with hB
  set D : ℝ[X] := ∑ j : ι, C (c j) * ∏ i ∈ univ.erase j, (C (x i) - X) with hD
  have hsign : ∀ (y : ι → ℝ), ∏ j : ι, (C (y j) - X)
      = C ((-1) ^ Fintype.card ι) * ∏ j : ι, (X - C (y j)) := fun y => by
    have h : ∀ j : ι, C (y j) - X = C (-1 : ℝ) * (X - C (y j)) := fun j => by
      rw [map_neg, map_one]
      ring
    simp only [h]
    rw [prod_mul_distrib, prod_const, card_univ, ← map_pow]
  set P : ℝ[X] := C e * (C ((-1) ^ Fintype.card ι) * (A - B)) + D with hP
  have hdeg : P.degree < Fintype.card ι := by
    have hAd : A.degree = Fintype.card ι := by
      rw [hA, degree_prod]
      simp only [degree_X_sub_C, sum_const, card_univ, nsmul_eq_mul, mul_one]
    have hBd : B.degree = Fintype.card ι := by
      rw [hB, degree_prod]
      simp only [degree_X_sub_C, sum_const, card_univ, nsmul_eq_mul, mul_one]
    have hAB : (A - B).degree < Fintype.card ι := by
      have hAm : A.Monic := monic_prod_X_sub_C _ _
      have hBm : B.Monic := monic_prod_X_sub_C _ _
      rw [← hAd]
      exact degree_sub_lt_left (hAd.trans hBd.symm) hAm.ne_zero
        (by rw [hAm, hBm])
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · rw [← mul_assoc, ← C_mul]
      refine lt_of_le_of_lt (degree_mul_le _ _) ?_
      exact lt_of_le_of_lt (add_le_add_left degree_C_le _) (by rwa [zero_add])
    · refine lt_of_le_of_lt (degree_sum_le _ _) ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro j _
      have h1 : (univ.erase j).card < Fintype.card ι := by
        rw [card_erase_of_mem (Finset.mem_univ j), card_univ]
        have : Nonempty ι := ⟨j⟩
        exact Nat.sub_lt Fintype.card_pos one_pos
      refine lt_of_le_of_lt ?_ (WithBot.coe_lt_coe.mpr h1)
      refine le_trans (degree_mul_le _ _)
        (le_trans (add_le_add degree_C_le (degree_prod_le _ _)) ?_)
      rw [zero_add]
      refine le_trans (sum_le_sum (g := fun _ => (1 : WithBot ℕ)) fun i _ => ?_) (by simp)
      rw [← degree_neg, neg_sub]
      exact (degree_X_sub_C (x i)).le
  have heval : ∀ t, P.eval t = numerator e c x t - e * ∏ k, (z k - t) := fun t => by
    have h1 := congrArg (eval t) (hsign x)
    have h2 := congrArg (eval t) (hsign z)
    simp only [eval_prod, eval_sub, eval_C, eval_X, eval_mul] at h1 h2
    simp only [hP, hA, hB, hD, numerator, eval_add, eval_mul, eval_sub, eval_C, eval_prod,
      eval_finsetSum, eval_X]
    rw [h1, h2]
    ring
  have hP0 : P = 0 := by
    refine eq_zero_of_degree_lt_of_eval_index_eq_zero univ hz.injOn (by rwa [card_univ])
      fun k _ => ?_
    rw [heval, numerator_eq fun j => hne k j, h0, zero_mul, zero_sub,
      prod_eq_zero (Finset.mem_univ k) (sub_self _), mul_zero, neg_zero]
  have h := heval 0
  rw [hP0, eval_zero, eq_comm, sub_eq_zero, numerator_eq hx0] at h
  simp only [sub_zero] at h
  exact h.symm

end PhysicsMath.Mathematics
