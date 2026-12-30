module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import PhysicsMath.StatisticalMechanics.GlassyDynamics.KineticConstraints.EastCut

/-!
# Bisection: Poincaré's inequality for East chains of every length

One step of the bisection (`EastCut.lean`) is averaged over `t` disjoint positions of the cut,
which costs a factor `1 + 1/t` because every site is counted twice for only one of them. With
`t ∝ n^{1/3}` the product over all scales converges (Cancrini, Martinelli, Roberto and Toninelli).
The result is a constant that does not depend on the length. It is used for the spectral gap in
`EastGap.lean`.

## Physical assumptions (inputs that describe the system)
The constraint and the equilibrium of the East model (`East.lean`), a model of a glass former.

## Main results
- `eastPoincare_inv_pow`, `exists_eastPoincare`

## References
- N. Cancrini, F. Martinelli, C. Roberto, C. Toninelli, *Kinetically constrained spin models*,
  Probab. Theory Relat. Fields **140**, 459 (2008)
-/

@[expose] public section

open Finset

namespace PhysicsMath.StatisticalMechanics.GlassyDynamics

open Mathematics

variable {q C : ℝ} {z n m t x : ℕ} {S U : Finset ℕ} {f : Finset ℕ → ℝ}

/-- **The bisection**, averaged over `t` disjoint positions of the window. -/
private theorem poincare_bisect (hq : 0 < q) (hq1 : q < 1) {M : ℕ} (ht : 3 ≤ t) (htM : t ^ 3 ≤ M)
    (hMn : M < n) (hnM : n ≤ M + M / 3) (hC : 0 ≤ C) (h : ∀ m ≤ M, EastPoincare q m C) :
    EastPoincare q n (C / (1 - √((1 - q) ^ t)) * (1 + 1 / t)) := by
  intro z f S hz
  set Λ := Ioc z (z + n) with hΛ
  set K := C / (1 - √((1 - q) ^ t)) with hK
  set D := blockAverage q Λ (eastEnergy q Λ f) S with hD
  have hsq : t ^ 2 * 3 ≤ M := by
    refine le_trans ?_ htM
    rw [pow_succ t 2]
    exact Nat.mul_le_mul_left _ ht
  have h3t : 3 * t ≤ t ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ ht
  have hσ : 0 < 1 - √((1 - q) ^ t) := by
    have : √((1 - q) ^ t) < 1 := by
      rw [Real.sqrt_lt' one_pos, one_pow]
      exact pow_lt_one₀ (sub_pos.2 hq1).le (by linarith) (by omega)
    linarith
  have hK0 : 0 ≤ K := div_nonneg hC hσ.le
  -- the positions of the cut
  set cut : ℕ → ℕ := fun j => n / 2 + (j + 1) * t with hcut
  set W : ℕ → Finset ℕ := fun j => Ioc (z + cut j - t) (z + cut j) with hW
  have hcutj : ∀ j < t, t ≤ cut j ∧ cut j ≤ n / 2 + t ^ 2 := by
    intro j hj
    have h1 : 1 * t ≤ (j + 1) * t := Nat.mul_le_mul_right _ (by omega)
    have h2 : (j + 1) * t ≤ t * t := Nat.mul_le_mul_right _ (by omega)
    rw [sq]
    simp only [hcut]
    omega
  have hcuts : ∀ j ∈ range t, blockVariance q Λ f S
      ≤ K * (D + blockAverage q Λ (eastEnergy q (W j) f) S) := by
    intro j hj
    rw [mem_range] at hj
    obtain ⟨h1, h2⟩ := hcutj j hj
    have h3 : n / 2 ≤ cut j := Nat.le_add_right _ _
    exact eastVariance_le_cut hq hq1 (by omega) h1 (by omega) (by omega) (by omega) hC h hz
  have hdisj : (range t : Set ℕ).PairwiseDisjoint W := by
    intro i hi j hj hij
    have key : ∀ i j : ℕ, i < j → Disjoint (W i) (W j) := by
      intro i j hij
      refine Ioc_disjoint_Ioc_of_le ?_
      have h1 : (i + 1 + 1) * t ≤ (j + 1) * t := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_one_mul] at h1
      simp only [hcut]
      omega
    rcases Nat.lt_or_gt_of_ne hij with h | h
    exacts [key i j h, (key j i h).symm]
  have hsumW : ∑ j ∈ range t, blockAverage q Λ (eastEnergy q (W j) f) S ≤ D := by
    rw [← blockAverage_sum]
    refine blockAverage_mono hq.le hq1.le fun T _ => ?_
    unfold eastEnergy
    rw [← sum_biUnion hdisj]
    refine sum_le_sum_of_subset_of_nonneg (biUnion_subset.2 fun j hj => ?_)
      fun _ _ _ => eastTerm_nonneg hq.le hq1.le
    rw [mem_range] at hj
    obtain ⟨h1, h2⟩ := hcutj j hj
    exact Ioc_subset_Ioc (by omega) (by omega)
  have htot := sum_le_sum hcuts
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul] at htot
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.2 (by omega)
  refine le_of_mul_le_mul_left (htot.trans ?_) ht0
  have e : (t : ℝ) * (K * (1 + 1 / t) * D) = K * (t * D + D) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hsumW) hK0

/-- Short chains, by repeating the crude step. -/
theorem eastPoincare_inv_pow (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    EastPoincare q n ((1 - √(1 - q))⁻¹ ^ n) := by
  have hσ1 : √(1 - q) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  have hK1 : 1 ≤ (1 - √(1 - q))⁻¹ :=
    one_le_inv_iff₀.2 ⟨sub_pos.2 hσ1, by linarith [Real.sqrt_nonneg (1 - q)]⟩
  induction n with
  | zero => exact eastPoincare_zero q
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact (eastPoincare_one q).mono_const (by simpa using hK1) hq.le hq1.le
    · have h := eastPoincare_succ hq hq1 hn (one_le_pow₀ hK1) ih
      rwa [div_eq_mul_inv, ← pow_succ] at h

/-- The errors of the bisection are summable if the widths of the window grow geometrically. -/
private theorem summable_bisection_errors (hq : 0 < q) (hq1 : q < 1) {t : ℕ → ℕ}
    (ht : ∀ i, 9 * (16 / 15 : ℝ) ^ i ≤ t i) (a : ℝ) :
    Summable fun i => √((1 - q) ^ t i) / a + 1 / (t i : ℝ) := by
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  refine Summable.add (Summable.div_const ?_ _) ?_
  · set r := Real.exp (-(q * 9 / 2 / 15)) with hr
    have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
    refine Summable.of_nonneg_of_le (fun i => Real.sqrt_nonneg _) (fun i => ?_)
      (summable_geometric_of_lt_one (Real.exp_pos _).le hr1)
    have h1 : √((1 - q) ^ t i) ≤ Real.exp (-(q * t i / 2)) := by
      have h2 : (1 - q) ^ t i ≤ Real.exp (-(q * t i)) := by
        have h3 := pow_le_pow_left₀ h1q.le
          (show 1 - q ≤ Real.exp (-q) by linarith [Real.add_one_le_exp (-q)]) (t i)
        rwa [← Real.exp_natCast_mul, mul_neg, mul_comm] at h3
      refine (Real.sqrt_le_sqrt h2).trans_eq ?_
      rw [← Real.exp_half, neg_div]
    refine h1.trans ?_
    rw [← Real.exp_natCast_mul, Real.exp_le_exp]
    have h4 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 15 by norm_num) i
    rw [show (1 : ℝ) + 1 / 15 = 16 / 15 by norm_num] at h4
    have h5 : 9 * ((i : ℝ) / 15) ≤ t i := by
      refine le_trans ?_ (ht i)
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 hq.le
    linarith
  · refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
      (summable_geometric_of_lt_one (show (0 : ℝ) ≤ 15 / 16 by norm_num) (by norm_num))
    have h1 : (16 / 15 : ℝ) ^ i ≤ t i :=
      le_trans (le_mul_of_one_le_left (by positivity) (by norm_num)) (ht i)
    have h2 := one_div_le_one_div_of_le (by positivity) h1
    rwa [← one_div_pow, one_div_div] at h2

/-- The factor of one scale of the bisection, as an exponential of its error. -/
private theorem inv_one_sub_mul_le_exp {s σ a : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ σ) (hσ : σ < 1)
    (ha : 0 ≤ a) : (1 - s)⁻¹ * (1 + a) ≤ Real.exp (s / (1 - σ) + a) := by
  have h1 : 0 < 1 - s := by linarith
  have h2 : (1 - s)⁻¹ ≤ Real.exp (s / (1 - σ)) := by
    have h3 : (1 - s)⁻¹ = s / (1 - s) + 1 := by
      field_simp
      ring
    have h4 : s / (1 - s) ≤ s / (1 - σ) :=
      div_le_div_of_nonneg_left hs0 (sub_pos.2 hσ) (by linarith)
    rw [h3]
    exact (add_le_add h4 le_rfl).trans (Real.add_one_le_exp _)
  have h5 : 1 + a ≤ Real.exp a := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  rw [Real.exp_add]
  exact mul_le_mul h2 h5 (add_nonneg zero_le_one ha) (Real.exp_pos _).le

/-- **Poincaré's inequality with a constant that does not depend on the length.** -/
theorem exists_eastPoincare (hq : 0 < q) (hq1 : q < 1) :
    ∃ C > 0, ∀ n, EastPoincare q n C := by
  set σ := √(1 - q) with hσ
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  have hσ0 : 0 < σ := Real.sqrt_pos.2 h1q
  have hσ1 : σ < 1 := by
    rw [hσ, Real.sqrt_lt' one_pos]
    linarith
  set K : ℝ := (1 - σ)⁻¹ with hK
  have hK1 : 1 ≤ K := one_le_inv_iff₀.2 ⟨sub_pos.2 hσ1, by linarith⟩
  have hshort : ∀ n, EastPoincare q n (K ^ n) := eastPoincare_inv_pow hq hq1
  -- the scales `M i` and the widths `t i` of the window
  set M : ℕ → ℕ := fun i => Nat.rec 1000 (fun _ a => a + a / 3) i with hM
  have hM0 : M 0 = 1000 := rfl
  have hMs : ∀ i, M (i + 1) = M i + M i / 3 := fun _ => rfl
  have hMlow : ∀ i, 1000 * (5 / 4 : ℝ) ^ i ≤ M i ∧ 1000 ≤ M i := by
    intro i
    induction i with
    | zero => simp [hM0]
    | succ i ih =>
      have h1 : 5 * M i ≤ 4 * M (i + 1) := by
        rw [hMs]
        omega
      have h2 : (5 : ℝ) * M i ≤ 4 * M (i + 1) := by exact_mod_cast h1
      refine ⟨?_, ih.2.trans (hMs i ▸ Nat.le_add_right _ _)⟩
      rw [pow_succ]
      linarith [ih.1]
  set t : ℕ → ℕ := fun i => ⌊10 * (16 / 15 : ℝ) ^ i⌋₊ with htdef
  have ht10 : ∀ i, 10 ≤ t i := fun i => by
    refine Nat.le_floor ?_
    have : (1 : ℝ) ≤ (16 / 15) ^ i := one_le_pow₀ (by norm_num)
    push_cast
    linarith
  have htlow : ∀ i, 9 * (16 / 15 : ℝ) ^ i ≤ t i := fun i => by
    have h1 : (1 : ℝ) ≤ (16 / 15) ^ i := one_le_pow₀ (by norm_num)
    have h2 := Nat.lt_floor_add_one (10 * (16 / 15 : ℝ) ^ i)
    simp only [htdef]
    linarith
  have htM : ∀ i, t i ^ 3 ≤ M i := fun i => by
    have h1 : (t i : ℝ) ≤ 10 * (16 / 15) ^ i := Nat.floor_le (by positivity)
    have h2 : (t i : ℝ) ^ 3 ≤ 1000 * (5 / 4) ^ i := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 3).trans ?_
      rw [mul_pow, ← pow_mul, mul_comm i 3, pow_mul]
      refine mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) (by norm_num) i)
        (by positivity) (by positivity)
    exact_mod_cast h2.trans (hMlow i).1
  -- the factors of the scales have a convergent product
  set s : ℕ → ℝ := fun i => √((1 - q) ^ t i) with hs
  set e : ℕ → ℝ := fun i => s i / (1 - σ) + 1 / t i with he
  have hsσ : ∀ i, s i ≤ σ := fun i => by
    refine Real.sqrt_le_sqrt ?_
    have h10 := ht10 i
    calc (1 - q) ^ t i ≤ (1 - q) ^ 1 :=
          pow_le_pow_of_le_one h1q.le (by linarith) (by omega)
      _ = 1 - q := pow_one _
  have hfactor : ∀ i, (1 - s i)⁻¹ * (1 + 1 / t i) ≤ Real.exp (e i) := fun i =>
    inv_one_sub_mul_le_exp (Real.sqrt_nonneg _) (hsσ i) hσ1 (by positivity)
  have hsum : Summable e := summable_bisection_errors hq hq1 htlow _
  have he0 : ∀ i, 0 ≤ e i := fun i =>
    add_nonneg (div_nonneg (Real.sqrt_nonneg _) (sub_pos.2 hσ1).le) (by positivity)
  -- induction over the scales
  have hK0 : 0 < K ^ 1000 := pow_pos (zero_lt_one.trans_le hK1) _
  have hscale : ∀ i, ∀ m ≤ M i,
      EastPoincare q m (K ^ 1000 * Real.exp (∑ j ∈ range i, e j)) := by
    intro i
    induction i with
    | zero =>
      intro m hm
      rw [range_zero, sum_empty, Real.exp_zero, mul_one]
      exact (hshort m).mono_const (pow_le_pow_right₀ hK1 (hM0 ▸ hm)) hq.le hq1.le
    | succ i ih =>
      intro m hm
      have hCi : 0 ≤ K ^ 1000 * Real.exp (∑ j ∈ range i, e j) :=
        mul_nonneg hK0.le (Real.exp_pos _).le
      have hmono : K ^ 1000 * Real.exp (∑ j ∈ range i, e j)
          ≤ K ^ 1000 * Real.exp (∑ j ∈ range (i + 1), e j) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0.le
        rw [sum_range_succ]
        exact le_add_of_nonneg_right (he0 i)
      rcases le_or_gt m (M i) with h | h
      · exact (ih m h).mono_const hmono hq.le hq1.le
      have h10 := ht10 i
      refine (poincare_bisect hq hq1 (by omega) (htM i) h (hMs i ▸ hm) hCi ih).mono_const ?_
        hq.le hq1.le
      rw [sum_range_succ, Real.exp_add, ← mul_assoc, div_eq_mul_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hfactor i) hCi
  refine ⟨K ^ 1000 * Real.exp (∑' j, e j), mul_pos hK0 (Real.exp_pos _), fun n => ?_⟩
  have hn : n ≤ M n := by
    have h : ∀ i, i ≤ M i := by
      intro i
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have := (hMlow i).2
        rw [hMs]
        omega
    exact h n
  refine (hscale n n hn).mono_const ?_ hq.le hq1.le
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0.le
  exact hsum.sum_le_tsum _ fun i _ => he0 i

end PhysicsMath.StatisticalMechanics.GlassyDynamics
