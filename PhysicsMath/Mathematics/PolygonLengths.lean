module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The length of a sum of complex numbers with given moduli

Let `z_i` be finitely many complex numbers with the moduli `x_i`, and free phases. Then the values
of `|∑ z_i|` are exactly the `t` with `0 ≤ t ≤ ∑ x_i` and `2 x_i - ∑ x_j ≤ t` for all `i`: the
sides `x_i` and `t` close a polygon when none of them is longer than the others together.
Pure mathematics; no physical assumption is used.

## Main results
- `exists_norm_add_eq`: two complex numbers
- `setOf_norm_sum_eq`: the set of the values
-/

@[expose] public section

open Finset

namespace PhysicsMath.Mathematics

/-- A second side of length `a` can be turned until the sum has any length allowed by the triangle
inequality. -/
theorem exists_norm_add_eq (σ : ℂ) {a t : ℝ} (ha : 0 ≤ a) (h1 : |‖σ‖ - a| ≤ t)
    (h2 : t ≤ ‖σ‖ + a) : ∃ w : ℂ, ‖w‖ = a ∧ ‖σ + w‖ = t := by
  set r := ‖σ‖ with hr
  -- the phase of `σ`
  set e : ℂ := Complex.exp (σ.arg * Complex.I) with he
  have hσ : (r : ℂ) * e = σ := Complex.norm_mul_exp_arg_mul_I σ
  have he1 : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  set f : ℝ → ℝ := fun θ => ‖(r : ℂ) + a * Complex.exp (θ * Complex.I)‖ with hf
  have hcont : Continuous f := by
    rw [hf]
    fun_prop
  have h0 : f 0 = r + a := by
    simp only [hf, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    rw [← Complex.ofReal_add, Complex.norm_of_nonneg (add_nonneg (norm_nonneg σ) ha)]
  have hπ : f Real.pi = |r - a| := by
    simp only [hf, Complex.exp_pi_mul_I, mul_neg, mul_one]
    rw [← sub_eq_add_neg, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc' Real.pi_pos.le hcont.continuousOn
    (show t ∈ Set.Icc (f Real.pi) (f 0) by rw [h0, hπ]; exact ⟨h1, h2⟩)
  refine ⟨a * Complex.exp (θ * Complex.I) * e, ?_, ?_⟩
  · rw [norm_mul, norm_mul, Complex.norm_of_nonneg ha, Complex.norm_exp_ofReal_mul_I, he1,
      mul_one, mul_one]
  · rw [← hσ, ← add_mul, norm_mul, he1, mul_one]
    exact hθ

variable {ι : Type*}

private theorem exists_norm_sum_eq [DecidableEq ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (s : Finset ι) : ∀ t : ℝ, 0 ≤ t → (∀ i ∈ s, 2 * x i - ∑ j ∈ s, x j ≤ t) →
      t ≤ ∑ j ∈ s, x j → ∃ z : ι → ℂ, (∀ i ∈ s, ‖z i‖ = x i) ∧ ‖∑ i ∈ s, z i‖ = t := by
  induction s using Finset.induction_on with
  | empty =>
    intro t ht _ h
    exact ⟨0, by simp, by simpa using le_antisymm ht (by simpa using h)⟩
  | insert b s hb ih =>
    intro t ht hlow hup
    rw [sum_insert hb] at hlow hup
    set S := ∑ j ∈ s, x j with hS
    set a := x b with haa
    have ha : 0 ≤ a := hx b
    have hxS : ∀ i ∈ s, x i ≤ S := fun i hi => single_le_sum (fun j _ => hx j) hi
    have hb' : 2 * a - (a + S) ≤ t := hlow b (mem_insert_self _ _)
    -- the length of the sum of the other sides
    set r := s.fold max |t - a| fun i => 2 * x i - S with hr
    have hr1 : |t - a| ≤ r := (le_fold_max _).2 (Or.inl le_rfl)
    have hr2 : ∀ i ∈ s, 2 * x i - S ≤ r := fun i hi =>
      (le_fold_max _).2 (Or.inr ⟨i, hi, le_rfl⟩)
    have hta : |t - a| ≤ S := abs_le.2 ⟨by linarith, by linarith⟩
    have hr3 : r ≤ S := (fold_max_le _).2 ⟨hta, fun i hi => by linarith [hxS i hi]⟩
    have hr4 : r ≤ t + a := by
      refine (fold_max_le _).2 ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun i hi => ?_⟩
      linarith [hlow i (mem_insert_of_mem hi)]
    obtain ⟨z, hz, hzs⟩ := ih r ((abs_nonneg _).trans hr1) hr2 hr3
    obtain ⟨h5, h6⟩ := abs_le.1 hr1
    obtain ⟨w, hw, hwt⟩ := exists_norm_add_eq (∑ i ∈ s, z i) ha (t := t)
      (by rw [hzs]; exact abs_le.2 ⟨by linarith, by linarith⟩) (by rw [hzs]; linarith)
    have hne : ∀ i ∈ s, i ≠ b := fun i hi h => hb (h ▸ hi)
    refine ⟨Function.update z b w, fun i hi => ?_, ?_⟩
    · rcases mem_insert.1 hi with rfl | hi
      · rw [Function.update_self, hw]
      · rw [Function.update_of_ne (hne i hi), hz i hi]
    · rw [sum_insert hb, Function.update_self, add_comm, ← hwt]
      congr 2
      exact sum_congr rfl fun i hi => Function.update_of_ne (hne i hi) _ _

/-- **The lengths of a sum with given moduli**: the values of `|∑ z_i|` with `|z_i| = x_i` are
those `t` for which the sides `x_i` and `t` close a polygon. -/
theorem setOf_norm_sum_eq [Fintype ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    {t : ℝ | ∃ z : ι → ℂ, (∀ i, ‖z i‖ = x i) ∧ ‖∑ i, z i‖ = t}
      = {t | 0 ≤ t ∧ (∀ i, 2 * x i - ∑ j, x j ≤ t) ∧ t ≤ ∑ j, x j} := by
  classical
  ext t
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨norm_nonneg _, fun i => ?_, (norm_sum_le _ _).trans_eq (sum_congr rfl fun j _ => hz j)⟩
    have h1 := sum_erase_add univ z (mem_univ i)
    have h2 := sum_erase_add univ x (mem_univ i)
    have h3 : ‖∑ j ∈ univ.erase i, z j‖ ≤ ∑ j ∈ univ.erase i, x j :=
      (norm_sum_le _ _).trans_eq (sum_congr rfl fun j _ => hz j)
    have h4 : ‖z i‖ - ‖∑ j ∈ univ.erase i, z j‖ ≤ ‖∑ j, z j‖ := by
      rw [← h1, add_comm]
      exact norm_sub_le_norm_add _ _
    linarith [hz i]
  · rintro ⟨h0, h1, h2⟩
    obtain ⟨z, hz, h⟩ := exists_norm_sum_eq hx univ t h0 (fun i _ => h1 i) h2
    exact ⟨z, fun i => hz i (mem_univ i), h⟩

end PhysicsMath.Mathematics
