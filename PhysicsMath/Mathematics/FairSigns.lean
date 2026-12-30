module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import PhysicsMath.Mathematics.SignSums

/-!
# Probabilities on a finite set with equal weights, and independent fair signs

`uniformProbability A` is the fraction of the elements of a finite type with the property `A`. On
the configurations `ι → ℤˣ` this is the law of independent fair signs. Pure mathematics; no
physical assumption is used.

## Main results
- `uniformProbability_comp_equiv`: a bijection does not change the probability
- `uniformProbability_exists_le`: the union bound
- `uniformProbability_sum_signValue_le`: **Hoeffding's inequality** for fair signs,
  `P(∑_{k ∈ s} σ_k ≤ -a) ≤ exp (-a² / (2 |s|))`
-/

@[expose] public section

open Real Finset

namespace PhysicsMath.Mathematics

variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']

open Classical in
/-- The fraction of the elements of `Ω` with the property `A`. -/
noncomputable def uniformProbability (A : Ω → Prop) : ℝ :=
  (univ.filter A).card / Fintype.card Ω

theorem uniformProbability_nonneg (A : Ω → Prop) : 0 ≤ uniformProbability A := by
  unfold uniformProbability
  positivity

theorem uniformProbability_le_one (A : Ω → Prop) : uniformProbability A ≤ 1 := by
  classical
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_le_univ _

theorem uniformProbability_mono {A B : Ω → Prop} (h : ∀ x, A x → B x) :
    uniformProbability A ≤ uniformProbability B := by
  classical
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (monotone_filter_right _ fun x _ => h x)

theorem uniformProbability_eq_zero {A : Ω → Prop} (h : ∀ x, ¬A x) : uniformProbability A = 0 := by
  classical
  rw [uniformProbability, filter_false_of_mem fun x _ => h x, card_empty, Nat.cast_zero,
    zero_div]

theorem uniformProbability_not [Nonempty Ω] (A : Ω → Prop) :
    uniformProbability (fun x => ¬A x) = 1 - uniformProbability A := by
  classical
  have h := card_filter_add_card_filter_not (s := univ) A
  have h0 : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [eq_sub_iff_add_eq', uniformProbability, uniformProbability, ← add_div,
    div_eq_one_iff_eq h0]
  rw [card_univ] at h
  rw [← h, Nat.cast_add]
  congr 3
  congr

/-- A bijection does not change the probability. -/
theorem uniformProbability_comp_equiv (e : Ω ≃ Ω') (A : Ω' → Prop) :
    uniformProbability (fun x => A (e x)) = uniformProbability A := by
  classical
  rw [uniformProbability, uniformProbability, Fintype.card_congr e]
  congr 2
  exact card_equiv e fun x => by simp

/-- **The union bound**. -/
theorem uniformProbability_exists_le {κ : Type*} [Fintype κ] (A : κ → Ω → Prop) :
    uniformProbability (fun x => ∃ k, A k x) ≤ ∑ k, uniformProbability (A k) := by
  classical
  simp only [uniformProbability, ← sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h : (univ.filter fun x => ∃ k, A k x).card ≤ ∑ k, (univ.filter (A k)).card := by
    refine le_trans (card_le_card fun x hx => ?_) card_biUnion_le
    obtain ⟨k, hk⟩ := (mem_filter.1 hx).2
    exact mem_biUnion.2 ⟨k, mem_univ k, mem_filter.2 ⟨mem_univ x, hk⟩⟩
  rw [← Nat.cast_sum, Nat.cast_le]
  convert h

/-- **Markov's inequality** for the exponential: `P(f ≤ c) ≤ E exp (t (c - f))`. -/
theorem uniformProbability_le_sum_exp (f : Ω → ℝ) (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    uniformProbability (fun x => f x ≤ c) ≤ (∑ x, exp (t * (c - f x))) / Fintype.card Ω := by
  classical
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [card_filter, Nat.cast_sum]
  refine sum_le_sum fun x _ => ?_
  split_ifs with h
  · rw [Nat.cast_one]
    exact one_le_exp (mul_nonneg ht (sub_nonneg.2 h))
  · rw [Nat.cast_zero]
    exact (exp_pos _).le

/-- **Hoeffding's inequality** for independent fair signs. -/
theorem uniformProbability_sum_signValue_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) {a : ℝ} (ha : 0 ≤ a) :
    uniformProbability (fun σ : ι → ℤˣ => ∑ k ∈ s, signValue (σ k) ≤ -a)
      ≤ exp (-a ^ 2 / (2 * s.card)) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using uniformProbability_le_one _
  have hn : (0 : ℝ) < s.card := Nat.cast_pos.2 hs.card_pos
  set t : ℝ := a / s.card with ht
  have ht0 : 0 ≤ t := div_nonneg ha hn.le
  refine (uniformProbability_le_sum_exp _ _ ht0).trans ?_
  have hcard : (Fintype.card (ι → ℤˣ) : ℝ) = 2 ^ Fintype.card ι := by
    rw [Fintype.card_fun, Fintype.card_units_int, Nat.cast_pow, Nat.cast_ofNat]
  have hsum : ∑ σ : ι → ℤˣ, exp (t * (-a - ∑ k ∈ s, signValue (σ k)))
      = exp (-(t * a)) * (2 ^ Fintype.card ι * cosh t ^ s.card) := by
    have h : ∀ σ : ι → ℤˣ, exp (t * (-a - ∑ k ∈ s, signValue (σ k)))
        = exp (-(t * a)) * exp (∑ k, (if k ∈ s then -t else 0) * signValue (σ k)) := fun σ => by
      rw [← exp_add]
      congr 1
      simp only [ite_mul, zero_mul, sum_ite_mem, univ_inter, neg_mul, sum_neg_distrib,
        ← mul_sum]
      ring
    simp only [h, ← mul_sum, sum_exp_sum_signValue, prod_mul_distrib, prod_const, card_univ]
    congr 2
    rw [← prod_subset (subset_univ s) fun k _ hk => by rw [ite_eq_right hk, cosh_zero],
      ← prod_const]
    exact prod_congr rfl fun k hk => by rw [ite_eq_left hk, cosh_neg]
  rw [hsum, hcard, mul_left_comm, mul_div_cancel_left₀ _ (pow_ne_zero _ two_ne_zero)]
  have hcosh : cosh t ^ s.card ≤ exp (t ^ 2 / 2) ^ s.card :=
    pow_le_pow_left₀ (cosh_pos t).le (cosh_le_exp_half_sq t) _
  refine (mul_le_mul_of_nonneg_left hcosh (exp_pos _).le).trans (le_of_eq ?_)
  rw [← exp_natCast_mul, ← exp_add]
  congr 1
  rw [ht]
  field_simp
  ring

end PhysicsMath.Mathematics
