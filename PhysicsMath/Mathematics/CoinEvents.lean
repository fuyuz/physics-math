module

public import PhysicsMath.Mathematics.CoinTosses
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# Functions of independent coin tosses: correlation and derivative

`∑ S, coinWeight p S * f S` is the mean of the function `f` of the set of coins that come up
heads. Pure mathematics; no physical assumption is used.

## Main results
- `sum_coinWeight_mul_le`: **Harris' inequality**: increasing functions are positively correlated
- `hasDerivAt_sum_coinWeight_const`: **Russo's formula**: if all coins show heads with probability
  `x`, the derivative of the mean in `x` is the sum over the coins of the mean change that flipping
  that coin from tails to heads produces

## References
- T. E. Harris, *A lower bound for the critical probability in a certain percolation process*,
  Proc. Camb. Philos. Soc. **56**, 13 (1960)
-/

@[expose] public section

open Finset

namespace PhysicsMath.Mathematics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weight of a set of coins as one product over the coins. -/
theorem coinWeight_eq_prod_ite {R : Type*} [CommRing R] (p : ι → R) (S : Finset ι) :
    coinWeight p S = ∏ i, if i ∈ S then p i else 1 - p i := by
  rw [coinWeight, prod_ite]
  congr 2 <;> ext <;> simp

theorem coinWeight_nonneg {p : ι → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (S : Finset ι) :
    0 ≤ coinWeight p S :=
  mul_nonneg (prod_nonneg fun i _ => h0 i) (prod_nonneg fun i _ => sub_nonneg.2 (h1 i))

/-- The weight is modular for union and intersection. -/
theorem coinWeight_mul_coinWeight {R : Type*} [CommRing R] (p : ι → R) (S T : Finset ι) :
    coinWeight p S * coinWeight p T = coinWeight p (S ∩ T) * coinWeight p (S ∪ T) := by
  simp only [coinWeight_eq_prod_ite, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT, mul_comm]

/-- **Harris' inequality**: two increasing functions of independent coin tosses are positively
correlated. -/
theorem sum_coinWeight_mul_le {p : ι → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    {f g : Finset ι → ℝ} (hf : Monotone f) (hg : Monotone g) :
    (∑ S, coinWeight p S * f S) * (∑ S, coinWeight p S * g S)
      ≤ ∑ S, coinWeight p S * (f S * g S) := by
  have key := fkg (fun S => f S - f ∅) (fun S => g S - g ∅) (coinWeight p)
    (fun S => coinWeight_nonneg h0 h1 S) (fun S => sub_nonneg.2 (hf (empty_subset S)))
    (fun S => sub_nonneg.2 (hg (empty_subset S)))
    (fun _ _ h => sub_le_sub_right (hf h) _) (fun _ _ h => sub_le_sub_right (hg h) _)
    fun a b => (coinWeight_mul_coinWeight p a b).le
  have h1 : ∀ h : Finset ι → ℝ, ∑ S, coinWeight p S * (h S - h ∅)
      = ∑ S, coinWeight p S * h S - h ∅ := fun h => by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_coinWeight, one_mul]
  have h2 : ∑ S, coinWeight p S * ((f S - f ∅) * (g S - g ∅))
      = ∑ S, coinWeight p S * (f S * g S) - (∑ S, coinWeight p S * f S) * g ∅
        - (∑ S, coinWeight p S * g S) * f ∅ + f ∅ * g ∅ := by
    have expand : ∀ S, coinWeight p S * ((f S - f ∅) * (g S - g ∅))
        = coinWeight p S * (f S * g S) - coinWeight p S * f S * g ∅
          - coinWeight p S * g S * f ∅ + coinWeight p S * (f ∅ * g ∅) := fun S => by ring
    simp only [expand, sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_coinWeight, one_mul]
  rw [h1, h1, h2, sum_coinWeight, one_mul] at key
  linear_combination key

omit [Fintype ι] in
/-- The derivative of the factor of one coin. -/
private theorem hasDerivAt_coinWeight_factor (S : Finset ι) (i : ι) (x : ℝ) :
    HasDerivAt (fun x : ℝ => if i ∈ S then x else 1 - x) (if i ∈ S then 1 else -1) x := by
  split_ifs
  exacts [hasDerivAt_id x, (hasDerivAt_id x).const_sub 1]

/-- The sets with and without the coin `i` pair up. -/
private theorem sum_insert_erase (i : ι) (w : Finset ι → ℝ) (f : Finset ι → ℝ)
    (hw : ∀ S, i ∉ S → w (insert i S) = w S) :
    ∑ S, w S * (if i ∈ S then 1 else -1) * f S
      = ∑ S with i ∉ S, w S * (f (insert i S) - f S) := by
  rw [← sum_filter_not_add_sum_filter univ (fun S => i ∈ S)]
  have h : ∑ S with i ∈ S, w S * (if i ∈ S then 1 else -1) * f S
      = ∑ S with i ∉ S, w S * f (insert i S) := by
    refine sum_nbij' (fun S => S.erase i) (fun S => insert i S) (fun S hS => ?_) (fun S hS => ?_)
      (fun S hS => ?_) (fun S hS => ?_) fun S hS => ?_
    · simp
    · simp
    · exact insert_erase (by simpa using hS)
    · exact erase_insert (by simpa using hS)
    · have hi : i ∈ S := by simpa using hS
      have := hw (S.erase i) (notMem_erase i S)
      rw [insert_erase hi] at this
      simp [hi, this]
  rw [h, ← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  have hi : i ∉ S := (mem_filter.1 hS).2
  rw [ite_eq_right hi]
  ring

/-- **Russo's formula**: the derivative in `x` of the mean of `f`, where all coins show heads with
probability `x`. -/
theorem hasDerivAt_sum_coinWeight_const (f : Finset ι → ℝ) (x : ℝ) :
    HasDerivAt (fun x => ∑ S, coinWeight (fun _ : ι => x) S * f S)
      (∑ i, ∑ S, coinWeight (fun _ : ι => x) S * (f (insert i S) - f (S.erase i))) x := by
  have hd : ∀ S : Finset ι, HasDerivAt (fun x : ℝ => coinWeight (fun _ : ι => x) S)
      (∑ i, (∏ j ∈ univ.erase i, if j ∈ S then x else 1 - x) * if i ∈ S then 1 else -1) x := by
    intro S
    simp only [coinWeight_eq_prod_ite]
    simpa only [smul_eq_mul] using
      HasDerivAt.fun_finsetProd fun i (_ : i ∈ univ) => hasDerivAt_coinWeight_factor S i x
  refine (HasDerivAt.fun_sum fun S _ => (hd S).mul_const (f S)).congr_deriv ?_
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  set w : Finset ι → ℝ := fun S => ∏ j ∈ univ.erase i, if j ∈ S then x else 1 - x with hw
  have hwi : ∀ S, w (insert i S) = w S := fun S => prod_congr rfl fun j hj => by
    simp [(mem_erase.1 hj).1]
  have hwe : ∀ S, w (S.erase i) = w S := fun S => prod_congr rfl fun j hj => by
    simp [(mem_erase.1 hj).1]
  rw [sum_insert_erase i w f fun S _ => hwi S, sum_filter]
  -- On the right, both weights of the coin `i` add up to one.
  have hfac : ∀ S, coinWeight (fun _ : ι => x) S = (if i ∈ S then x else 1 - x) * w S :=
    fun S => by
      rw [coinWeight_eq_prod_ite, ← mul_prod_erase univ _ (mem_univ i)]
  have h' : ∑ S, coinWeight (fun _ : ι => x) S * (f (insert i S) - f (S.erase i))
      = ∑ S with i ∉ S, w S * (f (insert i S) - f S) := by
    rw [← sum_filter_not_add_sum_filter univ (fun S => i ∈ S)]
    have h2 : ∑ S with i ∈ S, coinWeight (fun _ : ι => x) S * (f (insert i S) - f (S.erase i))
        = ∑ S with i ∉ S, x * w S * (f (insert i S) - f S) := by
      refine sum_nbij' (fun S => S.erase i) (fun S => insert i S) (fun S hS => ?_)
        (fun S hS => ?_) (fun S hS => ?_) (fun S hS => ?_) fun S hS => ?_
      · simp
      · simp
      · exact insert_erase (by simpa using hS)
      · exact erase_insert (by simpa using hS)
      · have hi : i ∈ S := by simpa using hS
        rw [hfac, ite_eq_left hi, hwe, insert_erase hi, insert_eq_of_mem hi]
    rw [h2, ← sum_add_distrib]
    refine sum_congr rfl fun S hS => ?_
    have hi : i ∉ S := (mem_filter.1 hS).2
    rw [hfac, ite_eq_right hi, erase_eq_of_notMem hi]
    ring
  rw [h', sum_filter]

end PhysicsMath.Mathematics
