module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The smooth maximum of finitely many functions

For finitely many numbers `y i` and `n > 0` the smooth maximum `log (∑ᵢ e^{n yᵢ})/n` lies between
the maximum of the `y i` and this maximum plus `log N/n`. Its derivatives are means with the weights
`pᵢ = e^{n yᵢ}/∑ⱼ e^{n yⱼ}`. If the `y i` are functions with `y'' = -y`, such as `cos (x - θᵢ)`, the
smooth maximum `g` satisfies `g + g'' > 0`: this sum is the entropy of the weights divided by `n`
plus `n` times the variance of the `y' i`. Pure mathematics; no physical assumption is used.

## Main definitions
- `softMax n y`: the smooth maximum
- `softMean n y z`: the mean `∑ᵢ pᵢ zᵢ`

## Main results
- `le_softMax`, `softMax_le`, `softMean_lt_softMax`
- `softMean_comp_perm_le`: a permutation of `y` does not increase its mean
- `hasDerivAt_softMax`, `hasDerivAt_softMean`
- `softMax_add_second_deriv_pos`: `g + g'' > 0`
- `tendsto_softMax`, `tendsto_softMean`: the limits for `n → ∞`
-/

@[expose] public section

open Filter Finset Real
open scoped Topology

namespace PhysicsMath.Mathematics

variable {ι : Type*} [Fintype ι] {n : ℝ} {y z : ι → ℝ}

/-- **The smooth maximum** `log (∑ᵢ e^{n yᵢ})/n`. -/
noncomputable def softMax (n : ℝ) (y : ι → ℝ) : ℝ := log (∑ i, exp (n * y i)) / n

/-- **The mean with the weights** `e^{n yᵢ}/∑ⱼ e^{n yⱼ}`. -/
noncomputable def softMean (n : ℝ) (y z : ι → ℝ) : ℝ :=
  (∑ i, exp (n * y i) * z i) / ∑ i, exp (n * y i)

section Nonempty

variable [Nonempty ι]

theorem sum_exp_mul_pos (n : ℝ) (y : ι → ℝ) : 0 < ∑ i, exp (n * y i) :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

theorem le_softMax (hn : 0 < n) (y : ι → ℝ) (i : ι) : y i ≤ softMax n y := by
  rw [softMax, le_div_iff₀ hn, le_log_iff_exp_le (sum_exp_mul_pos n y), mul_comm]
  exact single_le_sum (f := fun i => exp (n * y i)) (fun _ _ => (exp_pos _).le) (mem_univ i)

theorem softMax_le (hn : 0 < n) {M : ℝ} (h : ∀ i, y i ≤ M) :
    softMax n y ≤ M + log (Fintype.card ι) / n := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have h1 : ∑ i, exp (n * y i) ≤ Fintype.card ι * exp (n * M) := by
    rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
    exact sum_le_sum fun i _ => exp_le_exp.2 (mul_le_mul_of_nonneg_left (h i) hn.le)
  have h2 := log_le_log (sum_exp_mul_pos n y) h1
  rw [log_mul hN.ne' (exp_ne_zero _), log_exp] at h2
  rw [softMax, div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
  linarith

/-- The square of a mean is at most the mean of the squares. -/
theorem sq_softMean_le (n : ℝ) (y z : ι → ℝ) :
    softMean n y z ^ 2 ≤ softMean n y fun i => z i ^ 2 := by
  have hS := sum_exp_mul_pos n y
  rw [softMean, softMean, div_pow, div_le_div_iff₀ (pow_pos hS 2) hS, pow_two (∑ i, exp _),
    ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hS.le
  rw [mul_comm]
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => (exp_pos _).le)
    (fun i _ => mul_nonneg (exp_pos _).le (sq_nonneg _)) fun i _ => le_of_eq (by ring)

/-- A permutation of the numbers `y i` does not increase their mean. -/
theorem softMean_comp_perm_le (hn : 0 < n) (y : ι → ℝ) (σ : Equiv.Perm ι) :
    (softMean n y fun i => y (σ i)) ≤ softMean n y y := by
  refine div_le_div_of_nonneg_right (Monovary.sum_mul_comp_perm_le_sum_mul fun i j h => ?_)
    (sum_exp_mul_pos n y).le
  exact exp_le_exp.2 (mul_le_mul_of_nonneg_left h.le hn.le)

/-- The mean of the numbers `y i` is smaller than their smooth maximum: the difference is the
entropy of the weights divided by `n`. -/
theorem softMean_lt_softMax [Nontrivial ι] (hn : 0 < n) (y : ι → ℝ) :
    softMean n y y < softMax n y := by
  have hS := sum_exp_mul_pos n y
  have h1 : ∀ i, y i < softMax n y := fun i => by
    obtain ⟨j, hj⟩ := exists_ne i
    rw [softMax, lt_div_iff₀ hn, lt_log_iff_exp_lt hS, mul_comm]
    exact single_lt_sum (f := fun i => exp (n * y i)) hj (mem_univ i) (mem_univ j)
      (exp_pos _) fun _ _ _ => (exp_pos _).le
  rw [softMean, div_lt_iff₀ hS, mul_comm, sum_mul]
  exact sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
    mul_lt_mul_of_pos_left (h1 i) (exp_pos _)

section Deriv

variable {a b : ι → ℝ → ℝ} {x : ℝ}

omit [Fintype ι] [Nonempty ι] in
private theorem hasDerivAt_exp_mul (ha : ∀ i, HasDerivAt (a i) (b i x) x) (n : ℝ) (i : ι) :
    HasDerivAt (fun x => exp (n * a i x)) (exp (n * a i x) * (n * b i x)) x :=
  ((ha i).const_mul n).exp

/-- The derivative of the smooth maximum is the mean of the derivatives. -/
theorem hasDerivAt_softMax (hn : n ≠ 0) (ha : ∀ i, HasDerivAt (a i) (b i x) x) :
    HasDerivAt (fun x => softMax n fun i => a i x)
      (softMean n (fun i => a i x) fun i => b i x) x := by
  have h1 := HasDerivAt.fun_sum (u := univ) fun i _ => hasDerivAt_exp_mul ha n i
  refine ((h1.log (sum_exp_mul_pos n _).ne').div_const n).congr_deriv ?_
  rw [softMean, div_right_comm]
  congr 1
  rw [sum_div]
  exact sum_congr rfl fun i _ => by field_simp

/-- The derivative of a mean. -/
theorem hasDerivAt_softMean {c : ι → ℝ} (ha : ∀ i, HasDerivAt (a i) (b i x) x)
    (hb : ∀ i, HasDerivAt (b i) (c i) x) :
    HasDerivAt (fun x => softMean n (fun i => a i x) fun i => b i x)
      (softMean n (fun i => a i x) c + n * ((softMean n (fun i => a i x) fun i => b i x ^ 2)
        - (softMean n (fun i => a i x) fun i => b i x) ^ 2)) x := by
  have hS := (sum_exp_mul_pos n fun i => a i x).ne'
  have h1 := HasDerivAt.fun_sum (u := univ) fun i _ => hasDerivAt_exp_mul ha n i
  have h2 := HasDerivAt.fun_sum (u := univ) fun i _ => (hasDerivAt_exp_mul ha n i).mul (hb i)
  have e1 : ∑ i, exp (n * a i x) * (n * b i x) = n * ∑ i, exp (n * a i x) * b i x := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, (exp (n * a i x) * (n * b i x) * b i x + exp (n * a i x) * c i)
      = n * ∑ i, exp (n * a i x) * b i x ^ 2 + ∑ i, exp (n * a i x) * c i := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  refine (h2.div h1 hS).congr_deriv ?_
  rw [e1, e2]
  simp only [softMean, Pi.mul_apply]
  field_simp
  ring

/-- **The smooth maximum of functions with `a'' = -a` satisfies `g + g'' > 0`**; the second
derivative is written as in `hasDerivAt_softMean`. -/
theorem softMax_add_second_deriv_pos [Nontrivial ι] (hn : 0 < n) (y z : ι → ℝ) :
    0 < softMax n y + (softMean n y (fun i => -y i)
      + n * ((softMean n y fun i => z i ^ 2) - softMean n y z ^ 2)) := by
  have h1 := softMean_lt_softMax hn y
  have h2 := mul_nonneg hn.le (sub_nonneg.2 (sq_softMean_le n y z))
  have h3 : (softMean n y fun i => -y i) = -softMean n y y := by
    simp only [softMean, mul_neg, sum_neg_distrib, neg_div]
  rw [h3]
  linarith

end Deriv

/-- `softMax n y → y i` for `n → ∞`, if `y i` is the largest of the numbers. -/
theorem tendsto_softMax {i : ι} (h : ∀ j, y j ≤ y i) :
    Tendsto (fun n => softMax n y) atTop (𝓝 (y i)) := by
  have h1 : Tendsto (fun n : ℝ => y i + log (Fintype.card ι) / n) atTop (𝓝 (y i)) := by
    simpa using (tendsto_const_nhds (x := y i)).add
      (tendsto_const_nhds (x := log (Fintype.card ι)).div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn using le_softMax hn y i
  · filter_upwards [eventually_gt_atTop 0] with n hn using softMax_le hn h

end Nonempty

/-- `softMean n y z → z i` for `n → ∞`, if `y i` is larger than all other `y j`. -/
theorem tendsto_softMean {i : ι} (h : ∀ j, j ≠ i → y j < y i) (z : ι → ℝ) :
    Tendsto (fun n => softMean n y z) atTop (𝓝 (z i)) := by
  classical
  have h1 : ∀ j, Tendsto (fun n : ℝ => exp (n * (y j - y i))) atTop
      (𝓝 (if j = i then 1 else 0)) := fun j => by
    split_ifs with hj
    · simp [hj]
    · exact tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (sub_neg.2 (h j hj)))
  have h2 := (tendsto_finsetSum univ fun j _ => (h1 j).mul_const (z j)).div
    (tendsto_finsetSum univ fun j _ => h1 j) (by simp)
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, div_one] at h2
  refine h2.congr fun n => ?_
  have e : ∀ j, exp (n * (y j - y i)) = exp (n * y j) * exp (-(n * y i)) := fun j => by
    rw [← exp_add]
    congr 1
    ring
  simp only [Pi.div_apply, e, mul_right_comm _ (exp (-(n * y i)))]
  rw [← sum_mul, ← sum_mul, mul_div_mul_right _ _ (exp_ne_zero _), softMean]

end PhysicsMath.Mathematics
