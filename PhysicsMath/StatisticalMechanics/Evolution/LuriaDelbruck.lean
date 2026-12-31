module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# The fluctuation test of Luria and Delbrück

Do mutations arise by chance while the bacteria grow, or in response to the virus that selects
them? The two answers give different distributions of the number of resistant bacteria in parallel
cultures.

**In response**: each of the `N` bacteria at the end mutates independently with the probability
`m/N`. The number of mutants tends to Poisson's distribution, whose variance equals its mean `m`.

**By chance, during growth**: a mutant founds a clone that grows like its culture. The number of
cells of a clone of age `t` is geometric with the parameter `e^{-t}` (Yule's pure birth process),
and the age of a clone in an exponentially growing culture has the density `e^{-t}`, so that a
clone has `k` members with the probability `1/(k (k + 1))`. The number of clones is Poisson with
mean `m`. This gives Lea and Coulson's recursion and generating function `(1-z)^{m(1-z)/z}`, and
**the mean number of mutants is infinite**: rare cultures with an early mutation dominate.

## Physical assumptions
Cells divide at random at the rate `1`, mutants as fast as the others, and no cell dies. Mutations
occur at random at a rate proportional to the size of the culture. The culture is observed late, so
that the age of a clone is exponentially distributed; the number of clones is Poisson. These
describe the model; no further postulate is used.

## Main definitions
- `poissonProb m n`, `yule k t`
- `cloneProb k`, `cloneSum j n`, `mutantProb m n`

## Main results
- `tendsto_binomial_poisson`, `hasSum_poisson_mean`, `hasSum_poisson_variance`
- `hasDerivAt_yule`: the equations of the pure birth process
- `integral_age_yule`: **the clone has `k` members with the probability `1/(k (k + 1))`**
- `mutantProb_zero`, `mutantProb_recursion`: **Lea and Coulson**
- `hasSum_mutantProb_mul_pow`: the generating function
- `hasSum_mutantProb`: the probabilities add up to `1`
- `not_summable_mul_mutantProb`: **the mean is infinite**

## References
- S. E. Luria, M. Delbrück, *Mutations of Bacteria from Virus Sensitivity to Virus Resistance*,
  Genetics **28**, 491 (1943), doi 10.1093/genetics/28.6.491
- D. E. Lea, C. A. Coulson, *The distribution of the numbers of mutants in bacterial populations*,
  J. Genet. **49**, 264 (1949), doi 10.1007/BF02986080
-/

@[expose] public section

open Set Real Filter MeasureTheory Finset
open scoped Topology Nat

namespace PhysicsMath.StatisticalMechanics.Evolution

/-! ### Mutation in response: Poisson's distribution -/

/-- Poisson's probability `e^{-m} m^n / n!`. -/
noncomputable def poissonProb (m : ℝ) (n : ℕ) : ℝ := exp (-m) * m ^ n / n !

theorem hasSum_poissonProb (m : ℝ) : HasSum (poissonProb m) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp m).mul_left (exp (-m))
  rw [← Real.exp_eq_exp_ℝ, ← exp_add, neg_add_cancel, exp_zero] at h
  exact h.congr_fun fun n => mul_div_assoc _ _ _

/-- **Many bacteria, each with a small probability**: the binomial distribution of the number of
mutants tends to Poisson's. -/
theorem tendsto_binomial_poisson (m : ℝ) (k : ℕ) :
    Tendsto (fun N : ℕ => N.choose k * (m / N) ^ k * (1 - m / N) ^ (N - k)) atTop
      (𝓝 (poissonProb m k)) := by
  refine ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop k (r := m)
    (p := fun N => m / N) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with N hN
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  field_simp

private theorem succ_mul_poissonProb (m : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * poissonProb m (n + 1) = m * poissonProb m n := by
  have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  rw [poissonProb, poissonProb, Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

/-- The mean of Poisson's distribution is `m`. -/
theorem hasSum_poisson_mean (m : ℝ) : HasSum (fun n : ℕ => n * poissonProb m n) m := by
  refine (hasSum_nat_add_iff' 1).1 ?_
  rw [sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have h := (hasSum_poissonProb m).mul_left m
  rw [mul_one] at h
  refine h.congr_fun fun n => ?_
  rw [Nat.cast_add_one, succ_mul_poissonProb]

/-- **The variance of Poisson's distribution equals its mean.** -/
theorem hasSum_poisson_variance (m : ℝ) :
    HasSum (fun n : ℕ => (n - m) ^ 2 * poissonProb m n) m := by
  have h2 : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * poissonProb m n) (m * (m + 1)) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    rw [sum_range_one, Nat.cast_zero, zero_pow two_ne_zero, zero_mul, sub_zero]
    refine (((hasSum_poisson_mean m).add (hasSum_poissonProb m)).mul_left m).congr_fun fun n => ?_
    rw [Nat.cast_add_one, sq, mul_assoc, succ_mul_poissonProb]
    ring
  have h := (h2.sub ((hasSum_poisson_mean m).mul_left (2 * m))).add
    ((hasSum_poissonProb m).mul_left (m ^ 2))
  have e : m * (m + 1) - 2 * m * m + m ^ 2 * 1 = m := by ring
  rw [e] at h
  exact h.congr_fun fun n => by ring

/-! ### The size of a clone -/

/-- **Yule's process**: the probability `e^{-t} (1 - e^{-t})^{k-1}` that a clone of age `t` has `k`
cells. -/
noncomputable def yule (k : ℕ) (t : ℝ) : ℝ := exp (-t) * (1 - exp (-t)) ^ (k - 1)

/-- A clone starts with one cell. -/
theorem yule_zero {k : ℕ} (hk : 1 ≤ k) : yule k 0 = if k = 1 then 1 else 0 := by
  rw [yule, neg_zero, exp_zero, sub_self, one_mul, zero_pow_eq]
  exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl

/-- **The master equation of the pure birth process**: each of `k` cells divides at the rate `1`,
`p k' = (k - 1) p (k - 1) - k p k`. -/
theorem hasDerivAt_yule {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    HasDerivAt (yule k) ((k - 1) * yule (k - 1) t - k * yule k t) t := by
  have he : HasDerivAt (fun t => exp (-t)) (-exp (-t)) t := by
    simpa using (hasDerivAt_id t).fun_neg.exp
  refine (he.fun_mul ((he.const_sub 1).fun_pow (k - 1))).congr_deriv ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rcases j with - | j
  · simp [yule]
  simp only [yule, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

/-- The probability `1/(k (k + 1))` that a clone has `k` cells; it vanishes for `k = 0`. -/
noncomputable def cloneProb (k : ℕ) : ℝ := 1 / (k * (k + 1))

theorem cloneProb_nonneg (k : ℕ) : 0 ≤ cloneProb k := by
  unfold cloneProb
  positivity

/-- **Averaged over the age of a clone**, with the density `e^{-t}`, the probability of `k` cells is
`1/(k (k + 1))`. -/
theorem integral_age_yule {k : ℕ} (hk : 1 ≤ k) :
    ∫ t in Ioi (0 : ℝ), exp (-t) * yule k t = cloneProb k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  set F : ℝ → ℝ := fun t => (1 - exp (-t)) ^ (j + 1) / (j + 1)
    - (1 - exp (-t)) ^ (j + 2) / (j + 2) with hF
  have he : ∀ t : ℝ, HasDerivAt (fun t => 1 - exp (-t)) (exp (-t)) t := fun t => by
    simpa using ((hasDerivAt_id t).fun_neg.exp).const_sub 1
  have hd : ∀ t, HasDerivAt F (exp (-t) * yule (j + 1) t) t := fun t => by
    refine ((((he t).fun_pow (j + 1)).div_const _).sub
      (((he t).fun_pow (j + 2)).div_const _)).congr_deriv ?_
    have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (j : ℝ) + 2 ≠ 0 := by positivity
    simp only [yule, Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega, pow_succ]
    push_cast
    field_simp
    ring
  have hlim : Tendsto F atTop (𝓝 ((1 - 0) ^ (j + 1) / (j + 1) - (1 - 0) ^ (j + 2) / (j + 2))) := by
    have h := (tendsto_exp_neg_atTop_nhds_zero.const_sub (1 : ℝ))
    exact ((h.pow _).div_const _).sub ((h.pow _).div_const _)
  have hpos : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ exp (-t) * yule (j + 1) t := fun t ht => by
    have : exp (-t) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (le_of_lt ht))
    exact mul_nonneg (exp_pos _).le (mul_nonneg (exp_pos _).le (pow_nonneg (sub_nonneg.2 this) _))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => hd t) hpos hlim]
  have h0 : F 0 = 0 := by simp [hF]
  have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (j : ℝ) + 1 + 1 ≠ 0 := by positivity
  have h3 : (j : ℝ) + 2 ≠ 0 := by positivity
  rw [h0, sub_zero, sub_zero, one_pow, one_pow, cloneProb]
  push_cast
  field_simp
  ring

/-! ### The number of mutants -/

/-- The probability that `j` independent clones have `n` cells together: the coefficient of `z^n`
in the `j`-th power of `∑ k, cloneProb k z^k`. -/
noncomputable def cloneSum (j n : ℕ) : ℝ := PowerSeries.coeff n (PowerSeries.mk cloneProb ^ j)

theorem cloneSum_zero (n : ℕ) : cloneSum 0 n = if n = 0 then 1 else 0 := by
  rw [cloneSum, pow_zero, PowerSeries.coeff_one]

/-- The clones are added one at a time. -/
theorem cloneSum_succ (j n : ℕ) :
    cloneSum (j + 1) n = ∑ k ∈ range (n + 1), cloneProb k * cloneSum j (n - k) := by
  rw [cloneSum, pow_succ', PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ fun a b =>
      PowerSeries.coeff a (PowerSeries.mk cloneProb) *
        PowerSeries.coeff b (PowerSeries.mk cloneProb ^ j)]
  simp only [PowerSeries.coeff_mk, cloneSum]

theorem cloneSum_nonneg (j n : ℕ) : 0 ≤ cloneSum j n := by
  induction j generalizing n with
  | zero => rw [cloneSum_zero]; split_ifs <;> norm_num
  | succ j ih =>
    rw [cloneSum_succ]
    exact sum_nonneg fun k _ => mul_nonneg (cloneProb_nonneg k) (ih _)

/-- Each clone has at least one cell. -/
theorem cloneSum_eq_zero {j n : ℕ} (h : n < j) : cloneSum j n = 0 := by
  have h0 : PowerSeries.X ∣ PowerSeries.mk cloneProb := by
    rw [PowerSeries.X_dvd_iff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_mk]
    simp [cloneProb]
  exact PowerSeries.X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd h0 j) n h

/-- The probability of `n` mutants: the number `j` of clones is Poisson with mean `m`. -/
noncomputable def mutantProb (m : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n + 1), poissonProb m j * cloneSum j n

/-- No mutant means no mutation. -/
theorem mutantProb_zero (m : ℝ) : mutantProb m 0 = exp (-m) := by
  simp [mutantProb, cloneSum_zero, poissonProb]

/-- The derivative of `C^{j+1}` is `(j+1) C^j C'`, coefficient by coefficient. -/
private theorem mul_cloneSum_succ (j : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    n * cloneSum (j + 1) n
      = (j + 1) * ∑ i ∈ range n, cloneSum j i / ((n - i : ℕ) + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := congrArg (PowerSeries.coeff n)
    (PowerSeries.derivative_pow (PowerSeries.mk cloneProb) (j + 1))
  have e : ((j + 1 : ℕ) : PowerSeries ℝ) = PowerSeries.C ((j : ℝ) + 1) := by
    rw [map_add, map_natCast, map_one, Nat.cast_add_one]
  rw [PowerSeries.coeff_derivative, Nat.add_sub_cancel, e, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ fun a b =>
      PowerSeries.coeff a (PowerSeries.mk cloneProb ^ j) *
        PowerSeries.coeff b (PowerSeries.derivative (PowerSeries.mk cloneProb))] at h
  rw [cloneSum, Nat.cast_add_one, mul_comm, h]
  refine congrArg _ (sum_congr rfl fun i hi => ?_)
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, cloneSum, cloneProb,
    show n + 1 - i = n - i + 1 by omega]
  have h1 : ((n - i : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  have h2 : ((n - i : ℕ) : ℝ) + 1 + 1 ≠ 0 := by positivity
  push_cast
  field_simp

/-- **Lea and Coulson's recursion**: `p n = (m/n) ∑_{i<n} p i/(n - i + 1)`. -/
theorem mutantProb_recursion (m : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    mutantProb m n = m / n * ∑ i ∈ range n, mutantProb m i / ((n - i : ℕ) + 1) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h0 : poissonProb m 0 * cloneSum 0 n = 0 := by
    rw [cloneSum_zero, ite_eq_right (by omega), mul_zero]
  have hext : ∀ i ∈ range n, mutantProb m i = ∑ j ∈ range n, poissonProb m j * cloneSum j i := by
    intro i hi
    refine sum_subset (range_subset_range.2 (by simp at hi; omega)) fun j _ hj => ?_
    rw [cloneSum_eq_zero (by simp at hj; omega), mul_zero]
  have key : n * mutantProb m n = m * ∑ i ∈ range n, mutantProb m i / ((n - i : ℕ) + 1) := by
    have hterm : ∀ j, (n : ℝ) * (poissonProb m (j + 1) * cloneSum (j + 1) n)
        = m * ∑ i ∈ range n, poissonProb m j * cloneSum j i / ((n - i : ℕ) + 1) := fun j => by
      rw [mul_left_comm, mul_cloneSum_succ j hn, ← mul_assoc, mul_comm (poissonProb m (j + 1)),
        succ_mul_poissonProb, mul_assoc, mul_sum]
      simp only [mul_div_assoc]
    rw [mutantProb, sum_range_succ', h0, add_zero, mul_sum, sum_congr rfl fun j _ => hterm j,
      ← mul_sum, sum_comm]
    exact congrArg _ (sum_congr rfl fun i hi => by rw [hext i hi, sum_div])
  rw [div_mul_eq_mul_div, eq_div_iff hn0, mul_comm, key]

theorem mutantProb_nonneg {m : ℝ} (hm : 0 ≤ m) (n : ℕ) : 0 ≤ mutantProb m n :=
  sum_nonneg fun j _ => mul_nonneg (by unfold poissonProb; positivity) (cloneSum_nonneg j n)

/-! ### The generating function -/

/-- If one clone has the generating function `g`, then `j` clones have `g^j` and the mutants
`e^{m (g - 1)}`. -/
private theorem hasSum_mutantProb_mul_pow_aux {m z g : ℝ} (hm : 0 ≤ m) (hz : 0 ≤ z)
    (hg : HasSum (fun k => cloneProb k * z ^ k) g) :
    HasSum (fun n => mutantProb m n * z ^ n) (exp (m * (g - 1))) := by
  have hterm : ∀ k, 0 ≤ cloneProb k * z ^ k := fun k =>
    mul_nonneg (cloneProb_nonneg k) (pow_nonneg hz k)
  have hj : ∀ j, HasSum (fun n => cloneSum j n * z ^ n) (g ^ j) := by
    intro j
    induction j with
    | zero =>
      refine (hasSum_ite_eq 0 (1 : ℝ)).congr_fun fun n => ?_
      rw [cloneSum_zero]
      split_ifs with h <;> simp [h]
    | succ j ih =>
      have h0 : ∀ n, 0 ≤ cloneSum j n * z ^ n := fun n =>
        mul_nonneg (cloneSum_nonneg j n) (pow_nonneg hz n)
      have h := hasSum_sum_range_mul_of_summable_norm
        (f := fun k => cloneProb k * z ^ k) (g := fun n => cloneSum j n * z ^ n)
        (by simpa only [Real.norm_of_nonneg (hterm _)] using hg.summable)
        (by simpa only [Real.norm_of_nonneg (h0 _)] using ih.summable)
      rw [hg.tsum_eq, ih.tsum_eq, ← pow_succ'] at h
      refine h.congr_fun fun n => ?_
      rw [cloneSum_succ, sum_mul]
      refine sum_congr rfl fun k hk => ?_
      have hk' : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
      rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' hk']
  set F : ℕ × ℕ → ℝ := fun p => poissonProb m p.1 * (cloneSum p.1 p.2 * z ^ p.2) with hF
  have hF0 : 0 ≤ F := fun p => mul_nonneg (by unfold poissonProb; positivity)
    (mul_nonneg (cloneSum_nonneg _ _) (pow_nonneg hz _))
  have hrow : ∀ j, HasSum (fun n => F (j, n)) (poissonProb m j * g ^ j) := fun j =>
    (hj j).mul_left _
  have hexp : HasSum (fun j => poissonProb m j * g ^ j) (exp (m * (g - 1))) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp (m * g)).mul_left (exp (-m))
    rw [← Real.exp_eq_exp_ℝ, ← exp_add, neg_add_eq_sub, ← mul_sub_one] at h
    refine h.congr_fun fun j => ?_
    rw [poissonProb, mul_pow]
    ring
  have hs : Summable F := (summable_prod_of_nonneg hF0).2
    ⟨fun j => (hrow j).summable, hexp.summable.congr fun j => (hrow j).tsum_eq.symm⟩
  have htot : HasSum F (exp (m * (g - 1))) := by
    have h := hs.hasSum.prod_fiberwise hrow
    rw [hexp.unique h]
    exact hs.hasSum
  have hcol : ∀ n, HasSum (fun j => F (j, n)) (mutantProb m n * z ^ n) := fun n => by
    have h : HasSum (fun j => F (j, n)) (∑ j ∈ range (n + 1), F (j, n)) :=
      hasSum_sum_of_ne_finset_zero fun j hj => by
        have : n < j := by simpa [Nat.lt_succ_iff] using hj
        simp only [hF, cloneSum_eq_zero this, zero_mul, mul_zero]
    have e : ∑ j ∈ range (n + 1), F (j, n) = mutantProb m n * z ^ n := by
      rw [mutantProb, sum_mul]
      exact sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
    rwa [e] at h
  exact ((Equiv.prodComm ℕ ℕ).hasSum_iff.2 htot).prod_fiberwise hcol

/-- `∑ z^k/(k (k + 1)) = 1 + (1 - z) log (1 - z)/z` for `0 < z < 1`. -/
private theorem hasSum_cloneProb_mul_pow {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasSum (fun k => cloneProb k * z ^ k) (1 + (1 - z) / z * log (1 - z)) := by
  have h := hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_pos hz0])
  have h' : HasSum (fun n : ℕ => z ^ (n + 1) / ((n : ℝ) + 1 + 1))
      ((-log (1 - z) - z) / z) := by
    have h1 := (hasSum_nat_add_iff' 1).2 h
    rw [sum_range_one, zero_add, pow_one, Nat.cast_zero, zero_add, div_one] at h1
    refine (h1.div_const z).congr_fun fun n => ?_
    have := hz0.ne'
    push_cast
    rw [pow_succ z (n + 1)]
    field_simp
  refine (hasSum_nat_add_iff' 1).1 ?_
  have e : 1 + (1 - z) / z * log (1 - z) - ∑ i ∈ range 1, cloneProb i * z ^ i
      = -log (1 - z) - (-log (1 - z) - z) / z := by
    have := hz0.ne'
    simp [cloneProb]
    field_simp
    ring
  rw [e]
  refine (h.sub h').congr_fun fun n => ?_
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
  rw [cloneProb]
  push_cast
  field_simp
  ring

/-- **The generating function** of the number of mutants is `(1 - z)^{m (1 - z)/z}`. -/
theorem hasSum_mutantProb_mul_pow {m z : ℝ} (hm : 0 ≤ m) (hz0 : 0 < z) (hz1 : z < 1) :
    HasSum (fun n => mutantProb m n * z ^ n) ((1 - z) ^ (m * (1 - z) / z)) := by
  have e : (1 - z) ^ (m * (1 - z) / z)
      = exp (m * (1 + (1 - z) / z * log (1 - z) - 1)) := by
    rw [rpow_def_of_pos (sub_pos.2 hz1)]
    congr 1
    ring
  rw [e]
  exact hasSum_mutantProb_mul_pow_aux hm hz0.le (hasSum_cloneProb_mul_pow hz0 hz1)

/-- The sizes `k ≥ 1` of a clone have the total probability `1`. -/
theorem hasSum_cloneProb : HasSum cloneProb 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg cloneProb_nonneg]
  have h : ∀ N : ℕ, ∑ k ∈ range (N + 1), cloneProb k = 1 - 1 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp [cloneProb]
    | succ N ih =>
      have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (N : ℝ) + 1 + 1 ≠ 0 := by positivity
      rw [sum_range_succ, ih, cloneProb]
      push_cast
      field_simp
      ring
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  simp only [h]
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1 : ℝ)

/-- The numbers `mutantProb m n` form a probability distribution. -/
theorem hasSum_mutantProb {m : ℝ} (hm : 0 ≤ m) : HasSum (mutantProb m) 1 := by
  have h := hasSum_mutantProb_mul_pow_aux (z := 1) (g := 1) hm zero_le_one
    (by simpa using hasSum_cloneProb)
  simpa using h

/-- **The mean number of mutants is infinite**: already the cultures with a single clone make the
series `∑ n p n` diverge. -/
theorem not_summable_mul_mutantProb {m : ℝ} (hm : 0 < m) :
    ¬ Summable fun n : ℕ => n * mutantProb m n := by
  intro h
  have hle : ∀ n : ℕ, poissonProb m 1 * (1 / ((n : ℝ) + 1 + 1))
      ≤ ((n + 1 : ℕ) : ℝ) * mutantProb m (n + 1) := by
    intro n
    have h1 : cloneSum 1 (n + 1) = cloneProb (n + 1) := by
      rw [cloneSum, pow_one, PowerSeries.coeff_mk]
    have h2 : poissonProb m 1 * cloneProb (n + 1) ≤ mutantProb m (n + 1) := by
      rw [← h1]
      exact single_le_sum (f := fun j => poissonProb m j * cloneSum j (n + 1))
        (fun j _ => mul_nonneg (by unfold poissonProb; positivity) (cloneSum_nonneg j _))
        (mem_range.2 (by omega))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
    have h3 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h4 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    rw [cloneProb]
    push_cast
    field_simp
  have hp : 0 < poissonProb m 1 := by
    unfold poissonProb
    positivity
  have hs : Summable fun n : ℕ => poissonProb m 1 * (1 / ((n : ℝ) + 1 + 1)) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg hp.le (by positivity)) hle
      ((summable_nat_add_iff 1).2 h)
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).1 ?_)
  refine ((summable_mul_left_iff hp.ne').1 hs).congr fun n => ?_
  push_cast
  ring_nf

end PhysicsMath.StatisticalMechanics.Evolution
