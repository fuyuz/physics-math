module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import PhysicsMath.Mathematics.PiSeries

/-!
# The sum of a Gaussian over a lattice

`θ(t) = ∑_{n ∈ ℤ} exp (-t n²)` and its powers, the sums over `ℤ^d`.

## Main results
- `hasSum_latticeGaussian`: `∑_{k ∈ ℤ^d} exp (-t |k|²) = θ(t)^d`
- `latticeTheta_eq_poisson`: `θ(t) = √(π/t) θ(π²/t)`
- `tendsto_sqrt_mul_latticeTheta`: `√(t/π) θ(t) → 1` as `t → 0`
- `exists_latticeTheta_pow_sub_one_le`: `θ(t)^d - 1 ≤ C t^{-d/2}` for all `t > 0`
-/

@[expose] public section

open Real Filter
open scoped Topology Nat

namespace PhysicsMath.Mathematics

/-- The sum `θ(t) = ∑_{n ∈ ℤ} exp (-t n²)`. It diverges, and the value is zero, for `t ≤ 0`. -/
noncomputable def latticeTheta (t : ℝ) : ℝ :=
  ∑' n : ℤ, exp (-t * (n : ℝ) ^ 2)

variable {s t : ℝ}

/-- The series for `θ` converges for `t > 0`. -/
theorem summable_latticeTheta (ht : 0 < t) : Summable fun n : ℤ => exp (-t * (n : ℝ) ^ 2) := by
  have h : Summable fun n : ℕ => exp (-t * (n : ℝ) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) (fun n => exp_le_exp.mpr ?_)
      (summable_exp_nat_mul_iff.mpr (neg_neg_of_pos ht))
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
    nlinarith
  refine Summable.of_nat_of_neg (h.congr fun n => ?_) (h.congr fun n => ?_)
  · rw [Int.cast_natCast]
  · rw [Int.cast_neg, Int.cast_natCast, neg_sq]

/-- The term `n = 0` gives `θ ≥ 1`. -/
theorem one_le_latticeTheta (ht : 0 < t) : 1 ≤ latticeTheta t := by
  have h := (summable_latticeTheta ht).le_tsum 0 fun _ _ => (exp_pos _).le
  rwa [Int.cast_zero, zero_pow two_ne_zero, mul_zero, exp_zero] at h

/-- `θ` does not increase. -/
theorem latticeTheta_le_of_le (hs : 0 < s) (hst : s ≤ t) : latticeTheta t ≤ latticeTheta s :=
  Summable.tsum_le_tsum (fun _ => exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hst) (sq_nonneg _)))
    (summable_latticeTheta (hs.trans_le hst)) (summable_latticeTheta hs)

/-- **The sum of a Gaussian over `ℤ^d`** is the `d`-th power of the sum over `ℤ`. -/
theorem hasSum_latticeGaussian (d : ℕ) (ht : 0 < t) :
    HasSum (fun k : Fin d → ℤ => exp (-t * ∑ i, (k i : ℝ) ^ 2)) (latticeTheta t ^ d) := by
  have h := hasSum_pi_prod (κ := Fin d) (f := fun _ (n : ℤ) => exp (-t * (n : ℝ) ^ 2))
    (fun _ => summable_latticeTheta ht) (fun _ _ => (exp_pos _).le)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  refine h.congr_fun fun k => ?_
  rw [Finset.mul_sum, exp_sum]

/-- **Poisson's summation formula** for `θ`: `θ(t) = √(π/t) θ(π²/t)`. -/
theorem latticeTheta_eq_poisson (ht : 0 < t) :
    latticeTheta t = √(π / t) * latticeTheta (π ^ 2 / t) := by
  have h := Real.tsum_exp_neg_mul_int_sq (a := t / π) (div_pos ht pi_pos)
  have h1 : ∀ n : ℤ, -π * (t / π) * (n : ℝ) ^ 2 = -t * (n : ℝ) ^ 2 := fun n => by
    have := pi_ne_zero
    field_simp
  have h2 : ∀ n : ℤ, -π / (t / π) * (n : ℝ) ^ 2 = -(π ^ 2 / t) * (n : ℝ) ^ 2 := fun n => by
    have := pi_ne_zero
    have := ht.ne'
    field_simp
  have h3 : 1 / (t / π) ^ (1 / 2 : ℝ) = √(π / t) := by
    rw [← sqrt_eq_rpow, one_div, ← sqrt_inv, inv_div]
  simp only [h1, h2, h3] at h
  exact h

/-- **Small `t`**: `√(t/π) θ(t) → 1`, the sum approaches the Gaussian integral. -/
theorem tendsto_sqrt_mul_latticeTheta :
    Tendsto (fun t => √(t / π) * latticeTheta t) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => latticeTheta (π ^ 2 / t)) (𝓝[>] 0)
      (𝓝 (∑' n : ℤ, if n = 0 then (1 : ℝ) else 0)) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun n : ℤ => exp (-π ^ 2 * (n : ℝ) ^ 2))
      (summable_latticeTheta (pow_pos pi_pos 2)) (fun n => ?_) ?_
    · split_ifs with hn
      · simp [hn]
      · have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by
          have : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
          positivity
        refine tendsto_exp_atBot.comp (Tendsto.atBot_mul_const hn2 ?_)
        refine tendsto_neg_atTop_atBot.comp ?_
        exact (tendsto_inv_nhdsGT_zero.const_mul_atTop (pow_pos pi_pos 2)).congr
          fun t => (div_eq_mul_inv _ _).symm
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht n
      rw [norm_of_nonneg (exp_pos _).le]
      refine exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ?_) (sq_nonneg _))
      exact (le_div_iff₀ ht.1).mpr (mul_le_of_le_one_right (sq_nonneg _) ht.2.le)
  rw [tsum_ite_eq] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [latticeTheta_eq_poisson ht, ← mul_assoc, ← sqrt_mul (div_pos ht pi_pos).le,
    div_mul_div_cancel₀ pi_ne_zero, div_self ht.ne', sqrt_one, one_mul]

/-- For `t ≥ 1` the terms with `n ≠ 0` decay exponentially. -/
private theorem latticeTheta_sub_one_le (ht : 1 ≤ t) :
    latticeTheta t - 1 ≤ exp (-(t - 1)) * (latticeTheta 1 - 1) := by
  have h : ∀ u : ℝ, 0 < u → HasSum (fun n : ℤ => exp (-u * (n : ℝ) ^ 2) - if n = 0 then 1 else 0)
      (latticeTheta u - 1) := fun u hu =>
    (summable_latticeTheta hu).hasSum.sub (hasSum_ite_eq 0 1)
  refine hasSum_le (fun n => ?_) (h t (zero_lt_one.trans_le ht))
    ((h 1 one_pos).mul_left (exp (-(t - 1))))
  split_ifs with hn
  · simp [hn]
  · rw [sub_zero, sub_zero, ← exp_add]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast (sq_pos_of_ne_zero hn : (0 : ℤ) < n ^ 2)
    refine exp_le_exp.mpr ?_
    nlinarith

/-- **A bound for all `t > 0`**: `θ(t)^d - 1 ≤ C/√t^d`. -/
theorem exists_latticeTheta_pow_sub_one_le (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 < t → latticeTheta t ^ d - 1 ≤ C / √t ^ d := by
  have h1 : 1 ≤ latticeTheta 1 := one_le_latticeTheta one_pos
  have h0 : 0 ≤ latticeTheta 1 - 1 := sub_nonneg.mpr h1
  have hpi : 0 < π ^ 2 := pow_pos pi_pos 2
  have h2 : 0 ≤ latticeTheta (π ^ 2) := zero_le_one.trans (one_le_latticeTheta hpi)
  set A : ℝ := (√π * latticeTheta (π ^ 2)) ^ d
  set B : ℝ := d * latticeTheta 1 ^ d * (latticeTheta 1 - 1) * exp 1 * d ! with hB
  have hA : 0 ≤ A := pow_nonneg (mul_nonneg (sqrt_nonneg _) h2) d
  have hB0 : 0 ≤ B := by positivity
  refine ⟨A + B, add_nonneg hA hB0, fun t ht => ?_⟩
  have hs : 0 < √t ^ d := pow_pos (sqrt_pos.mpr ht) d
  rw [le_div_iff₀ hs]
  have hθ : 1 ≤ latticeTheta t := one_le_latticeTheta ht
  rcases le_total t 1 with h | h
  · have hle : √t * latticeTheta t ≤ √π * latticeTheta (π ^ 2) := by
      have hc : √t * √(π / t) = √π := by
        rw [← sqrt_mul ht.le, mul_div_cancel₀ _ ht.ne']
      rw [latticeTheta_eq_poisson ht, ← mul_assoc, hc]
      refine mul_le_mul_of_nonneg_left (latticeTheta_le_of_le hpi ?_) (sqrt_nonneg _)
      exact (le_div_iff₀ ht).mpr (mul_le_of_le_one_right hpi.le h)
    have h3 := pow_le_pow_left₀
      (mul_nonneg (sqrt_nonneg _) (zero_le_one.trans hθ)) hle d
    rw [mul_pow] at h3
    linarith [mul_comm (latticeTheta t ^ d) (√t ^ d)]
  · have hθ1 : latticeTheta t ≤ latticeTheta 1 := latticeTheta_le_of_le one_pos h
    have h3 : latticeTheta t ^ d - 1 ≤ d * latticeTheta 1 ^ d * (latticeTheta t - 1) := by
      rw [← geom_sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hθ)
      refine (Finset.sum_le_card_nsmul _ _ (latticeTheta 1 ^ d) fun i hi => ?_).trans_eq
        (by rw [Finset.card_range, nsmul_eq_mul])
      exact (pow_le_pow_left₀ (zero_le_one.trans hθ) hθ1 i).trans
        (pow_le_pow_right₀ h1 (Finset.mem_range.mp hi).le)
    have h4 : √t ^ d ≤ d ! * exp t := by
      have hst : √t ≤ t := (sqrt_le_left ht.le).mpr (by nlinarith)
      have h5 := pow_div_factorial_le_exp t ht.le d
      rw [div_le_iff₀ (by positivity), mul_comm] at h5
      exact (pow_le_pow_left₀ (sqrt_nonneg _) hst d).trans h5
    have h6 : exp (-(t - 1)) * exp t = exp 1 := by
      rw [← exp_add]
      congr 1
      ring
    have h7 : latticeTheta t ^ d - 1
        ≤ d * latticeTheta 1 ^ d * (exp (-(t - 1)) * (latticeTheta 1 - 1)) :=
      h3.trans (mul_le_mul_of_nonneg_left (latticeTheta_sub_one_le h) (by positivity))
    have h8 := mul_le_mul h7 h4 hs.le (by positivity)
    refine h8.trans (le_add_of_nonneg_of_le hA (le_of_eq ?_))
    rw [hB, ← h6]
    ring

end PhysicsMath.Mathematics
