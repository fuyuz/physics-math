module

public import Mathlib.Analysis.SpecificLimits.Normed
public import PhysicsMath.Mathematics.TreeFunction
public import PhysicsMath.StatisticalMechanics.Nucleation.Gelation

/-!
# The explicit solution for the product kernel

`n_k = k^{k−2} t^{k−1} e^{−kt}/k!`, from monomers at `t = 0`.

## Physical assumptions
Those of `Gelation`. The formula solves the equations exactly for `0 ≤ t < 1`; at later times it is
only a family of densities, whose mass is computed here.

## Main definitions
- `productKernelDensity`

## Main results
- `isSmoluchowskiSolution_productKernel`, `hasBoundedThirdMoment_productKernel`: a solution for
  `0 ≤ t < 1` with a bounded third moment (the assumptions of `gelation`)
- `hasSum_productKernel_mass`, `productKernel_mass_lt_one`: the mass `∑ k n_k` is `1` for `t ≤ 1`
  and smaller for `t > 1`

## References
- J. B. McLeod, *On an infinite set of non-linear differential equations*, Q. J. Math. 13, 119
  (1962)
-/

@[expose] public section

open Finset Set Real PhysicsMath.Mathematics
open scoped Nat

namespace PhysicsMath.StatisticalMechanics.Nucleation

/-! ## The explicit solution -/

/-- `n_k(t) = k^{k−2} t^{k−1} e^{−kt}/k!`, and `0` for `k = 0`. -/
noncomputable def productKernelDensity (k : ℕ) (t : ℝ) : ℝ :=
  if k = 0 then 0 else (k : ℝ) ^ (k - 2) * t ^ (k - 1) * exp (-(k * t)) / k !

/-- Only monomers at the start. -/
theorem productKernelDensity_zero_time (k : ℕ) :
    productKernelDensity k 0 = if k = 1 then 1 else 0 := by
  match k with
  | 0 => simp [productKernelDensity]
  | 1 => simp [productKernelDensity]
  | k + 2 => simp [productKernelDensity]

/-- `k n_k(t) = a_k (t e^{−t})^k/t`, with the coefficients `a_k` of the tree function. -/
theorem mul_productKernelDensity {t : ℝ} (ht : t ≠ 0) (k : ℕ) :
    (k : ℝ) * productKernelDensity k t = treeCoeff k * (t * exp (-t)) ^ k / t := by
  match k with
  | 0 => simp [productKernelDensity, treeCoeff]
  | 1 =>
    simp [productKernelDensity, treeCoeff]
    field_simp
  | m + 2 =>
    have h0 : m + 2 ≠ 0 := by omega
    have e1 : m + 2 - 2 = m := by omega
    have e2 : m + 2 - 1 = m + 1 := by omega
    have e3 : exp (-t) ^ (m + 2) = exp (-((m + 2 : ℕ) * t)) := by
      rw [← exp_natCast_mul, mul_neg]
    rw [productKernelDensity, treeCoeff, ite_eq_right h0, ite_eq_right h0, e1, e2, mul_pow, e3,
      pow_succ t (m + 1), pow_succ ((m + 2 : ℕ) : ℝ) m]
    field_simp

private theorem mul_exp_neg_mem {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t * exp (-t) ∧ t * exp (-t) ≤ exp (-1) := by
  refine ⟨mul_nonneg ht (exp_pos _).le, ?_⟩
  rcases eq_or_ne t 1 with rfl | h
  · rw [one_mul]
  · exact (mul_exp_neg_lt_exp_neg_one h).le

/-- The mass of the explicit solution at any time `t > 0` is `T(t e^{−t})/t`. -/
theorem hasSum_mul_productKernelDensity {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ => (k : ℝ) * productKernelDensity k t)
      (treeFunction (t * exp (-t)) / t) := by
  obtain ⟨h0, h1⟩ := mul_exp_neg_mem ht.le
  exact ((summable_treeCoeff h0 h1).hasSum.div_const t).congr_fun
    fun k => mul_productKernelDensity ht.ne' k

/-- **The mass is `1` up to the time of gelation**. -/
theorem hasSum_productKernel_mass {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    HasSum (fun k : ℕ => (k : ℝ) * productKernelDensity k t) 1 := by
  rcases ht.eq_or_lt with rfl | ht0
  · have h := hasSum_single (f := fun k : ℕ => (k : ℝ) * productKernelDensity k 0) 1
      fun k hk => by rw [productKernelDensity_zero_time, ite_eq_right hk, mul_zero]
    simpa [productKernelDensity_zero_time] using h
  have h := hasSum_mul_productKernelDensity ht0
  rwa [treeFunction_mul_exp_neg ht ht1, div_self ht0.ne'] at h

/-- **After the time of gelation the mass of the finite clusters is smaller than `1`**. -/
theorem productKernel_mass_lt_one {t : ℝ} (ht : 1 < t) :
    ∑' k : ℕ, (k : ℝ) * productKernelDensity k t < 1 := by
  have ht0 := zero_lt_one.trans ht
  rw [(hasSum_mul_productKernelDensity ht0).tsum_eq, div_lt_one ht0]
  exact (treeFunction_mul_exp_neg_of_one_lt ht).trans ht

private theorem productKernelDensity_nonneg {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    0 ≤ productKernelDensity k t := by
  unfold productKernelDensity
  split_ifs
  · exact le_rfl
  · positivity

/-- **The explicit solution** of the equations with the kernel `i j`, for `0 ≤ t < 1`. -/
theorem isSmoluchowskiSolution_productKernel :
    IsSmoluchowskiSolution productKernel productKernelDensity (Ico 0 1) := by
  have hloss : ∀ k : ℕ, ∀ t ∈ Ico (0 : ℝ) 1,
      HasSum (fun j => productKernel k j * productKernelDensity j t) k := by
    intro k t ht
    have h := (hasSum_productKernel_mass ht.1 ht.2.le).mul_left (k : ℝ)
    rw [mul_one] at h
    exact h.congr_fun fun j => mul_assoc _ _ _
  refine ⟨fun t => ite_eq_left rfl, fun k t ht => (hloss k t ht).summable, fun k hk t ht => ?_⟩
  refine HasDerivAt.hasDerivWithinAt ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  -- the gain, by Abel's identity
  have hgain : ∑ p ∈ antidiagonal (m + 1), productKernel p.1 p.2 * productKernelDensity p.1 t
      * productKernelDensity p.2 t
        = (m * ((m + 1 : ℕ) : ℝ) ^ (m - 1) * t ^ (m - 1) * exp (-((m + 1 : ℕ) * t))
          / (m + 1)!) * 2 := by
    rw [Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => productKernel i j * productKernelDensity i t * productKernelDensity j t),
      sum_range_succ, sum_range_eq_add_Ico _ (by omega : 0 < m + 1), Nat.sub_self]
    have h0 : productKernelDensity 0 t = 0 := ite_eq_left rfl
    rw [h0, mul_zero, zero_mul, mul_zero, zero_add, add_zero]
    have hterm : ∀ i ∈ Finset.Ico 1 (m + 1),
        productKernel i (m + 1 - i) * productKernelDensity i t
            * productKernelDensity (m + 1 - i) t
          = t ^ (m - 1) * exp (-((m + 1 : ℕ) * t)) / (m + 1)!
            * (((m + 1).choose i : ℝ) * (i : ℝ) ^ (i - 1)
              * ((m + 1 - i : ℕ) : ℝ) ^ (m + 1 - i - 1)) := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      have hi0 : i ≠ 0 := by omega
      have hj0 : m + 1 - i ≠ 0 := by omega
      have epow : ∀ j : ℕ, j ≠ 0 → (j : ℝ) * (j : ℝ) ^ (j - 2) = (j : ℝ) ^ (j - 1) := by
        intro j hj
        rcases j with _ | _ | j
        · exact absurd rfl hj
        · simp
        · rw [← pow_succ']
          rfl
      have et : t ^ (i - 1) * t ^ (m + 1 - i - 1) = t ^ (m - 1) := by
        rw [← pow_add]
        congr 1
        omega
      have ee : exp (-((i : ℕ) * t)) * exp (-((m + 1 - i : ℕ) * t))
          = exp (-((m + 1 : ℕ) * t)) := by
        rw [← exp_add, Nat.cast_sub (by omega : i ≤ m + 1)]
        congr 1
        ring
      have hf : ((m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (m + 1).factorial_ne_zero
      have : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 i.factorial_ne_zero
      have : ((m + 1 - i)! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (m + 1 - i).factorial_ne_zero
      rw [productKernel, productKernelDensity, productKernelDensity, ite_eq_right hi0,
        ite_eq_right hj0, Nat.cast_choose ℝ (by omega : i ≤ m + 1), ← epow i hi0,
        ← epow _ hj0, ← et, ← ee]
      field_simp
    have habel := sum_choose_pow_mul_pow (m + 1)
    rw [sum_congr rfl hterm, ← mul_sum, habel, Nat.add_sub_cancel,
      show m + 1 - 2 = m - 1 by omega]
    ring
  rw [coagulationRate, hgain, (hloss (m + 1) t ht).tsum_eq, mul_div_cancel_right₀ _ two_ne_zero]
  have e : productKernelDensity (m + 1) = fun s =>
      ((m + 1 : ℕ) : ℝ) ^ (m + 1 - 2) * (s ^ m * exp (-((m + 1 : ℕ) * s))) / (m + 1)! := by
    funext s
    rw [productKernelDensity, ite_eq_right m.succ_ne_zero, Nat.add_sub_cancel, mul_assoc]
  rw [e]
  have hexp : HasDerivAt (fun s => exp (-((m + 1 : ℕ) * s)))
      (exp (-((m + 1 : ℕ) * t)) * -(((m + 1 : ℕ) : ℝ) * 1)) t :=
    (((hasDerivAt_id t).const_mul ((m + 1 : ℕ) : ℝ)).neg).exp
  refine ((((hasDerivAt_pow m t).mul hexp).const_mul _).div_const _).congr_deriv ?_
  simp only
  have hf : ((m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (m + 1).factorial_ne_zero
  rcases m with _ | j
  · simp
  have e1 : j + 1 + 1 - 2 = j := by omega
  rw [e1, Nat.add_sub_cancel, pow_succ t j]
  push_cast
  field_simp
  ring

/-- The explicit solution has a bounded third moment before the time of gelation. -/
theorem hasBoundedThirdMoment_productKernel :
    HasBoundedThirdMoment productKernelDensity 1 := by
  intro τ hτ
  rcases lt_or_ge τ 0 with hτ0 | hτ0
  · exact ⟨0, fun t ht => absurd (ht.1.trans ht.2) hτ0.not_ge⟩
  -- a majorant, from the series with `t = τ'` slightly larger
  set q := τ * exp (-τ) with hq
  have hq0 : 0 ≤ q := mul_nonneg hτ0 (exp_pos _).le
  have hq1 : q < exp (-1) := mul_exp_neg_lt_exp_neg_one hτ.ne
  set r := q / exp (-1) with hr
  have hr0 : 0 ≤ r := div_nonneg hq0 (exp_pos _).le
  have hr1 : r < 1 := (div_lt_one (exp_pos _)).2 hq1
  set b : ℕ → ℝ := fun k => exp 1 * ((k : ℝ) ^ 1 * r ^ (k - 1)) with hb
  have hbs : Summable b := by
    refine Summable.mul_left _ ?_
    have h := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (show ‖r‖ < 1 by rwa [norm_of_nonneg hr0]))
    have h' := h.add (summable_geometric_of_lt_one hr0 hr1)
    rw [← summable_nat_add_iff 1]
    refine h'.congr fun k => ?_
    rw [Nat.add_sub_cancel]
    push_cast
    ring
  have hle : ∀ t ∈ Icc 0 τ, ∀ k : ℕ, (k : ℝ) ^ 3 * |productKernelDensity k t| ≤ b k := by
    intro t ht k
    rw [abs_of_nonneg (productKernelDensity_nonneg ht.1 k)]
    rcases k with _ | m
    · simp [hb]
    have hk0 : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.2 m.succ_pos
    have hte : t * exp (-t) ≤ q := by
      have hmono : MonotoneOn (fun x => x * exp (-x)) (Icc 0 1) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) (by fun_prop)
          (f' := fun x => (1 - x) * exp (-x)) (fun x _ => ?_) fun x hx => ?_
        · refine (((hasDerivAt_id x).mul (hasDerivAt_neg x).exp).congr_deriv ?_).hasDerivWithinAt
          simp only [id_eq]
          ring
        · rw [interior_Icc] at hx
          exact mul_nonneg (sub_nonneg.2 hx.2.le) (exp_pos _).le
      exact hmono ⟨ht.1, ht.2.trans hτ.le⟩ ⟨hτ0, hτ.le⟩ ht.2
    -- `t^{k−1} e^{−kt} ≤ q^{k−1}`
    have h1 : t ^ m * exp (-((m + 1 : ℕ) * t)) ≤ q ^ m := by
      have e : t ^ m * exp (-((m + 1 : ℕ) * t)) = (t * exp (-t)) ^ m * exp (-t) := by
        rw [mul_pow, ← exp_natCast_mul, mul_assoc, ← exp_add]
        congr 2
        push_cast
        ring
      rw [e]
      refine (mul_le_of_le_one_right (pow_nonneg (mul_nonneg ht.1 (exp_pos _).le) _)
        (exp_le_one_iff.2 (neg_nonpos.2 ht.1))).trans ?_
      exact pow_le_pow_left₀ (mul_nonneg ht.1 (exp_pos _).le) hte m
    -- the coefficient, from Stirling's bound
    have h2 : treeCoeff (m + 1) ≤ exp 1 ^ (m + 1) / (m + 1 : ℕ) := by
      refine (treeCoeff_le m.succ_ne_zero).trans
        (div_le_div_of_nonneg_left (by positivity) hk0 (le_mul_of_one_le_right hk0.le ?_))
      rw [one_le_sqrt]
      have h1 : (1 : ℝ) ≤ (m + 1 : ℕ) := Nat.one_le_cast.2 m.succ_pos
      have := two_le_pi
      nlinarith
    have e : ((m + 1 : ℕ) : ℝ) ^ 3 * productKernelDensity (m + 1) t
        = (m + 1 : ℕ) ^ 2 * treeCoeff (m + 1) * (t ^ m * exp (-((m + 1 : ℕ) * t))) := by
      have epow : ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (m + 1 - 2)
          = ((m + 1 : ℕ) : ℝ) ^ m := by
        rcases m with _ | j
        · simp
        · rw [← pow_succ']
          rfl
      rw [productKernelDensity, treeCoeff, ite_eq_right m.succ_ne_zero,
        ite_eq_right m.succ_ne_zero, Nat.add_sub_cancel, ← epow]
      ring
    rw [e]
    have h3 := mul_le_mul (mul_le_mul_of_nonneg_left h2 (sq_nonneg ((m + 1 : ℕ) : ℝ))) h1
      (mul_nonneg (pow_nonneg ht.1 _) (exp_pos _).le) (by positivity)
    refine h3.trans_eq ?_
    have hqr : q = r * exp (-1) := by rw [hr, div_mul_cancel₀ _ (exp_pos _).ne']
    have he : exp 1 ^ (m + 1) * exp (-1) ^ m = exp 1 := by
      rw [pow_succ', mul_assoc, ← mul_pow, ← exp_add, add_neg_cancel, exp_zero, one_pow, mul_one]
    simp only [hb, Nat.add_sub_cancel, pow_one, hqr, mul_pow]
    have := hk0.ne'
    calc ((m + 1 : ℕ) : ℝ) ^ 2 * (exp 1 ^ (m + 1) / (m + 1 : ℕ)) * (r ^ m * exp (-1) ^ m)
        = (exp 1 ^ (m + 1) * exp (-1) ^ m) * (((m + 1 : ℕ) : ℝ) * r ^ m) := by
          field_simp
      _ = exp 1 * (((m + 1 : ℕ) : ℝ) * r ^ m) := by rw [he]
  refine ⟨∑' k, b k, fun t ht => ?_⟩
  have hs : Summable fun k : ℕ => (k : ℝ) ^ 3 * |productKernelDensity k t| :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (Nat.cast_nonneg k) 3)
      (abs_nonneg _)) (hle t ht) hbs
  exact ⟨hs, hs.tsum_le_tsum (hle t ht) hbs⟩

end PhysicsMath.StatisticalMechanics.Nucleation
