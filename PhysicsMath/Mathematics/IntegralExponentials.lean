module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The integral exponential functions `E₂` and `E₃`

`E_n(τ) = ∫₀¹ μ^{n-2} e^{-τ/μ} dμ` for `n ≥ 2` and `τ ≥ 0`. Pure analysis; no physical assumption
is used.

## Main definitions
- `integralExpE`

## Main results
- `integralExpE_three_le_two`, `integralExpE_two_le_two_mul_three`: `E₂/2 ≤ E₃ ≤ E₂`
- `abs_integralExpE_three_sub_le`: `E₃` is Lipschitz continuous, and Hölder continuous
- `hasDerivAt_integralExpE_three`: `E₃' = -E₂`
- `tendsto_integralExpE_atTop`
-/

@[expose] public section

open Real MeasureTheory Set Filter
open scoped Topology Interval

namespace PhysicsMath.Mathematics

/-- `E_n(τ) = ∫₀¹ μ^{n-2} e^{-τ/μ} dμ`, meant for `n ≥ 2` and `τ ≥ 0`. -/
noncomputable def integralExpE (n : ℕ) (τ : ℝ) : ℝ := ∫ μ in (0 : ℝ)..1, μ ^ (n - 2) * exp (-τ / μ)

theorem exp_neg_div_le_one {τ μ : ℝ} (hτ : 0 ≤ τ) (hμ : 0 ≤ μ) : exp (-τ / μ) ≤ 1 :=
  exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hτ) hμ)

theorem intervalIntegrable_pow_mul_exp_neg_div (k : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    IntervalIntegrable (fun μ => μ ^ k * exp (-τ / μ)) volume 0 1 := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
    (by fun_prop : Measurable fun μ : ℝ => μ ^ k * exp (-τ / μ)).aestronglyMeasurable ?_
  rw [uIoc_of_le zero_le_one]
  refine (ae_restrict_mem measurableSet_Ioc).mono fun μ hμ => ?_
  dsimp only
  rw [norm_mul, norm_pow, Real.norm_of_nonneg hμ.1.le, Real.norm_of_nonneg (exp_pos _).le]
  exact (mul_le_of_le_one_left (exp_pos _).le (pow_le_one₀ hμ.1.le hμ.2)).trans
    (exp_neg_div_le_one hτ hμ.1.le)

theorem integralExpE_nonneg (n : ℕ) (τ : ℝ) : 0 ≤ integralExpE n τ :=
  intervalIntegral.integral_nonneg zero_le_one fun _ hμ =>
    mul_nonneg (pow_nonneg hμ.1 _) (exp_pos _).le

theorem integralExpE_two_le_one {τ : ℝ} (hτ : 0 ≤ τ) : integralExpE 2 τ ≤ 1 := by
  have h := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_pow_mul_exp_neg_div (2 - 2) hτ)
    (intervalIntegrable_const (c := (1 : ℝ))) fun μ hμ => by
      simpa using exp_neg_div_le_one hτ hμ.1
  simpa [integralExpE] using h

theorem integralExpE_three_le_two {τ : ℝ} (hτ : 0 ≤ τ) : integralExpE 3 τ ≤ integralExpE 2 τ :=
  intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_pow_mul_exp_neg_div _ hτ)
    (intervalIntegrable_pow_mul_exp_neg_div _ hτ) fun μ hμ =>
      mul_le_mul_of_nonneg_right (by simpa using hμ.2) (exp_pos _).le

/-- `E₂ ≤ 2 E₃`, because `e^{-τ/μ}` increases with `μ` (Chebyshev's inequality). -/
theorem integralExpE_two_le_two_mul_three {τ : ℝ} (hτ : 0 ≤ τ) :
    integralExpE 2 τ ≤ 2 * integralExpE 3 τ := by
  have h2 : IntervalIntegrable (fun μ => exp (-τ / μ)) volume 0 1 := by
    simpa using intervalIntegrable_pow_mul_exp_neg_div 0 hτ
  have h3 : IntervalIntegrable (fun μ => μ * exp (-τ / μ)) volume 0 1 := by
    simpa using intervalIntegrable_pow_mul_exp_neg_div 1 hτ
  set c := exp (-τ / (1 / 2)) with hc
  have hmono : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Ioc (0 : ℝ) 1, x ≤ y → exp (-τ / x) ≤ exp (-τ / y) := by
    intro x hx y hy hxy
    rw [exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hτ hx.1 hxy
  have hpos : 0 ≤ ∫ μ in (0 : ℝ)..1, (μ - 1 / 2) * (exp (-τ / μ) - c) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_nonneg measurableSet_Ioc fun μ hμ => ?_
    have half : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := by norm_num
    rcases le_total μ (1 / 2) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
        (sub_nonpos.2 (hmono _ hμ _ half h))
    · exact mul_nonneg (by linarith) (sub_nonneg.2 (hmono _ half _ hμ h))
  have e : ∫ μ in (0 : ℝ)..1, (μ - 1 / 2) * (exp (-τ / μ) - c)
      = integralExpE 3 τ - integralExpE 2 τ / 2 := by
    have i1 : IntervalIntegrable (fun μ => c * (μ - 1 / 2)) volume 0 1 :=
      (by fun_prop : Continuous fun μ : ℝ => c * (μ - 1 / 2)).intervalIntegrable _ _
    have e1 : ∫ μ in (0 : ℝ)..1, c * (μ - 1 / 2) = 0 := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        intervalIntegral.intervalIntegrable_id intervalIntegrable_const, integral_id,
        intervalIntegral.integral_const]
      norm_num
    have e2 : ∀ μ : ℝ, (μ - 1 / 2) * (exp (-τ / μ) - c)
        = μ * exp (-τ / μ) - 1 / 2 * exp (-τ / μ) - c * (μ - 1 / 2) := fun μ => by ring
    simp only [e2]
    rw [intervalIntegral.integral_sub (h3.sub (h2.const_mul _)) i1,
      intervalIntegral.integral_sub h3 (h2.const_mul _), intervalIntegral.integral_const_mul, e1]
    simp only [integralExpE, Nat.reduceSub, pow_zero, one_mul, pow_one]
    ring
  linarith

theorem abs_integralExpE_three_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |integralExpE 3 x - integralExpE 3 y| ≤ |x - y| := by
  have hexp : ∀ a b : ℝ, b ≤ a → a ≤ 0 → exp a - exp b ≤ a - b := fun a b _ ha => by
    have h1 := add_one_le_exp (b - a)
    have h2 : exp a * exp (b - a) = exp b := by rw [← exp_add, add_sub_cancel]
    have h3 : exp a ≤ 1 := exp_le_one_iff.2 ha
    nlinarith [exp_pos a]
  have habs : ∀ a b : ℝ, a ≤ 0 → b ≤ 0 → |exp a - exp b| ≤ |a - b| := fun a b ha hb => by
    rcases le_total b a with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 (exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
      exact hexp a b h ha
    · rw [abs_sub_comm, abs_sub_comm a, abs_of_nonneg (sub_nonneg.2 (exp_le_exp.2 h)),
        abs_of_nonneg (sub_nonneg.2 h)]
      exact hexp b a h hb
  rw [integralExpE, integralExpE, ← intervalIntegral.integral_sub
    (intervalIntegrable_pow_mul_exp_neg_div _ hx) (intervalIntegrable_pow_mul_exp_neg_div _ hy)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := |x - y|) (f := fun μ => μ ^ (3 - 2) * exp (-x / μ) - μ ^ (3 - 2) * exp (-y / μ))
    fun μ hμ => by
      rw [uIoc_of_le zero_le_one] at hμ
      have hμ0 := hμ.1
      have h1 := habs (-x / μ) (-y / μ)
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hx) hμ0.le)
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hy) hμ0.le)
      rw [← sub_div, abs_div, abs_of_pos hμ0, neg_sub_neg, abs_sub_comm y] at h1
      rw [show (3 - 2 : ℕ) = 1 from rfl, pow_one, ← mul_sub, norm_mul,
        Real.norm_of_nonneg hμ0.le, Real.norm_eq_abs]
      calc μ * |exp (-x / μ) - exp (-y / μ)| ≤ μ * (|x - y| / μ) :=
            mul_le_mul_of_nonneg_left h1 hμ0.le
        _ = |x - y| := mul_div_cancel₀ _ hμ0.ne'
  simpa using h

theorem abs_integralExpE_three_sub_le_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |integralExpE 3 x - integralExpE 3 y| ≤ √|x - y| := by
  rcases le_total |x - y| 1 with h | h
  · refine (abs_integralExpE_three_sub_le hx hy).trans (le_sqrt_of_sq_le ?_)
    rw [sq]
    exact mul_le_of_le_one_left (abs_nonneg _) h
  · have h1 : 1 ≤ √|x - y| := by
      rw [le_sqrt zero_le_one (abs_nonneg _), one_pow]
      exact h
    have bound : ∀ t : ℝ, 0 ≤ t → 0 ≤ integralExpE 3 t ∧ integralExpE 3 t ≤ 1 := fun t ht =>
      ⟨integralExpE_nonneg _ _, (integralExpE_three_le_two ht).trans (integralExpE_two_le_one ht)⟩
    refine le_trans (abs_sub_le_iff.2 ⟨?_, ?_⟩) h1 <;>
      linarith [(bound x hx).1, (bound x hx).2, (bound y hy).1, (bound y hy).2]

/-- `E₃' = -E₂`. -/
theorem hasDerivAt_integralExpE_three {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (integralExpE 3) (-integralExpE 2 τ) τ := by
  have hm : ∀ t : ℝ, AEStronglyMeasurable (fun μ : ℝ => μ * exp (-t / μ))
      (volume.restrict (Ι 0 1)) := fun t =>
    (by fun_prop : Measurable fun μ : ℝ => μ * exp (-t / μ)).aestronglyMeasurable
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 1) (x₀ := τ) (s := Ioi 0)
    (F := fun t μ => μ * exp (-t / μ)) (F' := fun t μ => -exp (-t / μ)) (bound := fun _ => 1)
    (Ioi_mem_nhds hτ) (Eventually.of_forall hm)
    (by simpa using intervalIntegrable_pow_mul_exp_neg_div 1 hτ.le)
    (by fun_prop : Measurable fun μ : ℝ => -exp (-τ / μ)).aestronglyMeasurable
    (ae_of_all _ fun μ hμ t (ht : 0 < t) => by
      rw [uIoc_of_le zero_le_one] at hμ
      rw [norm_neg, Real.norm_of_nonneg (exp_pos _).le]
      exact exp_neg_div_le_one ht.le hμ.1.le)
    intervalIntegrable_const
    (ae_of_all _ fun μ hμ t _ => by
      rw [uIoc_of_le zero_le_one] at hμ
      refine (((hasDerivAt_neg t).div_const μ).exp.const_mul μ).congr_deriv ?_
      have := hμ.1.ne'
      field_simp)
  have e3 : integralExpE 3 = fun t => ∫ μ in (0 : ℝ)..1, μ * exp (-t / μ) := by
    funext t
    simp [integralExpE]
  have e2 : integralExpE 2 τ = ∫ μ in (0 : ℝ)..1, exp (-τ / μ) := by simp [integralExpE]
  rw [e3, e2, ← intervalIntegral.integral_neg]
  exact key.2

theorem tendsto_integralExpE_atTop (n : ℕ) : Tendsto (integralExpE n) atTop (𝓝 0) := by
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := (0 : ℝ)) (b := 1) (l := atTop) (f := fun _ => (0 : ℝ))
    (F := fun τ μ => μ ^ (n - 2) * exp (-τ / μ)) (fun _ => 1)
    (Eventually.of_forall fun τ =>
      (by fun_prop : Measurable fun μ : ℝ => μ ^ (n - 2) * exp (-τ / μ)).aestronglyMeasurable)
    ((eventually_ge_atTop 0).mono fun τ hτ => ae_of_all _ fun μ hμ => by
      rw [uIoc_of_le zero_le_one] at hμ
      rw [norm_mul, norm_pow, Real.norm_of_nonneg hμ.1.le, Real.norm_of_nonneg (exp_pos _).le]
      exact (mul_le_of_le_one_left (exp_pos _).le (pow_le_one₀ hμ.1.le hμ.2)).trans
        (exp_neg_div_le_one hτ hμ.1.le))
    intervalIntegrable_const
    (ae_of_all _ fun μ hμ => by
      rw [uIoc_of_le zero_le_one] at hμ
      have h1 : Tendsto (fun τ : ℝ => -τ / μ) atTop atBot :=
        tendsto_neg_atTop_atBot.atBot_div_const hμ.1
      simpa using (tendsto_exp_atBot.comp h1).const_mul (μ ^ (n - 2)))
  rw [show integralExpE n = fun τ => ∫ μ in (0 : ℝ)..1, μ ^ (n - 2) * exp (-τ / μ) from rfl]
  simpa using h

end PhysicsMath.Mathematics
