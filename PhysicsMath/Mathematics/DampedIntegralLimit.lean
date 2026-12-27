module

public import PhysicsMath.Mathematics.DampedIntegralEquation

/-!
# Fast damping

The solution `v = g - κ ∫ v` of the damped integral equation tends to `0` uniformly on bounded time
intervals as `κ → ∞`, for every continuous `g` with `g 0 = 0`: strong damping forgets the past. Pure
analysis; no physical assumption is used.

## Main results
- `exists_abs_dampedSolution_le`: the limit
-/

@[expose] public section

open Real Set intervalIntegral

namespace PhysicsMath.Mathematics

/-- **Fast damping**: `dampedSolution κ g → 0` as `κ → ∞`, uniformly on `[0, T]`, if `g 0 = 0`. -/
theorem exists_abs_dampedSolution_le {g : ℝ → ℝ} (hg : Continuous g) (hg0 : g 0 = 0) (T : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ κ₀, 0 < κ₀ ∧ ∀ κ, κ₀ ≤ κ → ∀ t ∈ Icc 0 T, |dampedSolution κ g t| ≤ ε := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hg.continuousOn
  have huc := (isCompact_Icc (a := (0 : ℝ)) (b := T)).uniformContinuousOn_of_continuous
    hg.continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 4) (by positivity)
  set M' := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  set κ₀ := 8 * M' / (δ * ε) + 1 with hκ₀
  refine ⟨κ₀, by positivity, fun κ hκ t ht => ?_⟩
  have hκ0 : 0 < κ := lt_of_lt_of_le (by positivity) hκ
  have hbound : ∀ s ∈ Icc 0 T, |g s| ≤ M' := fun s hs => (hM s hs).trans (le_max_left _ _)
  -- the oscillation of `g` grows at most linearly beyond the scale `ε/2`
  have hosc : ∀ s ∈ Icc 0 t, |g t - g s| ≤ ε / 4 + 2 * M' / δ * (t - s) := by
    intro s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have h0 : 0 ≤ t - s := sub_nonneg.2 hs.2
    rcases lt_or_ge (t - s) δ with hlt | hge
    · have h1 := (h t ht s hsT (by rwa [Real.dist_eq, abs_of_nonneg h0])).le
      rw [Real.dist_eq] at h1
      exact h1.trans (le_add_of_nonneg_right (by positivity))
    · have h1 : |g t - g s| ≤ 2 * M' := by
        refine (abs_sub _ _).trans ?_
        linarith [hbound t ht, hbound s hsT]
      have h2 : 2 * M' ≤ 2 * M' / δ * (t - s) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        exact mul_le_mul_of_nonneg_left hge (by positivity)
      linarith
  have ht0 : 0 ≤ t := ht.1
  -- the two integrals
  have hderiv : ∀ s, HasDerivAt (fun s => exp (-κ * (t - s))) (κ * exp (-κ * (t - s))) s := by
    intro s
    have := (((hasDerivAt_id s).const_sub t).const_mul (-κ)).exp
    refine this.congr_deriv ?_
    simp only [id]
    ring
  have i1 : ∫ s in 0..t, κ * exp (-κ * (t - s)) = 1 - exp (-κ * t) := by
    rw [integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  rw [intervalIntegral.integral_const_mul] at i1
  have i2 : ∫ s in 0..t, κ * exp (-κ * (t - s)) * (t - s) ≤ 1 / κ := by
    have hd : ∀ s, HasDerivAt (fun s => exp (-κ * (t - s)) * (t - s + 1 / κ))
        (κ * exp (-κ * (t - s)) * (t - s)) s := by
      intro s
      have h2 := ((hasDerivAt_id s).const_sub t).add_const (1 / κ)
      refine ((hderiv s).mul h2).congr_deriv ?_
      simp only [id]
      field_simp
      ring
    rw [integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [sub_self, mul_zero, exp_zero, zero_add, one_mul, sub_zero]
    have : 0 ≤ exp (-κ * t) * (t + 1 / κ) := by positivity
    linarith
  have heq : dampedSolution κ g t
      = exp (-κ * t) * g t + ∫ s in 0..t, κ * exp (-κ * (t - s)) * (g t - g s) := by
    have h1 : ∀ s, κ * exp (-κ * (t - s)) * (g t - g s)
        = κ * exp (-κ * (t - s)) * g t - κ * (exp (-κ * (t - s)) * g s) := fun s => by ring
    simp only [h1]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_mul_const]
    simp only [mul_assoc, intervalIntegral.integral_const_mul]
    rw [dampedSolution, expConvolution]
    linear_combination -(g t) * i1
  have hfirst : |exp (-κ * t) * g t| ≤ ε / 4 + 2 * M' / δ * (1 / κ) := by
    have h1 := hosc 0 ⟨le_rfl, ht0⟩
    rw [hg0, sub_zero, sub_zero] at h1
    rw [abs_mul, abs_of_pos (exp_pos _)]
    have he1 : exp (-κ * t) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
    have he2 : exp (-κ * t) * t ≤ 1 / κ := by
      have h2 : κ * t ≤ exp (κ * t) := by linarith [add_one_le_exp (κ * t)]
      rw [neg_mul, exp_neg, le_div_iff₀ hκ0, mul_assoc, inv_mul_le_iff₀ (exp_pos _), mul_one,
        mul_comm]
      exact h2
    refine (mul_le_mul_of_nonneg_left h1 (exp_pos _).le).trans ?_
    have h3 := mul_le_of_le_one_left (by positivity : 0 ≤ ε / 4) he1
    have h4 := mul_le_mul_of_nonneg_left he2 (by positivity : 0 ≤ 2 * M' / δ)
    linear_combination h3 + h4
  have hsecond : |∫ s in 0..t, κ * exp (-κ * (t - s)) * (g t - g s)|
      ≤ ε / 4 + 2 * M' / δ * (1 / κ) := by
    have hle : ‖∫ s in 0..t, κ * exp (-κ * (t - s)) * (g t - g s)‖
        ≤ ∫ s in 0..t, (ε / 4 * (κ * exp (-κ * (t - s)))
          + 2 * M' / δ * (κ * exp (-κ * (t - s)) * (t - s))) := by
      refine norm_integral_le_of_norm_le ht0 (MeasureTheory.ae_of_all _ fun s hs => ?_)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      have h1 := hosc s ⟨hs.1.le, hs.2⟩
      have h0 : 0 ≤ κ * exp (-κ * (t - s)) := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
      refine (mul_le_mul_of_nonneg_left h1 h0).trans_eq ?_
      ring
    rw [Real.norm_eq_abs, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul (ε / 4), intervalIntegral.integral_const_mul (2 * M' / δ),
      intervalIntegral.integral_const_mul κ, i1] at hle
    refine hle.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left i2 (by positivity)))
    exact mul_le_of_le_one_right (by positivity) (by linarith [exp_pos (-κ * t)])
  have hsmall : 2 * M' / δ * (1 / κ) * 2 ≤ ε / 2 := by
    have h1 : 8 * M' / (δ * ε) ≤ κ := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    rw [div_mul_div_comm, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  rw [heq]
  refine (abs_add_le _ _).trans ((add_le_add hfirst hsecond).trans ?_)
  linarith

end PhysicsMath.Mathematics
