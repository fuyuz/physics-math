module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The growth of a function whose derivative has a limit

If `f' → L` at infinity, then `f(t)/t → L`. Pure analysis; no physical assumption is used.

## Main results
- `abs_le_of_abs_deriv_le_exp`, `tendsto_mul_zero_of_le_linear_of_le_exp`
- `tendsto_div_atTop_of_tendsto_deriv`
-/

@[expose] public section

open Real Filter Set
open scoped Topology

namespace PhysicsMath.Mathematics

/-- If the derivative of `f` tends to `L`, then `f t / t` tends to `L`. -/
theorem tendsto_div_atTop_of_tendsto_deriv {f f' : ℝ → ℝ} {L : ℝ}
    (hf : ∀ᶠ t in atTop, HasDerivAt f (f' t) t) (hL : Tendsto f' atTop (𝓝 L)) :
    Tendsto (fun t => f t / t) atTop (𝓝 L) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  have h1 := Metric.tendsto_nhds.1 hL (ε / 2) (half_pos hε)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hf.and h1)
  set T := max T₀ 0 with hTdef
  have T0 : 0 ≤ T := le_max_right _ _
  have hT : ∀ s, T ≤ s → HasDerivAt f (f' s) s ∧ dist (f' s) L < ε / 2 := fun s hs =>
    hT₀ s ((le_max_left _ _).trans hs)
  set C := |f T - L * T| with hC
  refine ⟨max (max T 1) (2 * C / ε + 1), fun t ht => ?_⟩
  have htT : T ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have ht0 : 0 < t := one_pos.trans_le ((le_max_right _ _).trans ((le_max_left _ _).trans ht))
  have htC : 2 * C / ε + 1 ≤ t := (le_max_right _ _).trans ht
  have key : ‖(f t - L * t) - (f T - L * T)‖ ≤ ε / 2 * ‖t - T‖ := by
    refine (convex_Ici T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => f s - L * s) (f' := fun s => f' s - L) (fun s hs => ?_) (fun s hs => ?_)
      self_mem_Ici htT
    · exact (((hT s hs).1.sub ((hasDerivAt_id' s).const_mul L)).congr_deriv
        (by rw [mul_one])).hasDerivWithinAt
    · rw [← dist_eq_norm]
      exact (hT s hs).2.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 htT)] at key
  have h2 : |f t - L * t| ≤ C + ε / 2 * (t - T) := by
    have := abs_sub_abs_le_abs_sub (f t - L * t) (f T - L * T)
    linarith
  -- the error grows at most like `ε t / 2`
  have hCt : 2 * C < t * ε := (div_lt_iff₀ hε).1 (by linarith)
  have h3 : |f t - L * t| < ε * t := by
    linarith [mul_nonneg (half_pos hε).le T0]
  rw [Real.dist_eq, div_sub' ht0.ne', abs_div, abs_of_pos ht0, div_lt_iff₀ ht0, mul_comm t]
  exact h3

/-- A function whose derivative decays like `c e^{-lt}` stays bounded. -/
theorem abs_le_of_abs_deriv_le_exp {F σ : ℝ → ℝ} {c l : ℝ} (hl : 0 < l) (hc : 0 ≤ c)
    (hF : ∀ t, 0 ≤ t → HasDerivAt F (σ t) t) (hσ : ∀ t, 0 ≤ t → |σ t| ≤ c * exp (-l * t))
    {t : ℝ} (ht : 0 ≤ t) : |F t| ≤ |F 0| + c / l := by
  set B : ℝ → ℝ := fun t => |F 0| + c / l * (1 - exp (-l * t)) with hB
  have dB : ∀ x, HasDerivAt B (c * exp (-l * x)) x := by
    intro x
    refine ((((hasDerivAt_id' x).const_mul (-l)).exp.const_sub 1).const_mul
      (c / l) |>.const_add |F 0|).congr_deriv ?_
    field_simp
  have le := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := t) (f := F)
    (f' := σ) (B := B) (B' := fun x => c * exp (-l * x))
    (fun x hx => (hF x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (hF x hx.1).hasDerivWithinAt)
    (by simp [hB]) dB (fun x hx => hσ x hx.1) (right_mem_Icc.2 ht)
  refine (le.trans ?_ : |F t| ≤ _)
  simp only [hB]
  refine add_le_add le_rfl (mul_le_of_le_one_right (div_nonneg hc hl.le) ?_)
  linarith [exp_pos (-l * t)]

/-- Exponential decay beats linear growth: `g σ → 0` if `|g t| ≤ a t + b` and
`|σ t| ≤ c e^{-lt}`. -/
theorem tendsto_mul_zero_of_le_linear_of_le_exp {g σ : ℝ → ℝ} {a b c l : ℝ} (hl : 0 < l)
    (hg : ∀ t, 0 ≤ t → |g t| ≤ a * t + b) (hσ : ∀ t, 0 ≤ t → |σ t| ≤ c * exp (-l * t)) :
    Tendsto (fun t => g t * σ t) atTop (𝓝 0) := by
  have t1 : Tendsto (fun t => t * exp (-l * t)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 l hl
  have t0 : Tendsto (fun t => exp (-l * t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hl))
  have lim : Tendsto (fun t => a * c * (t * exp (-l * t)) + b * c * exp (-l * t)) atTop
      (𝓝 0) := by
    simpa using (t1.const_mul (a * c)).add (t0.const_mul (b * c))
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul (hg t ht) (hσ t ht) (abs_nonneg _)
    ((abs_nonneg _).trans (hg t ht))).trans_eq ?_
  ring

end PhysicsMath.Mathematics
