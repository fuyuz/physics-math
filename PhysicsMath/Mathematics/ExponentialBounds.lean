module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Exponential decay of convex functions

A function that decreases to `0` and satisfies `y'' ≥ μ y` with `μ > 0` decays like
`exp(-√μ r)`, and so does its derivative. A function that decays exponentially is integrable against
every power. Pure analysis; no physical assumption is used.

## Main results
- `eventually_mul_sub_le`
- `le_exp_of_mul_le_deriv_deriv`
- `neg_deriv_le_of_deriv_deriv_nonneg`
- `integrableOn_pow_mul_of_abs_le_exp`
-/

@[expose] public section

open MeasureTheory Set Filter Real Asymptotics
open scoped Topology

namespace PhysicsMath.Mathematics

/-- Just above a zero at which the derivative exceeds `μ`, a function exceeds `μ (u - a)`. -/
theorem eventually_mul_sub_le {g : ℝ → ℝ} {a g' μ : ℝ} (hg : HasDerivAt g g' a) (h0 : g a = 0)
    (hμ : μ < g') : ∀ᶠ u in 𝓝[>] a, μ * (u - a) ≤ g u := by
  have h : ∀ᶠ u in 𝓝[>] a, μ < slope g a u :=
    ((hasDerivAt_iff_tendsto_slope.1 hg).mono_left (nhdsGT_le_nhdsNE a)).eventually_const_lt hμ
  filter_upwards [h, self_mem_nhdsWithin] with u hu hu'
  rw [slope_def_field, h0, sub_zero, lt_div_iff₀ (sub_pos.2 hu')] at hu
  exact hu.le

variable {y v w : ℝ → ℝ} {μ r₀ : ℝ}

/-- **A decreasing solution of `y'' ≥ μ y` that tends to `0` decays like `exp(-√μ r)`.** -/
theorem le_exp_of_mul_le_deriv_deriv (hy : ∀ r, HasDerivAt y (v r) r)
    (hv : ∀ r, HasDerivAt v (w r) r) (hμ : 0 < μ)
    (hv0 : ∀ r, r₀ ≤ r → v r ≤ 0) (hacc : ∀ r, r₀ ≤ r → μ * y r ≤ w r)
    (hyt : Tendsto y atTop (𝓝 0)) (hvt : Tendsto v atTop (𝓝 0)) {r : ℝ} (hr : r₀ ≤ r) :
    y r ≤ y r₀ * exp (√μ * r₀) * exp (-√μ * r) := by
  -- the first integral `v² - μ y²` decreases to `0`, so `v² ≥ μ y²`
  have hsq : ∀ r, r₀ ≤ r → μ * y r ^ 2 ≤ v r ^ 2 := by
    have hdq : ∀ r, HasDerivAt (fun r => v r ^ 2 - μ * y r ^ 2)
        (2 * v r * (w r - μ * y r)) r := fun r => by
      refine (((hv r).pow 2).sub (((hy r).pow 2).const_mul μ)).congr_deriv ?_
      push_cast
      ring
    have hanti : AntitoneOn (fun r => v r ^ 2 - μ * y r ^ 2) (Ici r₀) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
        (fun r _ => (hdq r).continuousAt.continuousWithinAt)
        (fun r _ => (hdq r).hasDerivWithinAt) fun r hr => ?_
      rw [interior_Ici] at hr
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos zero_le_two (hv0 r hr.out.le))
        (sub_nonneg.2 (hacc r hr.out.le))
    have hlim : Tendsto (fun r => v r ^ 2 - μ * y r ^ 2) atTop (𝓝 0) := by
      simpa using (hvt.pow 2).sub ((hyt.pow 2).const_mul μ)
    intro r hr
    have h : 0 ≤ v r ^ 2 - μ * y r ^ 2 := le_of_tendsto hlim (by
      filter_upwards [eventually_ge_atTop r] with s hs
      exact hanti hr (hr.trans hs : s ∈ Ici r₀) hs)
    linarith
  set κ := √μ with hκ
  have hdq : ∀ r, HasDerivAt (fun r => y r * exp (κ * r)) ((v r + κ * y r) * exp (κ * r)) r := by
    intro r
    refine ((hy r).mul ((hasDerivAt_id r).const_mul κ).exp).congr_deriv ?_
    simp only [id_eq]
    ring
  have hanti : AntitoneOn (fun r => y r * exp (κ * r)) (Ici r₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun r _ => (hdq r).continuousAt.continuousWithinAt)
      (fun r _ => (hdq r).hasDerivWithinAt) fun r hr => ?_
    rw [interior_Ici] at hr
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (exp_pos _).le
    have h1 : (κ * y r) ^ 2 ≤ (-v r) ^ 2 := by
      rw [neg_sq, mul_pow, hκ, sq_sqrt hμ.le]
      exact hsq r hr.out.le
    have h2 := le_of_sq_le_sq h1 (neg_nonneg.2 (hv0 r hr.out.le))
    linarith
  have h := hanti (self_mem_Ici : r₀ ∈ Ici r₀) (hr : r ∈ Ici r₀) hr
  rwa [neg_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]

/-- The derivative of a positive convex function is bounded by the value one unit earlier. -/
theorem neg_deriv_le_of_deriv_deriv_nonneg (hy : ∀ r, HasDerivAt y (v r) r)
    (hv : ∀ r, HasDerivAt v (w r) r) (hy0 : ∀ r, r₀ ≤ r → 0 < y r)
    (hw : ∀ r, r₀ ≤ r → 0 ≤ w r) {r : ℝ} (hr : r₀ + 1 ≤ r) : -v r ≤ y (r - 1) := by
  have hmono : MonotoneOn v (Ici r₀) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun s _ => (hv s).continuousAt.continuousWithinAt)
      (fun s _ => (hv s).hasDerivWithinAt) fun s hs => ?_
    rw [interior_Ici] at hs
    exact hw s hs.out.le
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope y v (sub_one_lt r)
    (fun s _ => (hy s).continuousAt.continuousWithinAt) fun s _ => hy s
  rw [sub_sub_cancel, div_one] at e
  have hc0 : r₀ ≤ c := by linarith [hc.1]
  have h := hmono (hc0 : c ∈ Ici r₀) (show r₀ ≤ r by linarith : r ∈ Ici r₀) hc.2.le
  linarith [hy0 r (by linarith)]

/-- **An exponentially decaying function is integrable against every power.** -/
theorem integrableOn_pow_mul_of_abs_le_exp {F : ℝ → ℝ} {D κ : ℝ} (hF : Continuous F) (hκ : 0 < κ)
    (h : ∀ᶠ r in atTop, |F r| ≤ D * exp (-κ * r)) (n : ℕ) :
    IntegrableOn (fun r => r ^ n * F r) (Ioi 0) := by
  have hpow : ∀ᶠ r : ℝ in atTop, r ^ n * exp (-(κ / 2) * r) ≤ 1 := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) (κ / 2) (half_pos hκ)
    filter_upwards [h.eventually_le_const one_pos] with r hr
    rwa [rpow_natCast] at hr
  refine integrable_of_isBigO_exp_neg (half_pos hκ) ((continuous_pow n).mul hF).continuousOn
    (IsBigO.of_bound D ?_)
  filter_upwards [h, hpow, eventually_ge_atTop 0] with r h3 h4 h5
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h3) (exp_pos _)
  have e : exp (-κ * r) = exp (-(κ / 2) * r) * exp (-(κ / 2) * r) := by
    rw [← exp_add]
    ring_nf
  rw [norm_mul, norm_pow, Real.norm_of_nonneg h5, Real.norm_of_nonneg (exp_pos _).le,
    Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left h3 (pow_nonneg h5 _)).trans ?_
  rw [e]
  have h6 := mul_le_mul_of_nonneg_right h4 (mul_nonneg hD (exp_pos (-(κ / 2) * r)).le)
  linarith

end PhysicsMath.Mathematics
