module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The linear integral equation `v(t) = g(t) - κ ∫₀ᵗ v`

It is the integrated form of `v' = -κv + g'`, and makes sense for a continuous `g` that has no
derivative, such as a path of Brownian motion.

## Main definitions
- `expConvolution`: `∫₀ᵗ e^{-κ(t-s)} g(s) ds`

## Main results
- `dampedSolution_isSolution`: `g - κ expConvolution κ g` solves the equation
- `eq_dampedSolution_of_isSolution`: it is the only continuous solution
-/

@[expose] public section

open Real Set intervalIntegral

namespace PhysicsMath.Mathematics

variable {κ : ℝ} {g v : ℝ → ℝ}

/-- The convolution `∫₀ᵗ e^{-κ(t-s)} g(s) ds` with a decaying exponential. -/
noncomputable def expConvolution (κ : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in 0..t, exp (-κ * (t - s)) * g s

/-- The solution `g(t) - κ ∫₀ᵗ e^{-κ(t-s)} g(s) ds` of `v = g - κ ∫ v`. -/
noncomputable def dampedSolution (κ : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  g t - κ * expConvolution κ g t

theorem expConvolution_eq (κ : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    expConvolution κ g t = exp (-κ * t) * ∫ s in 0..t, exp (κ * s) * g s := by
  rw [expConvolution, ← intervalIntegral.integral_const_mul]
  refine integral_congr fun s _ => ?_
  rw [← mul_assoc, ← exp_add]
  ring_nf

theorem hasDerivAt_expConvolution (hg : Continuous g) (κ t : ℝ) :
    HasDerivAt (expConvolution κ g) (dampedSolution κ g t) t := by
  have hc : Continuous fun s => exp (κ * s) * g s := by fun_prop
  have h1 : HasDerivAt (fun t => exp (-κ * t)) (exp (-κ * t) * -κ) t := by
    simpa using ((hasDerivAt_id t).const_mul (-κ)).exp
  have h2 : HasDerivAt (fun t => ∫ s in 0..t, exp (κ * s) * g s) (exp (κ * t) * g t) t :=
    hc.integral_hasStrictDerivAt 0 t |>.hasDerivAt
  rw [funext (expConvolution_eq κ g)]
  refine (h1.fun_mul h2).congr_deriv ?_
  have h3 : exp (-κ * t) * exp (κ * t) = 1 := by
    rw [← exp_add]
    simp
  rw [dampedSolution, expConvolution_eq]
  linear_combination g t * h3

theorem continuous_dampedSolution (hg : Continuous g) (κ : ℝ) :
    Continuous (dampedSolution κ g) :=
  hg.sub (continuous_const.mul
    (continuous_iff_continuousAt.2 fun t => (hasDerivAt_expConvolution hg κ t).continuousAt))

/-- `g - κ expConvolution κ g` solves `v(t) = g(t) - κ ∫₀ᵗ v`. -/
theorem dampedSolution_isSolution (hg : Continuous g) (κ t : ℝ) :
    dampedSolution κ g t = g t - κ * ∫ s in 0..t, dampedSolution κ g s := by
  have h : ∫ s in 0..t, dampedSolution κ g s = expConvolution κ g t := by
    rw [integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_expConvolution hg κ s)
      ((continuous_dampedSolution hg κ).intervalIntegrable _ _)]
    simp [expConvolution]
  rw [h, dampedSolution]

/-- A continuous function with `d(t) = -κ ∫₀ᵗ d` vanishes. -/
private theorem eq_zero_of_eq_neg_mul_integral {d : ℝ → ℝ} (hd : Continuous d)
    (h : ∀ t, 0 ≤ t → d t = -κ * ∫ s in 0..t, d s) {t : ℝ} (ht : 0 ≤ t) : d t = 0 := by
  set I : ℝ → ℝ := fun t => ∫ s in 0..t, d s with hI
  have hId : ∀ t, HasDerivAt I (d t) t := fun t => (hd.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hdiff : ∀ s, HasDerivAt (fun s => exp (κ * s) * I s)
      (exp (κ * s) * κ * I s + exp (κ * s) * d s) s := by
    intro s
    have h1 : HasDerivAt (fun s => exp (κ * s)) (exp (κ * s) * κ) s := by
      simpa using ((hasDerivAt_id s).const_mul κ).exp
    exact h1.fun_mul (hId s)
  have hconst := constant_of_has_deriv_right_zero
    (f := fun s => exp (κ * s) * I s) (a := 0) (b := t)
    (continuous_iff_continuousAt.2 fun s => (hdiff s).continuousAt).continuousOn
    (fun s hs => by
      refine ((hdiff s).congr_deriv ?_).hasDerivWithinAt
      rw [h s hs.1]
      simp only [hI]
      ring) t ⟨ht, le_rfl⟩
  have h0 : I 0 = 0 := by simp [hI]
  simp only [h0, mul_zero] at hconst
  have hIt : I t = 0 := (mul_eq_zero.1 hconst).resolve_left (exp_pos _).ne'
  rw [h t ht]
  change -κ * I t = 0
  rw [hIt, mul_zero]

/-- **Uniqueness**: a continuous solution of `v(t) = g(t) - κ ∫₀ᵗ v` for `t ≥ 0` is
`dampedSolution κ g`. -/
theorem eq_dampedSolution_of_isSolution (hg : Continuous g) (hv : ContinuousOn v (Ici 0))
    (h : ∀ t, 0 ≤ t → v t = g t - κ * ∫ s in 0..t, v s) {t : ℝ} (ht : 0 ≤ t) :
    v t = dampedSolution κ g t := by
  -- Extend `v` to negative times by its value at `0`.
  set w : ℝ → ℝ := fun s => v (max s 0) with hw
  have hwc : Continuous w :=
    hv.comp_continuous (continuous_id.max continuous_const) fun s => le_max_right s 0
  have hwv : ∀ s, 0 ≤ s → w s = v s := fun s hs => by simp [hw, max_eq_left hs]
  have hint : ∀ t, 0 ≤ t → ∫ s in 0..t, w s = ∫ s in 0..t, v s := fun t ht =>
    integral_congr fun s hs => hwv s (by rw [uIcc_of_le ht] at hs; exact hs.1)
  have hu := continuous_dampedSolution hg κ
  have hd := eq_zero_of_eq_neg_mul_integral (κ := κ) (d := fun s => w s - dampedSolution κ g s)
    (hwc.sub hu) (fun t ht => by
      rw [integral_sub (hwc.intervalIntegrable _ _) (hu.intervalIntegrable _ _), hint t ht,
        hwv t ht, h t ht]
      nth_rw 1 [dampedSolution_isSolution hg κ t]
      ring) ht
  rw [hwv t ht] at hd
  exact sub_eq_zero.1 hd

end PhysicsMath.Mathematics
