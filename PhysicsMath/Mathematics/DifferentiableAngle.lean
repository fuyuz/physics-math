module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import PhysicsMath.Mathematics.ContinuousLogarithm

/-!
# The angle of a differentiable curve in the plane

A differentiable curve `z : ℝ → ℂ` without zeros is `|z| e^{iθ}` with a differentiable angle `θ`.
Pure mathematics; no physical assumption is used.

## Main results
- `exists_differentiable_arg`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Complex Set Filter
open scoped Real Topology

/-- **A differentiable curve without zeros has a differentiable angle**, with any prescribed
initial value among the admissible ones. -/
theorem exists_differentiable_arg {z : ℝ → ℂ} (hz : Differentiable ℝ z) (hz0 : ∀ t, z t ≠ 0)
    {θ₀ : ℝ} (h0 : z 0 = ‖z 0‖ * exp (θ₀ * I)) :
    ∃ θ : ℝ → ℝ, θ 0 = θ₀ ∧ Differentiable ℝ θ ∧ ∀ t, z t = ‖z t‖ * exp (θ t * I) := by
  obtain ⟨L, hLc, hL⟩ := exists_continuous_log hz.continuous hz0
  have hn0 : ∀ t, (‖z t‖ : ℂ) ≠ 0 := fun t => ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hz0 t))
  set θ : ℝ → ℝ := fun t => θ₀ + ((L t).im - (L 0).im) with hθ
  set w : ℝ → ℂ := fun t => z t / (‖z t‖ : ℂ) with hw
  have hw0 : ∀ t, w t ≠ 0 := fun t => div_ne_zero (hz0 t) (hn0 t)
  have hLw : ∀ t, exp ((L t).im * I) = w t := fun t => by
    have hn : ‖z t‖ = Real.exp (L t).re := by rw [← hL, norm_exp]
    simp only [hw]
    rw [eq_div_iff (hn0 t), hn, ← hL, ofReal_exp, mul_comm, ← exp_add, re_add_im]
  have hw00 : w 0 = exp (θ₀ * I) := by
    simp only [hw]
    rw [div_eq_iff (hn0 0), mul_comm]
    exact h0
  have hθw : ∀ t, exp (θ t * I) = w t := fun t => by
    have e : ((θ t : ℝ) : ℂ) * I = (L t).im * I + (θ₀ * I - (L 0).im * I) := by
      simp only [hθ]
      push_cast
      ring
    rw [e, exp_add, exp_sub, hLw, hLw, ← hw00, div_self (hw0 0), mul_one]
  have hθc : Continuous θ :=
    continuous_const.add ((continuous_im.comp hLc).sub continuous_const)
  refine ⟨θ, by simp only [hθ, sub_self, add_zero], fun t₁ => ?_, fun t => ?_⟩
  · have hev : θ =ᶠ[𝓝 t₁] fun t => θ t₁ + (log (w t / w t₁)).im := by
      have h1 : ∀ᶠ t in 𝓝 t₁, θ t - θ t₁ ∈ Ioo (-π) π :=
        (hθc.sub continuous_const).continuousAt.eventually_mem
          (Ioo_mem_nhds (by rw [Pi.sub_apply, sub_self]; exact neg_neg_of_pos Real.pi_pos)
            (by rw [Pi.sub_apply, sub_self]; exact Real.pi_pos))
      filter_upwards [h1] with t ht
      have e : w t / w t₁ = exp (((θ t - θ t₁ : ℝ) : ℂ) * I) := by
        rw [ofReal_sub, sub_mul, exp_sub, hθw, hθw]
      rw [e, log_im, arg_exp_mul_I,
        (toIocMod_eq_self Real.two_pi_pos).2 ⟨ht.1, by linarith [ht.2]⟩]
      ring
    have hwd : DifferentiableAt ℝ w t₁ :=
      (hz t₁).div ((hz t₁).norm ℝ (hz0 t₁)).hasDerivAt.ofReal_comp.differentiableAt (hn0 t₁)
    have hlog : DifferentiableAt ℝ (fun t => log (w t / w t₁)) t₁ := by
      have hs : w t₁ / w t₁ ∈ slitPlane := by
        rw [div_self (hw0 t₁)]
        exact one_mem_slitPlane
      exact ((hwd.hasDerivAt.div_const (w t₁)).clog_real hs).differentiableAt
    exact ((differentiableAt_const (θ t₁)).add
      (imCLM.differentiableAt.comp t₁ hlog)).congr_of_eventuallyEq hev
  · rw [hθw]
    exact (mul_div_cancel₀ _ (hn0 t)).symm

end PhysicsMath.Mathematics
