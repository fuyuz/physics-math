module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.Mathematics.DrivenEquation

/-!
# Volterra equations with kernels that tend to a constant

The solutions of `R n t = 1 - κ ∫₀ᵗ G n (t - s) (R n s) ds`, bounded by `1`, tend to
`e^{-κγt}` if the kernels `G n` are bounded on bounded intervals and tend to the constant `γ` at
every positive time. Pure analysis; no physical assumption is used.

## Main results
- `tendsto_exp_of_volterra`
-/

@[expose] public section

open MeasureTheory Set Filter Real intervalIntegral
open scoped Topology

namespace PhysicsMath.Mathematics

/-- **Kernels that tend to a constant give an exponential.** -/
theorem tendsto_exp_of_volterra {G R : ℕ → ℝ → ℝ} {κ γ t : ℝ} (hG : ∀ n, Continuous (G n))
    (hR : ∀ n, Continuous (R n)) (hR1 : ∀ n s, |R n s| ≤ 1)
    (heq : ∀ n s, 0 ≤ s → R n s = 1 - κ * ∫ r in 0..s, G n (s - r) * R n r)
    (hlim : ∀ s, 0 < s → Tendsto (fun n => G n s) atTop (𝓝 γ))
    (hbound : ∀ t₁, ∃ C, ∀ n, ∀ s ∈ Icc 0 t₁, |G n s| ≤ C) (ht : 0 ≤ t) :
    Tendsto (fun n => R n t) atTop (𝓝 (exp (-(κ * γ) * t))) := by
  set ρ : ℝ → ℝ := fun s => exp (-(κ * γ) * s) with hρ
  have hρc : Continuous ρ := by fun_prop
  have hρeq : ∀ s, ρ s = 1 - κ * ∫ r in 0..s, γ * ρ r := by
    intro s
    have hd : ∀ r, HasDerivAt ρ (-κ * (γ * ρ r)) r := fun r => by
      refine (((hasDerivAt_id r).const_mul (-(κ * γ))).exp).congr_deriv ?_
      simp only [hρ, id]
      ring
    have h := integral_eq_sub_of_hasDerivAt (a := 0) (b := s) (fun r _ => hd r)
      ((by fun_prop : Continuous fun r => -κ * (γ * ρ r)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul] at h
    have h0 : ρ 0 = 1 := by simp [hρ]
    linarith
  set e : ℕ → ℝ := fun n => ∫ s in 0..t, |G n s - γ| with he
  have he0 : Tendsto e atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := hbound t
    have h := tendsto_integral_filter_of_dominated_convergence (μ := volume) (a := 0) (b := t)
      (l := atTop) (F := fun n s => |G n s - γ|) (f := fun _ => 0) (fun _ => C + |γ|)
      (Eventually.of_forall fun n => by
        have := hG n
        exact Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun n => ae_of_all _ fun s hs => by
        rw [uIoc_of_le ht] at hs
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (add_le_add_left (hC n s (Ioc_subset_Icc_self hs)) _))
      intervalIntegrable_const
      (ae_of_all _ fun s hs => by
        rw [uIoc_of_le ht] at hs
        simpa using ((hlim s hs.1).sub_const γ).abs)
    simpa using h
  have key : ∀ n, |R n t - ρ t| ≤ |κ| * e n * exp (|κ * γ| * t) := by
    intro n
    have hGn := hG n
    have hRn := hR n
    refine le_mul_exp_of_le_add_integral_Icc (f := fun s => |R n s - ρ s|) (T := t)
      (by fun_prop) (abs_nonneg _) (fun _ _ => abs_nonneg _) (fun s hs => ?_) ⟨ht, le_rfl⟩
    have i1 : IntervalIntegrable (fun r => (G n (s - r) - γ) * R n r) volume 0 s :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have i2 : IntervalIntegrable (fun r => γ * (R n r - ρ r)) volume 0 s :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hdiff : R n s - ρ s = -κ * (∫ r in 0..s, (G n (s - r) - γ) * R n r)
        + -(κ * γ) * ∫ r in 0..s, (R n r - ρ r) := by
      have hsum : ∫ r in 0..s, G n (s - r) * R n r
          = (∫ r in 0..s, (G n (s - r) - γ) * R n r) + (∫ r in 0..s, γ * (R n r - ρ r))
            + ∫ r in 0..s, γ * ρ r := by
        rw [← intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_add (i1.add i2)
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        exact integral_congr fun r _ => by ring
      rw [heq n s hs.1, hρeq s, hsum]
      simp only [intervalIntegral.integral_const_mul]
      ring
    have h1 : |∫ r in 0..s, (G n (s - r) - γ) * R n r| ≤ e n := by
      have h2 : |∫ r in 0..s, (G n (s - r) - γ) * R n r| ≤ ∫ r in 0..s, |G n (s - r) - γ| := by
        refine (abs_integral_le_integral_abs hs.1).trans (integral_mono_on hs.1 i1.abs
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun r _ => ?_)
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hR1 n r)
      rw [integral_comp_sub_left (fun u => |G n u - γ|), sub_self, sub_zero] at h2
      exact h2.trans (integral_mono_interval le_rfl hs.1 hs.2
        (ae_of_all _ fun _ => abs_nonneg _)
        (Continuous.intervalIntegrable (by fun_prop) _ _))
    rw [intervalIntegral.integral_const_mul, hdiff]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    · rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs hs.1) (abs_nonneg _)
  have h0 : Tendsto (fun n => |κ| * e n * exp (|κ * γ| * t)) atTop (𝓝 0) := by
    simpa using (he0.const_mul |κ|).mul_const (exp (|κ * γ| * t))
  have h := squeeze_zero_norm (fun n => (Real.norm_eq_abs _).trans_le (key n)) h0
  exact tendsto_sub_nhds_zero_iff.1 h

end PhysicsMath.Mathematics
