module

public import Mathlib.Probability.Independence.Integration
public import PhysicsMath.Mathematics.WienerIntegral

/-!
# Covariances of integrals against independent Brownian motions

For independent Brownian motions `W_i` and continuously differentiable `f`, `g`:
`E[∫₀ᵗ f dW_i ∫₀ᵗ g dW_j] = δ_ij ∫₀ᵗ f g`. Pure probability; no physical assumption is used.

## Main results
- `memLp_wienerIntegral`, `integral_wienerIntegral`: square integrable with mean zero
- `integral_wienerIntegral_mul_wienerIntegral`: **the covariance**
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set intervalIntegral
open scoped NNReal

namespace PhysicsMath.Mathematics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W W' : ℝ≥0 → Ω → ℝ}
  {f f' g g' : ℝ → ℝ} {t : ℝ}

theorem memLp_wienerIntegral (hW : IsPreBrownianReal W P) (hc : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) (hf : ∀ s, HasDerivAt f (f' s) s) (hf' : Continuous f') (ht : 0 ≤ t) :
    MemLp (fun ω => wienerIntegral f f' (path W ω) t) 2 P := by
  have h := hasLaw_wienerIntegral hW hc h0 hf hf' ht
  have h2 : MemLp (id : ℝ → ℝ) 2 (P.map fun ω => wienerIntegral f f' (path W ω) t) := by
    rw [h.map_eq]
    exact memLp_id_gaussianReal 2
  exact h2.comp_of_map h.aemeasurable

theorem integral_wienerIntegral (hW : IsPreBrownianReal W P) (hc : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) (hf : ∀ s, HasDerivAt f (f' s) s) (hf' : Continuous f') (ht : 0 ≤ t) :
    ∫ ω, wienerIntegral f f' (path W ω) t ∂P = 0 := by
  rw [(hasLaw_wienerIntegral hW hc h0 hf hf' ht).integral_eq, integral_id_gaussianReal]

private theorem integral_sq_wienerIntegral (hW : IsPreBrownianReal W P)
    (hc : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0) (hf : ∀ s, HasDerivAt f (f' s) s)
    (hf' : Continuous f') (ht : 0 ≤ t) :
    ∫ ω, wienerIntegral f f' (path W ω) t ^ 2 ∂P = ∫ s in 0..t, f s ^ 2 := by
  have h := hasLaw_wienerIntegral hW hc h0 hf hf' ht
  rw [← variance_of_integral_eq_zero h.aemeasurable (integral_wienerIntegral hW hc h0 hf hf' ht),
    h.variance_eq, variance_id_gaussianReal,
    Real.coe_toNNReal _ (integral_nonneg ht fun _ _ => sq_nonneg _)]

private theorem wienerIntegral_add {w : ℝ → ℝ} (hw : Continuous w) (hf' : Continuous f')
    (hg' : Continuous g') (t : ℝ) :
    wienerIntegral (fun s => f s + g s) (fun s => f' s + g' s) w t
      = wienerIntegral f f' w t + wienerIntegral g g' w t := by
  simp only [wienerIntegral, add_mul]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- The covariance of two integrals against the same Brownian motion, `∫₀ᵗ f g`. -/
theorem integral_wienerIntegral_mul_self (hW : IsPreBrownianReal W P)
    (hc : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0) (hf : ∀ s, HasDerivAt f (f' s) s)
    (hf' : Continuous f') (hg : ∀ s, HasDerivAt g (g' s) s) (hg' : Continuous g') (ht : 0 ≤ t) :
    ∫ ω, wienerIntegral f f' (path W ω) t * wienerIntegral g g' (path W ω) t ∂P
      = ∫ s in 0..t, f s * g s := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun s => (hf s).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun s => (hg s).continuousAt
  have hfg : ∀ s, HasDerivAt (fun s => f s + g s) (f' s + g' s) s := fun s => (hf s).add (hg s)
  have hF := memLp_wienerIntegral hW hc h0 hf hf' ht
  have hG := memLp_wienerIntegral hW hc h0 hg hg' ht
  have h1 := integral_sq_wienerIntegral hW hc h0 hfg (hf'.add hg') ht
  have h2 : ∀ ω, wienerIntegral (fun s => f s + g s) (fun s => f' s + g' s) (path W ω) t ^ 2
      = wienerIntegral f f' (path W ω) t ^ 2 + wienerIntegral g g' (path W ω) t ^ 2
        + 2 * (wienerIntegral f f' (path W ω) t * wienerIntegral g g' (path W ω) t) := fun ω => by
    rw [wienerIntegral_add (continuous_path (hc ω)) hf' hg']
    ring
  have h3 : Integrable (fun ω => wienerIntegral f f' (path W ω) t
      * wienerIntegral g g' (path W ω) t) P := hF.integrable_mul hG
  have h4 : ∫ s in 0..t, (f s + g s) ^ 2
      = (∫ s in 0..t, f s ^ 2) + (∫ s in 0..t, g s ^ 2) + 2 * ∫ s in 0..t, f s * g s := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    exact integral_congr fun s _ => by ring
  have h5 : Integrable (fun ω => wienerIntegral f f' (path W ω) t ^ 2
      + wienerIntegral g g' (path W ω) t ^ 2) P := hF.integrable_sq.add hG.integrable_sq
  rw [integral_congr_ae (ae_of_all _ h2), MeasureTheory.integral_add h5 (h3.const_mul 2),
    MeasureTheory.integral_add hF.integrable_sq hG.integrable_sq,
    MeasureTheory.integral_const_mul, integral_sq_wienerIntegral hW hc h0 hf hf' ht,
    integral_sq_wienerIntegral hW hc h0 hg hg' ht, h4] at h1
  linarith

/-- **The covariance of integrals against independent Brownian motions**:
`E[∫₀ᵗ f dW_i ∫₀ᵗ g dW_j] = δ_ij ∫₀ᵗ f g`. -/
theorem integral_wienerIntegral_mul_wienerIntegral {ι : Type*} [DecidableEq ι]
    {W : ι → ℝ≥0 → Ω → ℝ} (hW : ∀ i, IsPreBrownianReal (W i) P)
    (hind : iIndepFun (fun i ω t => W i t ω) P) (hc : ∀ i ω, Continuous (W i · ω))
    (h0 : ∀ i ω, W i 0 ω = 0) (hf : ∀ s, HasDerivAt f (f' s) s) (hf' : Continuous f')
    (hg : ∀ s, HasDerivAt g (g' s) s) (hg' : Continuous g') (ht : 0 ≤ t) (i j : ι) :
    ∫ ω, wienerIntegral f f' (path (W i) ω) t * wienerIntegral g g' (path (W j) ω) t ∂P
      = if i = j then ∫ s in 0..t, f s * g s else 0 := by
  split_ifs with hij
  · subst hij
    exact integral_wienerIntegral_mul_self (hW i) (hc i) (h0 i) hf hf' hg hg' ht
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_measurable_wienerIntegral (Ω := Ω) hf hf' ht
  obtain ⟨Ψ, hΨ, hΨe⟩ := exists_measurable_wienerIntegral (Ω := Ω) hg hg' ht
  have h : IndepFun (fun ω => wienerIntegral f f' (path (W i) ω) t)
      (fun ω => wienerIntegral g g' (path (W j) ω) t) P := by
    have h1 := (hind.indepFun hij).comp hΦ hΨ
    exact h1.congr (ae_of_all _ fun ω => (hΦe (W i) ω (hc i ω) (h0 i ω)).symm)
      (ae_of_all _ fun ω => (hΨe (W j) ω (hc j ω) (h0 j ω)).symm)
  rw [h.integral_fun_mul_eq_mul_integral
      (memLp_wienerIntegral (hW i) (hc i) (h0 i) hf hf' ht).aestronglyMeasurable
      (memLp_wienerIntegral (hW j) (hc j) (h0 j) hg hg' ht).aestronglyMeasurable,
    integral_wienerIntegral (hW i) (hc i) (h0 i) hf hf' ht, zero_mul]

end PhysicsMath.Mathematics
