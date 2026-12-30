module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The solutions of `w'' = κ² w` on a half line that grow slower than the variable

On `(a, ∞)` a solution of `w'' = κ² w` with `κ > 0` and `w(r)/r → 0` is a multiple of
`e^{-κr}`. Pure mathematics; no physical assumption is used.

## Main results
- `exists_eq_mul_exp_neg_of_deriv_deriv`
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- A solution of `w'' = κ² w` on `r > a` with `w(r)/r → 0` is a multiple of `e^{-κr}`. -/
theorem exists_eq_mul_exp_neg_of_deriv_deriv {w w' : ℝ → ℝ} {a κ : ℝ} (hκ : 0 < κ)
    (hw : ∀ r ∈ Ioi a, HasDerivAt w (w' r) r)
    (hw' : ∀ r ∈ Ioi a, HasDerivAt w' (κ ^ 2 * w r) r)
    (hlim : Tendsto (fun r => w r / r) atTop (𝓝 0)) :
    ∃ A, ∀ r ∈ Ioi a, w r = A * exp (-(κ * r)) := by
  have he : ∀ c r : ℝ, HasDerivAt (fun r => exp (c * r)) (exp (c * r) * c) r :=
    fun c r => by simpa using ((hasDerivAt_id' r).const_mul c).exp
  -- two first integrals
  have hconst : ∀ f : ℝ → ℝ, (∀ r ∈ Ioi a, HasDerivAt f 0 r) → ∃ C, ∀ r ∈ Ioi a, f r = C :=
    fun f hf => isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun r hr => (hf r hr).differentiableAt.differentiableWithinAt) fun r hr => (hf r hr).deriv
  obtain ⟨C, hC⟩ := hconst (fun r => (w' r + κ * w r) * exp (-κ * r)) fun r hr => by
    refine (((hw' r hr).add ((hw r hr).const_mul κ)).mul (he (-κ) r)).congr_deriv ?_
    simp only [Pi.add_apply]
    ring
  obtain ⟨D, hD⟩ := hconst (fun r => (w' r - κ * w r) * exp (κ * r)) fun r hr => by
    refine (((hw' r hr).sub ((hw r hr).const_mul κ)).mul (he κ r)).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  have h1 : ∀ r : ℝ, exp (κ * r) * exp (-(κ * r)) = 1 := fun r => by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have hsol : ∀ r ∈ Ioi a, 2 * κ * w r = C * exp (κ * r) - D * exp (-(κ * r)) := by
    intro r hr
    have p := hC r hr
    have q := hD r hr
    simp only [neg_mul] at p
    linear_combination exp (κ * r) * p - exp (-(κ * r)) * q
      - (w' r + κ * w r - (w' r - κ * w r)) * h1 r
  -- the growing exponential is excluded
  have hC0 : C = 0 := by
    have hg : Tendsto (fun r => exp (κ * r) / r) atTop atTop := by
      have h := tendsto_exp_mul_div_rpow_atTop 1 κ hκ
      simpa using h
    have hz : Tendsto (fun r => C / r * exp (κ * r)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun r : ℝ => D * exp (-(κ * r)) / r) atTop (𝓝 0) :=
        ((tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop hκ)).const_mul D).div_atTop tendsto_id
      have h3 := (hlim.const_mul (2 * κ)).add h2
      rw [mul_zero, add_zero] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop a] with r hr
      rw [← mul_div_assoc, hsol r hr]
      ring
    by_contra hC0
    have h4 := (tendsto_norm_atTop_atTop.comp hg).const_mul_atTop (norm_pos_iff.2 hC0)
    refine not_tendsto_atTop_of_tendsto_nhds (a := 0) ?_ h4
    have h5 := hz.norm
    rw [norm_zero] at h5
    refine h5.congr fun r => ?_
    rw [Function.comp_apply, ← norm_mul]
    congr 1
    ring
  refine ⟨-D / (2 * κ), fun r hr => ?_⟩
  have := hsol r hr
  rw [hC0, zero_mul, zero_sub] at this
  field_simp
  linear_combination this

end PhysicsMath.Mathematics
