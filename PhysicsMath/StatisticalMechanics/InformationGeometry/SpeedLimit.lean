module

public import PhysicsMath.Mathematics.BhattacharyyaAngle
public import PhysicsMath.Mathematics.FisherInformation
public import PhysicsMath.Mathematics.ProjectiveSpeed
public import PhysicsMath.Mathematics.TaggedRiemannSum
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.MasterEquation

/-!
# Speed limits from the Fisher information

A time-dependent distribution `p t` has the information `I(t) = ∑ ṗ²/p` about the time. It is the
square of the speed in the Fisher–Rao metric: `∫₀^τ √I dt ≥ Θ = 2 arccos ∑ √(p 0 p τ)`, hence
`τ ∫ I dt ≥ Θ²`. No observable changes faster than `√(Var A · I)` apart from its explicit time
dependence, in particular for a Markov jump process that solves the master equation.

## Physical assumptions
The master equation of `StochasticThermodynamics/Postulates` for the statement about jump
processes; the other statements are about any differentiable family of distributions.

## Main results
- `bhattacharyyaAngle_le_integral_sqrt_fisherInformation`, `sq_le_mul_integral_fisherInformation`
- `abs_deriv_outcomeMean_sub_le`, `abs_deriv_mean_sub_le_of_solves`

## Not covered
Distributions that reach zero, where `√p` need not be differentiable.

## References
- S. Ito, *Stochastic Thermodynamic Interpretation of Information Geometry*, Phys. Rev. Lett. 121,
  030605 (2018)
- S. Ito, A. Dechant, *Stochastic Time Evolution, Information Geometry, and the Cramér–Rao Bound*,
  Phys. Rev. X 10, 021056 (2020)
- S. B. Nicholson, L. P. García-Pintos, A. del Campo, J. R. Green, *Time–information uncertainty
  relations in thermodynamics*, Nat. Phys. 16, 1211 (2020)
-/

@[expose] public section

open Finset Set Real MeasureTheory
open scoped Topology InnerProductSpace

namespace PhysicsMath.StatisticalMechanics.InformationGeometry

open Mathematics StochasticThermodynamics Canonical

variable {X : Type*} [Fintype X]

/-- **The length in the Fisher–Rao metric is at least the angle** between the initial and the final
distribution, `Θ = 2 arccos ∑ √(p 0 p τ)`. -/
theorem bhattacharyyaAngle_le_integral_sqrt_fisherInformation {p dp : ℝ → X → ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hpos : ∀ t ∈ Icc 0 τ, ∀ x, 0 < p t x) (hsum : ∀ t ∈ Icc 0 τ, ∑ x, p t x = 1)
    (hc : ∀ x, ContinuousOn (fun t => p t x) (Icc 0 τ))
    (hd : ∀ t ∈ Ioo 0 τ, ∀ x, HasDerivAt (fun s => p s x) (dp t x) t)
    (hdc : ∀ x, ContinuousOn (fun t => dp t x) (Icc 0 τ)) :
    2 * bhattacharyyaAngle (p 0) (p τ) ≤ ∫ t in (0 : ℝ)..τ, √(fisherInformation (p t) (dp t)) := by
  set u : ℝ → EuclideanSpace ℂ X := fun t => WithLp.toLp 2 fun x => ((√(p t x) : ℝ) : ℂ) with hu
  set u' : ℝ → EuclideanSpace ℂ X := fun t =>
    WithLp.toLp 2 fun x => ((dp t x / (2 * √(p t x)) : ℝ) : ℂ) with hu'
  have hinner : ∀ a b : X → ℝ,
      ⟪(WithLp.toLp 2 fun x => (a x : ℂ) : EuclideanSpace ℂ X),
        WithLp.toLp 2 fun x => (b x : ℂ)⟫_ℂ = ((∑ x, a x * b x : ℝ) : ℂ) := by
    intro a b
    rw [PiLp.inner_apply, Complex.ofReal_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]
  have hnorm : ∀ t ∈ Icc 0 τ, ‖u t‖ = 1 := by
    intro t ht
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hu, hinner, RCLike.re_to_complex, Complex.ofReal_re,
      sum_congr rfl fun x _ => mul_self_sqrt (hpos t ht x).le, hsum t ht, sqrt_one]
  have hucont : ContinuousOn u (Icc 0 τ) :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun x =>
      Complex.continuous_ofReal.comp_continuousOn (hc x).sqrt)
  have hud : ∀ t ∈ Ioo 0 τ, HasDerivAt u (u' t) t := by
    intro t ht
    have h : HasDerivAt (fun s => fun x => ((√(p s x) : ℝ) : ℂ))
        (fun x => ((dp t x / (2 * √(p t x)) : ℝ) : ℂ)) t :=
      hasDerivAt_pi.2 fun x =>
        ((hd t ht x).sqrt (hpos t (Ioo_subset_Icc_self ht) x).ne').ofReal_comp
    exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : X => ℂ).symm.toContinuousLinearMap).hasFDerivAt
      |>.comp_hasDerivAt t h
  have hbound : ∀ t ∈ Ioo 0 τ,
      ‖u' t - ⟪u t, u' t⟫_ℂ • u t‖ ≤ √(fisherInformation (p t) (dp t)) / 2 := by
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have hdsum : ∑ x, dp t x = 0 := by
      have h1 := HasDerivAt.fun_sum (u := univ) fun x _ => hd t ht x
      refine h1.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hsum s (Ioo_subset_Icc_self hs)
    have horth : ⟪u t, u' t⟫_ℂ = 0 := by
      have h : ∀ x, √(p t x) * (dp t x / (2 * √(p t x))) = dp t x / 2 := fun x => by
        have := (sqrt_pos.mpr (hpos t ht' x)).ne'
        field_simp
      rw [hu, hu', hinner, sum_congr rfl fun x _ => h x, ← sum_div, hdsum, zero_div,
        Complex.ofReal_zero]
    have h : ∀ x, dp t x / (2 * √(p t x)) * (dp t x / (2 * √(p t x)))
        = dp t x ^ 2 / p t x / 4 := fun x => by
      rw [div_mul_div_comm, mul_mul_mul_comm, mul_self_sqrt (hpos t ht' x).le]
      ring
    rw [horth, zero_smul, sub_zero, norm_eq_sqrt_re_inner (𝕜 := ℂ), hu', hinner,
      RCLike.re_to_complex, Complex.ofReal_re, sum_congr rfl fun x _ => h x, ← sum_div,
      sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
      sqrt_sq zero_le_two]
    rfl
  have hI : ContinuousOn (fun t => √(fisherInformation (p t) (dp t)) / 2) (Icc 0 τ) := by
    refine (ContinuousOn.sqrt ?_).div_const _
    exact continuousOn_finsetSum _ fun x _ => ((hdc x).pow 2).div (hc x)
      fun t ht => (hpos t ht x).ne'
  have h := arccos_norm_inner_le_integral hτ hucont hud hnorm hI.integrableOn_Icc hbound
  rw [hu, hinner, Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun x _ =>
    mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)), intervalIntegral.integral_div] at h
  have h0 : (0 : ℝ) ∈ Icc 0 τ := left_mem_Icc.mpr hτ
  rw [bhattacharyyaAngle, sum_congr rfl fun x _ => sqrt_mul (hpos 0 h0 x).le (p τ x)]
  linarith

/-- **A speed limit**: the distribution cannot move through the angle `Θ` in the time `τ` unless
`τ ∫ I dt ≥ Θ²`. -/
theorem sq_le_mul_integral_fisherInformation {p dp : ℝ → X → ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hpos : ∀ t ∈ Icc 0 τ, ∀ x, 0 < p t x) (hsum : ∀ t ∈ Icc 0 τ, ∑ x, p t x = 1)
    (hc : ∀ x, ContinuousOn (fun t => p t x) (Icc 0 τ))
    (hd : ∀ t ∈ Ioo 0 τ, ∀ x, HasDerivAt (fun s => p s x) (dp t x) t)
    (hdc : ∀ x, ContinuousOn (fun t => dp t x) (Icc 0 τ)) :
    (2 * bhattacharyyaAngle (p 0) (p τ)) ^ 2
      ≤ τ * ∫ t in (0 : ℝ)..τ, fisherInformation (p t) (dp t) := by
  have h := bhattacharyyaAngle_le_integral_sqrt_fisherInformation hτ hpos hsum hc hd hdc
  have hI : ContinuousOn (fun t => fisherInformation (p t) (dp t)) (Icc 0 τ) :=
    continuousOn_finsetSum _ fun x _ => ((hdc x).pow 2).div (hc x) fun t ht => (hpos t ht x).ne'
  have h1 := sq_integral_le_mul_integral_sq hτ hI.sqrt
  have h2 : ∫ t in (0 : ℝ)..τ, √(fisherInformation (p t) (dp t)) ^ 2
      = ∫ t in (0 : ℝ)..τ, fisherInformation (p t) (dp t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hτ] at ht
    exact sq_sqrt (fisherInformation_nonneg (fun x => (hpos t ht x).le) _)
  rw [sub_zero, h2] at h1
  exact (pow_le_pow_left₀ (mul_nonneg zero_le_two (arccos_nonneg _)) h 2).trans h1

/-- **No observable moves faster than the information allows**: apart from its explicit time
dependence, `|d⟨A⟩/dt - ⟨∂A/∂t⟩| ≤ √(Var A · I)`. -/
theorem abs_deriv_outcomeMean_sub_le {p A : ℝ → X → ℝ} {dp dA : X → ℝ} {t : ℝ}
    (h : IsFisherTangent (p t) dp) (hp : ∀ x, HasDerivAt (fun s => p s x) (dp x) t)
    (hA : ∀ x, HasDerivAt (fun s => A s x) (dA x) t) :
    ∃ m' : ℝ, HasDerivAt (fun s => outcomeMean (p s) (A s)) m' t ∧
      |m' - outcomeMean (p t) dA|
        ≤ √(outcomeVariance (p t) (A t) * fisherInformation (p t) dp) := by
  refine ⟨_, HasDerivAt.fun_sum (u := univ) fun x _ => (hp x).mul (hA x), ?_⟩
  have h1 : ∑ x, (dp x * A t x + p t x * dA x) - outcomeMean (p t) dA = ∑ x, A t x * dp x := by
    rw [sum_add_distrib, outcomeMean, add_sub_cancel_right]
    exact sum_congr rfl fun x _ => mul_comm _ _
  rw [h1]
  exact abs_le_sqrt (h.sq_sum_le (A t))

/-- **The speed limit for a Markov jump process**: along a solution of the master equation with
positive probabilities the mean of an observable obeys the bound with `ṗ` given by the equation. -/
theorem abs_deriv_mean_sub_le_of_solves [DecidableEq X] {r : ℝ → X → X → ℝ} {p A : ℝ → X → ℝ}
    {s : Set ℝ} {dA : X → ℝ} {t : ℝ} (hsol : SolvesMasterEquation r p s) (hs : s ∈ 𝓝 t)
    (hpos : ∀ x, 0 < p t x) (hsum : ∑ x, p t x = 1)
    (hA : ∀ x, HasDerivAt (fun u => A u x) (dA x) t) :
    ∃ m' : ℝ, HasDerivAt (fun u => outcomeMean (p u) (A u)) m' t ∧
      |m' - outcomeMean (p t) dA|
        ≤ √(outcomeVariance (p t) (A t)
          * fisherInformation (p t) (masterRHS (r t) (p t))) :=
  abs_deriv_outcomeMean_sub_le
    ⟨fun x => (hpos x).le, hsum, sum_masterRHS _ _, fun x hx => absurd hx (hpos x).ne'⟩
    (fun x => (hsol t (mem_of_mem_nhds hs) x).hasDerivAt hs) hA

end PhysicsMath.StatisticalMechanics.InformationGeometry
