module

public import PhysicsMath.Mathematics.CosineLaplace
public import PhysicsMath.Mathematics.GaussianSine
public import PhysicsMath.StatisticalMechanics.OrderingDynamics.DomainGrowth

/-!
# Coarsening of the Ising chain: growth of domains and dynamic scaling

After a quench of the infinite chain from infinite to zero temperature the density of domain walls
decays like `1/(2√(πt))`, so the domains have the mean size `2√(πt)`. At later times the pattern is
the pattern at earlier times, magnified: `C_r(t) → erfc(x/2)` if `r/√t → x`.

The mean-field law `ρ' = -kρ²` of pairs that annihilate gives `ρ ∼ 1/(kt)`; the true decay is much
slower, since in one dimension fluctuations rule.

## Physical assumptions
Those of `DomainGrowth.lean`: `limitDefect` is the limit of the solutions on the rings.

## Main definitions
- `wallDensity t = D_1(t)/2`

## Main results
- `tendsto_sqrt_mul_wallDensity`: `√t ρ(t) → 1/(2√π)`
- `tendsto_mul_wallDensity_atTop`: `t ρ(t) → ∞`
- `tendsto_limitDefect_scaling`: `1 - C_r(t) → (1/√π) ∫_0^x e^{-u²/4} du` if `r/√t → x`

## References
- A. J. Bray, *Theory of phase-ordering kinetics*, Adv. Phys. **43**, 357 (1994)
- J. G. Amar, F. Family, *Diffusion annihilation in one dimension and kinetics of the Ising model at
  zero temperature*, Phys. Rev. A **41**, 3258 (1990)
-/

@[expose] public section

open Finset Filter Set Real MeasureTheory intervalIntegral
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.OrderingDynamics

open Mathematics

/-- The density of domain walls `ρ(t) = D_1(t)/2` of the infinite chain: the probability that two
neighbouring spins differ. -/
noncomputable def wallDensity (t : ℝ) : ℝ := limitDefect t 1 / 2

theorem wallKernel_one (θ : ℝ) : wallKernel 1 θ = 1 + cos θ := by
  simp [wallKernel]

/-- **The density of domain walls decays like `1/(2√(πt))`.** -/
theorem tendsto_sqrt_mul_wallDensity :
    Tendsto (fun t => √t * wallDensity t) atTop (𝓝 (1 / (2 * √π))) := by
  have h := (tendsto_integral_one_sub_cos_pow (f := fun θ => 1 + cos θ) (by fun_prop) 0).comp
    (tendsto_id.const_mul_atTop (two_pos (α := ℝ)))
  have e : ∫ u in Ioi (0 : ℝ), exp (-(u ^ 2 / 2)) = √(2 * π) / 2 := by
    have h := integral_gaussian_Ioi (1 / 2)
    rw [show π / (1 / 2) = 2 * π by ring] at h
    rw [← h]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by
      congr 1
      ring
  simp only [pow_zero, one_mul, cos_zero, e] at h
  have h' := h.div_const (2 * π * √2)
  have e2 : (1 + 1) * (√(2 * π) / 2) / (2 * π * √2) = 1 / (2 * √π) := by
    have h2 : √2 ≠ 0 := by positivity
    have hp : √π ≠ 0 := by positivity
    have hsq : √π * √π = π := mul_self_sqrt pi_pos.le
    rw [sqrt_mul zero_le_two]
    conv_lhs => arg 2; rw [← hsq]
    field_simp
    ring
  rw [e2] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have h2 : √2 ≠ 0 := by positivity
  simp only [Function.comp_apply, id, wallDensity, limitDefect, wallKernel_one]
  rw [sqrt_mul zero_le_two]
  field_simp

/-- The density of walls decays **more slowly than the mean-field law** `1/t`. -/
theorem tendsto_mul_wallDensity_atTop : Tendsto (fun t => t * wallDensity t) atTop atTop := by
  have h := tendsto_sqrt_atTop.atTop_mul_pos (by positivity : (0 : ℝ) < 1 / (2 * √π))
    tendsto_sqrt_mul_wallDensity
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [← mul_assoc, mul_self_sqrt ht]

/-- `|wallKernel n y| ≤ 2n`. -/
theorem abs_wallKernel_le (n : ℕ) (y : ℝ) : |wallKernel n y| ≤ 2 * n := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun j _ => (abs_add_le _ _).trans
    (add_le_add (abs_cos_le_one _) (abs_cos_le_one _))).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  ring

/-- **Dynamic scaling**: if `T → ∞` and `R/√T → x` then
`1 - C_R(T) → (1/√π) ∫_0^x e^{-u²/4} du`, that is `C_R(T) → erfc(x/2)`. -/
theorem tendsto_limitDefect_scaling {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {T : α → ℝ} {R : α → ℕ} {x : ℝ} (hT : Tendsto T l atTop)
    (hR : Tendsto (fun a => R a / √(T a)) l (𝓝 x)) :
    Tendsto (fun a => limitDefect (T a) (R a)) l
      (𝓝 (∫ u in (0 : ℝ)..x, exp (-u ^ 2 / 4) / √π)) := by
  set F : α → ℝ → ℝ := fun a u => (Ioc 0 (π * √(T a))).indicator
    (fun u => wallKernel (R a) (u / √(T a)) / √(T a)
      * exp (-(2 * T a) * (1 - cos (u / √(T a))))) u with hF
  have heq : ∀ a, 0 < T a → π⁻¹ * ∫ u in Ioi (0 : ℝ), F a u = limitDefect (T a) (R a) := by
    intro a ha
    have hs : 0 < √(T a) := sqrt_pos.2 ha
    rw [limitDefect, hF]
    simp only []
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 Set.Ioc_subset_Ioi_self,
      ← integral_of_le (by positivity)]
    congr 1
    have h := integral_comp_div (a := 0) (b := π * √(T a))
      (fun θ => wallKernel (R a) θ / √(T a) * exp (-(2 * T a) * (1 - cos θ))) hs.ne'
    rw [h, zero_div, mul_div_cancel_right₀ _ hs.ne', smul_eq_mul,
      ← intervalIntegral.integral_const_mul]
    exact integral_congr fun θ _ => by
      field_simp
  have hlim : Tendsto (fun a => ∫ u in Ioi (0 : ℝ), F a u) l
      (𝓝 (∫ u in Ioi (0 : ℝ), 2 * (exp (-1 * u ^ 2) * (sin (x * u) / u)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u => 2 * (x + 1) * exp (-(4 / π ^ 2) * u ^ 2))
      (Eventually.of_forall fun a => ?_) ?_ ?_ ?_
    · exact (Measurable.indicator (by fun_prop) measurableSet_Ioc).aestronglyMeasurable
    · filter_upwards [hT.eventually_gt_atTop 0, hR.eventually_le_const (lt_add_one x)]
        with a ha hRa
      have hs : 0 < √(T a) := sqrt_pos.2 ha
      have hx1 : 0 ≤ x + 1 := (div_nonneg (Nat.cast_nonneg _) hs.le).trans hRa
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u _ => ?_)
      simp only [hF, indicator]
      split_ifs with h
      · have hy0 : 0 < u / √(T a) := div_pos h.1 hs
        have hyπ : u / √(T a) ≤ π := (div_le_iff₀ hs).2 h.2
        have hsq : T a * (u / √(T a)) ^ 2 = u ^ 2 := by
          rw [div_pow, sq_sqrt ha.le]
          field_simp
        have h2 : 4 / π ^ 2 * u ^ 2 ≤ 2 * T a * (1 - cos (u / √(T a))) := by
          have hc := cos_le_one_sub_mul_cos_sq (x := u / √(T a))
            (by rw [abs_of_nonneg hy0.le]; exact hyπ)
          have := mul_le_mul_of_nonneg_left
            (show 2 / π ^ 2 * (u / √(T a)) ^ 2 ≤ 1 - cos (u / √(T a)) by linarith)
            (show 0 ≤ 2 * T a by linarith)
          have e : 2 * T a * (2 / π ^ 2 * (u / √(T a)) ^ 2)
              = 4 / π ^ 2 * (T a * (u / √(T a)) ^ 2) := by ring
          rwa [e, hsq] at this
        rw [norm_mul, norm_div, Real.norm_of_nonneg hs.le,
          Real.norm_of_nonneg (exp_pos _).le]
        refine mul_le_mul ?_ (exp_le_exp.2 ?_) (exp_pos _).le (by linarith)
        · have hw := abs_wallKernel_le (R a) (u / √(T a))
          rw [Real.norm_eq_abs, div_le_iff₀ hs]
          rw [div_le_iff₀ hs] at hRa
          linarith
        · rw [neg_mul, neg_mul]
          exact neg_le_neg h2
      · rw [norm_zero]
        have := exp_pos (-(4 / π ^ 2) * u ^ 2)
        positivity
    · exact ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 4 / π ^ 2)).const_mul
        _).integrableOn
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
      have hu0 : 0 < u := hu
      have hsqrt : Tendsto (fun a => √(T a)) l atTop := tendsto_sqrt_atTop.comp hT
      have hy : Tendsto (fun a => u / √(T a)) l (𝓝 0) := tendsto_const_nhds.div_atTop hsqrt
      have hsin : Tendsto (fun a => sin (R a * (u / √(T a)))) l (𝓝 (sin (x * u))) := by
        refine (continuous_sin.tendsto _).comp ((hR.mul_const u).congr fun a => ?_)
        rw [div_mul_eq_mul_div, mul_div_assoc]
      have hcot : Tendsto (fun a => 2 * cos (u / √(T a) / 2) / (u * sinc (u / √(T a) / 2))) l
          (𝓝 (2 * cos (0 / 2) / (u * sinc (0 / 2)))) :=
        (((continuous_cos.tendsto _).comp (hy.div_const 2)).const_mul 2).div
          (((continuous_sinc.tendsto _).comp (hy.div_const 2)).const_mul u)
          (by rw [zero_div, sinc_zero, mul_one]; exact hu0.ne')
      rw [zero_div, cos_zero, sinc_zero, mul_one, mul_one] at hcot
      have hexp : Tendsto (fun a => exp (-(2 * T a) * (1 - cos (u / √(T a))))) l
          (𝓝 (exp (-1 * u ^ 2))) := by
        have h : Tendsto (fun a => -(u ^ 2 * sinc (u / √(T a) / 2) ^ 2)) l
            (𝓝 (-(u ^ 2 * sinc (0 / 2) ^ 2))) :=
          ((((continuous_sinc.tendsto _).comp (hy.div_const 2)).pow 2).const_mul _).neg
        rw [zero_div, sinc_zero, one_pow, mul_one, ← neg_one_mul] at h
        refine (continuous_exp.tendsto _).comp (h.congr' ?_)
        filter_upwards [hT.eventually_gt_atTop 0] with a ha
        rw [one_sub_cos_eq_sinc, div_pow u, sq_sqrt ha.le]
        field_simp
      have h := (hcot.mul hsin).mul hexp
      have e : 2 / u * sin (x * u) * exp (-1 * u ^ 2)
          = 2 * (exp (-1 * u ^ 2) * (sin (x * u) / u)) := by ring
      rw [e] at h
      refine h.congr' ?_
      filter_upwards [hT.eventually_gt_atTop 0,
        (hsqrt.const_mul_atTop pi_pos).eventually_ge_atTop u] with a ha hua
      have hs : 0 < √(T a) := sqrt_pos.2 ha
      have hy0 : 0 < u / √(T a) := div_pos hu0 hs
      have hyπ : u / √(T a) ≤ π := (div_le_iff₀ hs).2 hua
      have hsin2 : sin (u / √(T a) / 2) ≠ 0 :=
        (sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])).ne'
      have hz : u / √(T a) / 2 ≠ 0 := by positivity
      rw [hF]
      simp only []
      rw [Set.indicator_of_mem (show u ∈ Ioc 0 (π * √(T a)) from ⟨hu0, hua⟩),
        ← cot_mul_sin_eq_wallKernel _ hsin2, cot_eq_cos_div_sin, sinc_of_ne_zero hz]
      field_simp
  have h := hlim.const_mul π⁻¹
  have e : π⁻¹ * ∫ u in Ioi (0 : ℝ), 2 * (exp (-1 * u ^ 2) * (sin (x * u) / u))
      = gaussianSine 1 x := by
    rw [MeasureTheory.integral_const_mul, gaussianSine]
    ring
  rw [e, gaussianSine_eq_integral one_pos] at h
  simp only [mul_one] at h
  refine h.congr' ?_
  filter_upwards [hT.eventually_gt_atTop 0] with a ha using heq a ha

end PhysicsMath.StatisticalMechanics.OrderingDynamics
