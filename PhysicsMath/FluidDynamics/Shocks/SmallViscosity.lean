module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import PhysicsMath.FluidDynamics.Shocks.Burgers
public import PhysicsMath.Mathematics.LaplacePrinciple

/-!
# Burgers' equation in the limit of small viscosity

The solution of `Burgers.lean` with the initial potential `h₀` is
`h_ν(t, x) = -2ν log ∫ p_ν(t, x - y) e^{-h₀(y)/(2ν)} dy`. As `ν → 0` it tends to
`min_y ((x - y)²/(2t) + h₀(y))`, the formula of Hopf (and Lax): the potential of the flow without
viscosity, with its shocks, is given by a minimum.

## Physical assumptions
Burgers' equation (`Burgers.lean`); `h₀` is continuous and bounded from below.

## Main results
- `tendsto_hopf`: the limit of the integral formula
- `tendsto_coleHopfPotential_viscosity`: the same for `coleHopfPotential`

## Not covered
The limit of the velocity `u = ∂ₓh`, and that the limit is the entropy solution of
`∂ₜu + ∂ₓ(u²/2) = 0`.

## References
- E. Hopf, *The partial differential equation uₜ + uuₓ = μuₓₓ*, Commun. Pure Appl. Math. **3**,
  201 (1950)
-/

@[expose] public section

open Real Filter MeasureTheory PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.FluidDynamics.Shocks

variable {h₀ : ℝ → ℝ} {m t : ℝ}

/-- **The limit of vanishing viscosity** (Hopf): `-2ν log` of the integral of the solution tends to
the minimum of `(x - y)²/(2t) + h₀(y)`, which is attained. -/
theorem tendsto_hopf (h₀c : Continuous h₀) (hm : ∀ y, m ≤ h₀ y) (ht : 0 < t) (x : ℝ) :
    ∃ y₀, (∀ y, (x - y₀) ^ 2 / (2 * t) + h₀ y₀ ≤ (x - y) ^ 2 / (2 * t) + h₀ y) ∧
      Tendsto (fun ν => -2 * ν * log (∫ y, (√(4 * π * ν * t))⁻¹
          * exp (-(1 / (2 * ν)) * ((x - y) ^ 2 / (2 * t) + h₀ y))))
        (𝓝[>] 0) (𝓝 ((x - y₀) ^ 2 / (2 * t) + h₀ y₀)) := by
  set F : ℝ → ℝ := fun y => (x - y) ^ 2 / (2 * t) + h₀ y with hF
  have hFc : Continuous F := by fun_prop
  have hcoercive : Tendsto F (cocompact ℝ) atTop := by
    have hdist : Tendsto (fun y : ℝ => ‖y - x‖) (cocompact ℝ) atTop :=
      tendsto_norm_cocompact_atTop.comp (Homeomorph.subRight x).isClosedEmbedding.tendsto_cocompact
    have h1 : Tendsto (fun y : ℝ => ‖y - x‖ ^ 2 / (2 * t) + m) (cocompact ℝ) atTop :=
      tendsto_atTop_add_const_right _ _
        (((tendsto_pow_atTop two_ne_zero).comp hdist).atTop_div_const (by positivity))
    refine tendsto_atTop_mono (fun y => ?_) h1
    rw [Real.norm_eq_abs, sq_abs, hF, ← neg_sub x y, neg_sq]
    exact add_le_add_right (hm y) _
  obtain ⟨y₀, hmin⟩ := hFc.exists_forall_le hcoercive
  refine ⟨y₀, hmin, ?_⟩
  have hint : Integrable fun y => exp (-F y / 1) := by
    have hg : Integrable fun y => exp (-m) * exp (-(1 / (2 * t)) * (x - y) ^ 2) :=
      ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * t))).comp_sub_left x).const_mul _
    refine hg.mono' (by fun_prop) (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le, ← exp_add, exp_le_exp, div_one, hF]
    have h : -(1 / (2 * t)) * (x - y) ^ 2 = -((x - y) ^ 2 / (2 * t)) := by ring
    rw [h]
    have := hm y
    linarith
  have hlap := tendsto_neg_mul_log_integral_exp hFc hmin one_pos hint
  have h2 : Tendsto (fun ν : ℝ => 2 * ν) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
      exact mul_pos two_pos hν
  -- The normalization of the heat kernel does not contribute in the limit.
  have hnorm : Tendsto (fun ν : ℝ => ν * log (4 * π * t) + ν * log ν) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun ν : ℝ => ν * log (4 * π * t) + ν * log ν :=
      (continuous_mul_const _).add continuous_mul_log
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have h := hnorm.add (hlap.comp h2)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
  have hexp : (fun y => exp (-(1 / (2 * ν)) * F y)) = fun y => exp (-F y / (2 * ν)) := by
    funext y
    congr 1
    ring
  have hpos : 0 < ∫ y, exp (-F y / (2 * ν)) := by
    have hi : Integrable fun y => exp (-F y / (2 * ν)) := by
      have hg : Integrable fun y => exp (-m / (2 * ν))
          * exp (-(1 / (4 * ν * t)) * (x - y) ^ 2) :=
        ((integrable_exp_neg_mul_sq
          (by positivity : 0 < 1 / (4 * ν * t))).comp_sub_left x).const_mul _
      refine hg.mono' (by fun_prop) (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (exp_pos _).le, ← exp_add, exp_le_exp]
      have h : -F y / (2 * ν) = -h₀ y / (2 * ν) + -(1 / (4 * ν * t)) * (x - y) ^ 2 := by
        simp only [hF]
        field_simp
        ring
      rw [h]
      gcongr
      exact hm y
    exact integral_exp_pos hi
  have hsq : (0 : ℝ) < √(4 * π * ν * t) := sqrt_pos.2 (by positivity)
  have hlog : log (√(4 * π * ν * t)) = (log (4 * π * t) + log ν) / 2 := by
    rw [log_sqrt (by positivity), ← log_mul (by positivity) hν.ne']
    congr 2
    ring
  rw [integral_const_mul, hexp, log_mul (inv_ne_zero hsq.ne') hpos.ne', log_inv, hlog,
    Function.comp_apply]
  ring

/-- **The solution of Burgers' equation with initial data tends to the formula of Hopf** as the
viscosity vanishes. -/
theorem tendsto_coleHopfPotential_viscosity (h₀c : Continuous h₀) (hm : ∀ y, m ≤ h₀ y)
    (ht : 0 < t) (x : ℝ) :
    ∃ y₀, (∀ y, (x - y₀) ^ 2 / (2 * t) + h₀ y₀ ≤ (x - y) ^ 2 / (2 * t) + h₀ y) ∧
      Tendsto (fun ν => coleHopfPotential ν h₀ t x) (𝓝[>] 0)
        (𝓝 ((x - y₀) ^ 2 / (2 * t) + h₀ y₀)) := by
  obtain ⟨y₀, hmin, h⟩ := tendsto_hopf h₀c hm ht x
  refine ⟨y₀, hmin, h.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
  rw [coleHopfPotential, heatSolution]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hexp : exp (-(1 / (2 * ν)) * ((x - y) ^ 2 / (2 * t) + h₀ y))
      = exp (-(x - y) ^ 2 / (4 * ν * t)) * exp (-h₀ y / (2 * ν)) := by
    rw [← exp_add]
    congr 1
    field_simp
    ring
  beta_reduce
  rw [heatKernel, hexp]
  ring

end PhysicsMath.FluidDynamics.Shocks
