module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import PhysicsMath.Relativity.Cosmology.Friedmann
public import PhysicsMath.Relativity.Cosmology.ThermalHistory.NeutrinoTemperature

/-!
# Adiabatic expansion

A gas in equilibrium at the temperature `T` with the pressure `P(T)` and no chemical potential has
the entropy density `s = P'(T)` and the energy density `ε = T s - P`: both follow from the
fundamental relation. If its energy is conserved, `ε' = -3 H (ε + p)`, then `s a³` is constant: the
expansion is adiabatic. For the plasma of the early universe the continuity equation follows from
the Friedmann equations for plasma and neutrinos, if the neutrinos are radiation that is conserved
by itself.

## Physical assumptions
- The fundamental relation of thermodynamics (`IsFundamentalRelation`).
- Einstein's equation, through `FriedmannEquations`.

## Inputs
A system with `p = P(T)` and `U = ε(T) V`, the symmetric form of the metric, and neutrinos with
`p_ν = ε_ν/3` and `ε_ν a⁴` constant. The gas stays in equilibrium at one temperature.

## Main results
- `energy_eq_of_isFundamentalRelation`: `ε = T P' - P` and `∂S/∂V = P'`
- `entropy_mul_cube_eq`: `P'(T) a³` is constant
- `hasDerivAt_energy_of_decoupled_radiation`: the continuity equation of the plasma
- `neutrino_temperature_ratio_of_continuity`

## References
- R. A. Alpher, J. W. Follin, R. C. Herman, *Physical Conditions in the Initial Stages of the
  Expanding Universe*, Phys. Rev. 92, 1347 (1953)
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, §63
-/

@[expose] public section

open Set Filter PhysicsMath.Mathematics PhysicsMath.Thermodynamics.StateFunctions
  PhysicsMath.Thermodynamics.StateFunctions.IsFundamentalRelation
open scoped Topology ContDiff

namespace PhysicsMath.Relativity.Cosmology

variable {a : ScaleFactor} {k Λ κ N t₁ t₂ ħ c : ℝ} {P T ε εν p : ℝ → ℝ} {s : Set ℝ}

/-- **The energy and the entropy of a gas with the pressure `P(T)`**: a system with `p = P(T)` and
`U = ε(T) V` has `ε = T P'(T) - P(T)`, and its entropy density `∂S/∂V` is `P'(T)`. -/
theorem energy_eq_of_isFundamentalRelation {Θ q V S U : ℝ × ℝ → ℝ}
    (h : IsFundamentalRelation positiveQuadrant Θ q V S U)
    (hΘ : EqOn Θ Prod.fst positiveQuadrant) (hV : EqOn V Prod.snd positiveQuadrant)
    (hU : EqOn U (fun x => ε x.1 * x.2) positiveQuadrant)
    (hq : EqOn q (fun x => P x.1) positiveQuadrant) {x : ℝ × ℝ} (hx : x ∈ positiveQuadrant) :
    ε x.1 = x.1 * deriv P x.1 - P x.1 ∧ sndDeriv S x = deriv P x.1 := by
  have hn := isOpen_positiveQuadrant.mem_nhds hx
  have hx1 : (x.1, (1 : ℝ)) ∈ positiveQuadrant := ⟨hx.1, mem_Ioi.2 one_pos⟩
  have hsl : DifferentiableAt ℝ (fun τ : ℝ => (τ, (1 : ℝ))) x.1 :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  -- `P(T) = p(T, 1)` is differentiable
  have hP : DifferentiableAt ℝ P x.1 := by
    refine ((h.differentiableAt_pressure hx1).comp x.1 hsl).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx.1] with τ hτ
    have hτ1 : (τ, (1 : ℝ)) ∈ positiveQuadrant := ⟨hτ, mem_Ioi.2 one_pos⟩
    simp only [Function.comp_apply, hq hτ1]
  -- the derivatives of `P(T)` and of `U`
  have hqx : HasFDerivAt q (deriv P x.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
    (hP.hasDerivAt.comp_hasFDerivAt x hasFDerivAt_fst).congr_of_eventuallyEq
      (hq.eventuallyEq_of_mem hn)
  have hdq : fstDeriv q x = deriv P x.1 := by simp [fstDeriv, hqx.fderiv]
  have hdU : sndDeriv U x = ε x.1 := by
    have hε : DifferentiableAt ℝ ε x.1 := by
      -- `ε(T) = U(T, 1)`
      have hUd : DifferentiableAt ℝ U (x.1, 1) := (h.fundamental _ hx1).differentiableAt
      refine (hUd.comp x.1 hsl).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx.1] with τ hτ
      have hτ1 : (τ, (1 : ℝ)) ∈ positiveQuadrant := ⟨hτ, mem_Ioi.2 one_pos⟩
      simp only [Function.comp_apply, hU hτ1, mul_one]
    have hUx := ((hε.hasDerivAt.comp_hasFDerivAt x hasFDerivAt_fst).mul
      (hasFDerivAt_snd (𝕜 := ℝ) (p := x))).congr_of_eventuallyEq (hU.eventuallyEq_of_mem hn)
    simp [sndDeriv, hUx.fderiv]
  have h1 := h.sndDeriv_energy_of_coords_TV hΘ hV hx
  rw [hdU, hdq, hq hx] at h1
  have h2 := h.maxwell_of_coords_TV hΘ hV hx
  exact ⟨h1, h2.trans hdq⟩

/-- **Adiabatic expansion**: if the gas with the entropy density `P'(T)` and the energy density
`T P'(T) - P(T)` obeys the continuity equation, then `P'(T) a³` is constant. -/
theorem entropy_mul_cube_eq (hs : IsOpen s) (hs' : IsPreconnected s) (hsa : s ⊆ a.times)
    (hP : ContDiffOn ℝ 2 P (Ioi 0)) (hT : ∀ t ∈ s, DifferentiableAt ℝ T t)
    (hT0 : ∀ t ∈ s, 0 < T t)
    (hcont : ∀ t ∈ s, HasDerivAt (fun t => T t * deriv P (T t) - P (T t))
      (-3 * (deriv a.toFun t / a.toFun t) * (T t * deriv P (T t))) t)
    (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s) :
    deriv P (T t₁) * a.toFun t₁ ^ 3 = deriv P (T t₂) * a.toFun t₂ ^ 3 := by
  have hd : ∀ t ∈ s, HasDerivAt (fun t => deriv P (T t) * a.toFun t ^ 3) 0 t := fun t ht => by
    have hn : Ioi (0 : ℝ) ∈ 𝓝 (T t) := isOpen_Ioi.mem_nhds (hT0 t ht)
    have hTd := (hT t ht).hasDerivAt
    have hP1 : HasDerivAt P (deriv P (T t)) (T t) :=
      ((hP.contDiffAt hn).differentiableAt two_ne_zero).hasDerivAt
    have hP2 : HasDerivAt (deriv P) (deriv (deriv P) (T t)) (T t) :=
      (((hP.deriv_of_isOpen (m := 1) isOpen_Ioi (by norm_num)).contDiffAt hn).differentiableAt
        one_ne_zero).hasDerivAt
    have hsT := hP2.comp t hTd
    -- `ε' = T ds/dt`
    have hε := (hTd.fun_mul hsT).fun_sub (hP1.comp t hTd)
    have h := hε.unique (hcont t ht)
    have key : deriv (deriv P) (T t) * deriv T t
        = -3 * (deriv a.toFun t / a.toFun t) * deriv P (T t) := by
      refine mul_left_cancel₀ (hT0 t ht).ne' ?_
      simp only [Function.comp_apply] at h
      linear_combination h
    refine (hsT.fun_mul ((a.hasDerivAt (hsa ht)).fun_pow 3)).congr_deriv ?_
    have := a.ne_zero (hsa ht)
    simp only [Function.comp_apply, key]
    push_cast
    field_simp
    ring
  exact hs.is_const_of_deriv_eq_zero hs'
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) h₁ h₂

/-- **The continuity equation of the plasma**: if the Friedmann equations hold for the plasma
together with radiation that is conserved by itself, `ε_ν a⁴ = N`, then the plasma obeys
`ε' = -3 H (ε + p)`. -/
theorem hasDerivAt_energy_of_decoupled_radiation
    (hF : ∀ t ∈ a.times, FriedmannEquations a k Λ κ (fun t => ε t + εν t)
      (fun t => p t + εν t / 3) t)
    (hκ : κ ≠ 0) (hν : ∀ t ∈ a.times, εν t * a.toFun t ^ 4 = N) {t : ℝ} (ht : t ∈ a.times) :
    HasDerivAt ε (-3 * (deriv a.toFun t / a.toFun t) * (ε t + p t)) t := by
  have ha := a.ne_zero ht
  have htot := hasDerivAt_energyDensity hF hκ ht
  have hνd := (hasDerivAt_const t N).fun_div ((a.hasDerivAt ht).fun_pow 4) (pow_ne_zero 4 ha)
  refine ((htot.fun_sub hνd).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [a.isOpen_times.mem_nhds ht] with u hu
    rw [← hν u hu, mul_div_cancel_right₀ _ (pow_ne_zero 4 (a.ne_zero hu)), add_sub_cancel_right]
  · rw [← hν t ht]
    push_cast
    field_simp
    ring

/-- **The temperature of the neutrino background from the continuity equation**: let a gas with the
pressure `P(T)` obey the continuity equation while its entropy density `P'(T)` is that of light,
electrons and positrons at `t₁` and that of light at `t₂`, and let the neutrinos, which had the
temperature `T(t₁)` at `t₁`, keep `T a` constant. Then `T_ν/T_γ = (4/11)^(1/3)`. -/
theorem neutrino_temperature_ratio_of_continuity {Tν : ℝ} (hħ : 0 < ħ) (hc : 0 < c)
    (hs : IsOpen s) (hs' : IsPreconnected s) (hsa : s ⊆ a.times)
    (hP : ContDiffOn ℝ 2 P (Ioi 0)) (hT : ∀ t ∈ s, DifferentiableAt ℝ T t)
    (hT0 : ∀ t ∈ s, 0 < T t)
    (hcont : ∀ t ∈ s, HasDerivAt (fun t => T t * deriv P (T t) - P (T t))
      (-3 * (deriv a.toFun t / a.toFun t) * (T t * deriv P (T t))) t)
    (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s) (hbefore : deriv P (T t₁) = plasmaEntropyDensity ħ c (T t₁))
    (hafter : deriv P (T t₂) = photonEntropyDensity ħ c (T t₂))
    (hν : Tν * a.toFun t₂ = T t₁ * a.toFun t₁) : Tν / T t₂ = (4 / 11 : ℝ) ^ (1 / 3 : ℝ) := by
  have h := entropy_mul_cube_eq hs hs' hsa hP hT hT0 hcont h₁ h₂
  rw [hbefore, hafter] at h
  exact neutrino_temperature_ratio hħ hc (hT0 t₁ h₁) (hT0 t₂ h₂) (a.pos t₁ (hsa h₁))
    (a.pos t₂ (hsa h₂)) h hν

end PhysicsMath.Relativity.Cosmology
