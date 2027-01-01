module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import PhysicsMath.Astrophysics.CosmicRays.Shock
public import PhysicsMath.Mathematics.AdvectionDiffusion

/-!
# Diffusive shock acceleration

Fast particles are scattered by irregularities that move with the gas, and so they cross a shock
many times. In the stationary state their distribution behind the shock is a power law in the
momentum whose index `3r/(r-1)` depends only on the compression `r = u₁/u₂`: not on how strongly
they are scattered, in space or in momentum.

## Physical assumptions
The equations describe a system (`IsShockSolution`); they are inputs, not postulates of this file.
- The isotropic part `f(x, p)` of the distribution obeys the **transport equation**
  `u ∂_x f = ∂_x (D ∂_x f) + ⅓ u' p ∂_p f`: advection with the gas, diffusion by scattering with a
  coefficient `D(x, p) > 0`, and compression. The particles do not act back on the gas.
- The gas has the speed `u₁` for `x < 0` and `u₂` for `x > 0` (`u' = 0` on each side), a plane
  stationary shock. At `x = 0` the distribution `f` and the current `D ∂_x f + ⅓ u p ∂_p f` are
  continuous (the transport equation integrated across the jump).
- No particles come from far upstream, and `f` is bounded downstream.
- `D` is continuous in `x` and bounded at each momentum.

## Main definitions
- `IsShockSolution u₁ u₂ D₁ D₂ f₁ f₂ g₁ g₂`: `f₁`, `f₂` are the distribution before and behind the
  shock, `g₁`, `g₂` their derivatives in `x`

## Main results
- `IsShockSolution.downstream`: behind the shock `f` does not depend on `x`
- `IsShockSolution.upstream`: before it, `f = f₀(p) exp(-∫ₓ⁰ u₁/D)`
- `IsShockSolution.spectrum`: **`f₀ ∝ p^(-3u₁/(u₁-u₂))`**
- `isShockSolution_powerLaw`: these are solutions
- `IsGasShock.spectralIndex`: for `γ = 5/3` the index is `4M²/(M²-1)`;
  `tendsto_spectralIndex_strong`: it tends to `4`, `N(E) ∝ E⁻²` for fast particles

## Not covered
Time dependence and the time that the acceleration takes, losses, the injection of particles, the
pressure of the particles on the gas, and relativistic shocks. The uniqueness is among solutions of
this form, with `f` differentiable up to the shock.

## References
- R. D. Blandford, J. P. Ostriker, *Particle acceleration by astrophysical shocks*, Astrophys. J.
  **221**, L29 (1978)
- A. R. Bell, *The acceleration of cosmic rays in shock fronts – I*, Mon. Not. R. Astron. Soc.
  **182**, 147 (1978)
-/

@[expose] public section

open Filter Set PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.Astrophysics.CosmicRays

/-- A stationary solution of the transport equation with a shock at `x = 0`. `f₁ x p`, `g₁ x p`
are the distribution and its derivative in `x` for `x ≤ 0`, and `f₂`, `g₂` for `x ≥ 0`; all
statements are for momenta `p > 0`. -/
structure IsShockSolution (u₁ u₂ : ℝ) (D₁ D₂ f₁ f₂ g₁ g₂ : ℝ → ℝ → ℝ) : Prop where
  slope₁ : ∀ p > 0, ∀ x ≤ 0, HasDerivAt (fun y => f₁ y p) (g₁ x p) x
  slope₂ : ∀ p > 0, ∀ x ≥ 0, HasDerivAt (fun y => f₂ y p) (g₂ x p) x
  /-- The transport equation before the shock. -/
  transport₁ : ∀ p > 0, ∀ x ≤ 0, HasDerivAt (fun y => D₁ y p * g₁ y p) (u₁ * g₁ x p) x
  /-- The transport equation behind the shock. -/
  transport₂ : ∀ p > 0, ∀ x ≥ 0, HasDerivAt (fun y => D₂ y p * g₂ y p) (u₂ * g₂ x p) x
  /-- The distribution is continuous at the shock. -/
  continuous : ∀ p > 0, f₁ 0 p = f₂ 0 p
  differentiable_momentum : ∀ p > 0, DifferentiableAt ℝ (f₁ 0) p
  /-- The current `D ∂_x f + ⅓ u p ∂_p f` is continuous at the shock. -/
  current : ∀ p > 0, D₁ 0 p * g₁ 0 p + u₁ / 3 * p * deriv (f₁ 0) p
    = D₂ 0 p * g₂ 0 p + u₂ / 3 * p * deriv (f₂ 0) p
  /-- No particles come from far upstream. -/
  upstream_vanishes : ∀ p > 0, Tendsto (fun x => f₁ x p) atBot (𝓝 0)
  /-- The distribution is bounded downstream. -/
  downstream_bounded : ∀ p > 0, ∃ C, ∀ x ≥ 0, |f₂ x p| ≤ C

/-- The conditions on a coefficient of diffusion: continuous in `x`, positive and bounded. -/
structure IsDiffusionCoefficient (D : ℝ → ℝ → ℝ) : Prop where
  continuous : ∀ p > 0, Continuous fun x => D x p
  pos : ∀ p > 0, ∀ x, 0 < D x p
  bounded : ∀ p > 0, ∃ M, ∀ x, D x p ≤ M

variable {u₁ u₂ p x : ℝ} {D₁ D₂ f₁ f₂ g₁ g₂ : ℝ → ℝ → ℝ}

/-- The constant diffusive current of the solution behind the shock vanishes: `f` is constant
there. -/
theorem IsShockSolution.downstream (h : IsShockSolution u₁ u₂ D₁ D₂ f₁ f₂ g₁ g₂) (hu₂ : 0 < u₂)
    (hD : IsDiffusionCoefficient D₂) (hp : 0 < p) (hx : 0 ≤ x) :
    f₂ x p = f₁ 0 p ∧ D₂ x p * g₂ x p = 0 := by
  obtain ⟨M, hM⟩ := hD.bounded p hp
  obtain ⟨C, hC⟩ := h.downstream_bounded p hp
  have hsol := fun x (hx : x ∈ Ici (0 : ℝ)) =>
    eq_of_advectionDiffusion (D := fun y => D₂ y p) (f := fun y => f₂ y p)
      (g := fun y => g₂ y p) hu₂.ne' (hD.continuous p hp) (hD.pos p hp) (convex_Ici 0)
      self_mem_Ici (h.slope₂ p hp) (h.transport₂ p hp) hx
  set K := (u₂ * f₂ 0 p - D₂ 0 p * g₂ 0 p) / u₂ with hK
  have hA : f₂ 0 p - K = 0 := by
    by_contra hne
    have hlim : Tendsto (fun x => |f₂ 0 p - K|
        * Real.exp (diffusionPhase u₂ (fun y => D₂ y p) x)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_diffusionPhase_atTop hu₂ (hD.continuous p hp)
        (hD.pos p hp) hM)).const_mul_atTop (abs_pos.2 hne)
    obtain ⟨y, hy, hy0⟩ := ((hlim.eventually_gt_atTop (C + |K|)).and
      (eventually_ge_atTop 0)).exists
    have e : (f₂ 0 p - K) * Real.exp (diffusionPhase u₂ (fun y => D₂ y p) y) = f₂ y p - K := by
      rw [(hsol y hy0).1]
      ring
    have h1 := congrArg abs e
    rw [abs_mul, Real.abs_exp] at h1
    rw [h1] at hy
    exact absurd ((abs_sub _ _).trans (add_le_add_left (hC y hy0) _)) (not_le.2 hy)
  have he : f₂ x p = f₂ 0 p := by
    rw [(hsol x hx).1, hA, zero_mul, add_zero]
    exact (sub_eq_zero.1 hA).symm
  refine ⟨he.trans (h.continuous p hp).symm, ?_⟩
  have e : u₂ * K = u₂ * f₂ 0 p - D₂ 0 p * g₂ 0 p := by
    rw [hK]
    field_simp
  rw [(hsol x hx).2, he]
  linear_combination u₂ * hA + e

/-- **Before the shock** the distribution falls off as `exp(-∫ₓ⁰ u₁/D)`, and the current
`u₁ f - D ∂_x f` vanishes. -/
theorem IsShockSolution.upstream (h : IsShockSolution u₁ u₂ D₁ D₂ f₁ f₂ g₁ g₂) (hu₁ : 0 < u₁)
    (hD : IsDiffusionCoefficient D₁) (hp : 0 < p) (hx : x ≤ 0) :
    f₁ x p = f₁ 0 p * Real.exp (diffusionPhase u₁ (fun y => D₁ y p) x) ∧
      D₁ x p * g₁ x p = u₁ * f₁ x p := by
  obtain ⟨M, hM⟩ := hD.bounded p hp
  have hsol := fun x (hx : x ∈ Iic (0 : ℝ)) =>
    eq_of_advectionDiffusion (D := fun y => D₁ y p) (f := fun y => f₁ y p)
      (g := fun y => g₁ y p) hu₁.ne' (hD.continuous p hp) (hD.pos p hp) (convex_Iic 0)
      self_mem_Iic (h.slope₁ p hp) (h.transport₁ p hp) hx
  set K := (u₁ * f₁ 0 p - D₁ 0 p * g₁ 0 p) / u₁ with hK
  have hlim : Tendsto (fun x => K + (f₁ 0 p - K)
      * Real.exp (diffusionPhase u₁ (fun y => D₁ y p) x)) atBot (𝓝 (K + (f₁ 0 p - K) * 0)) :=
    ((Real.tendsto_exp_atBot.comp (tendsto_diffusionPhase_atBot hu₁ (hD.continuous p hp)
      (hD.pos p hp) hM)).const_mul _).const_add _
  rw [mul_zero, add_zero] at hlim
  have hK0 : K = 0 := tendsto_nhds_unique
    (hlim.congr' (by
      filter_upwards [eventually_le_atBot 0] with y hy using (hsol y hy).1.symm))
    (h.upstream_vanishes p hp)
  refine ⟨?_, ?_⟩
  · rw [(hsol x hx).1, hK0, zero_add, sub_zero]
  · have : u₁ * f₁ 0 p - D₁ 0 p * g₁ 0 p = 0 := by
      rw [hK, div_eq_zero_iff] at hK0
      exact hK0.resolve_right hu₁.ne'
    rw [(hsol x hx).2, this, sub_zero]

/-- At the shock: `p ∂_p f₀ = -(3u₁/(u₁-u₂)) f₀`. -/
theorem IsShockSolution.momentum_equation (h : IsShockSolution u₁ u₂ D₁ D₂ f₁ f₂ g₁ g₂)
    (hu₂ : 0 < u₂) (hu : u₂ < u₁) (hD₁ : IsDiffusionCoefficient D₁)
    (hD₂ : IsDiffusionCoefficient D₂) (hp : 0 < p) :
    p * deriv (f₁ 0) p = -(3 * u₁ / (u₁ - u₂)) * f₁ 0 p := by
  have he : f₂ 0 =ᶠ[𝓝 p] f₁ 0 := by
    filter_upwards [Ioi_mem_nhds hp] with q hq using (h.continuous q hq).symm
  have hc := h.current p hp
  rw [(h.upstream (hu₂.trans hu) hD₁ hp le_rfl).2, (h.downstream hu₂ hD₂ hp le_rfl).2,
    he.deriv_eq] at hc
  have := (sub_pos.2 hu).ne'
  field_simp at hc ⊢
  linear_combination hc

/-- **The spectrum is a power law** `f₀ ∝ p^(-q)` with `q = 3u₁/(u₁-u₂) = 3r/(r-1)`, whatever the
scattering is like. -/
theorem IsShockSolution.spectrum (h : IsShockSolution u₁ u₂ D₁ D₂ f₁ f₂ g₁ g₂) (hu₂ : 0 < u₂)
    (hu : u₂ < u₁) (hD₁ : IsDiffusionCoefficient D₁) (hD₂ : IsDiffusionCoefficient D₂)
    (hp : 0 < p) : f₁ 0 p = f₁ 0 1 * p ^ (-(3 * u₁ / (u₁ - u₂))) := by
  set q := 3 * u₁ / (u₁ - u₂) with hq
  have hd : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (fun z => f₁ 0 z * z ^ q) 0 y := by
    intro y (hy : 0 < y)
    have hm := h.momentum_equation hu₂ hu hD₁ hD₂ hy
    refine ((h.differentiable_momentum y hy).hasDerivAt.mul
      (Real.hasDerivAt_rpow_const (p := q) (Or.inl hy.ne'))).congr_deriv ?_
    rw [← hq] at hm
    have e : deriv (f₁ 0) y = -q * f₁ 0 y / y := by
      rw [eq_div_iff hy.ne', mul_comm, hm]
    rw [Real.rpow_sub_one hy.ne', e]
    ring
  obtain ⟨c, hc⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) (fun y hy => (hd y hy).deriv)
  have h1 := hc 1 (mem_Ioi.2 one_pos)
  rw [Real.one_rpow, mul_one] at h1
  rw [h1, ← hc p hp, Real.rpow_neg hp.le, mul_inv_cancel_right₀ (Real.rpow_pos_of_pos hp q).ne']

/-- **The solutions exist**: for every `c` and all coefficients of diffusion. -/
theorem isShockSolution_powerLaw (c : ℝ) (hu₂ : 0 < u₂) (hu : u₂ < u₁)
    (hD₁ : IsDiffusionCoefficient D₁) :
    let f₀ := fun p : ℝ => c * p ^ (-(3 * u₁ / (u₁ - u₂)))
    let f₁ := fun x p => f₀ p * Real.exp (diffusionPhase u₁ (fun y => D₁ y p) x)
    IsShockSolution u₁ u₂ D₁ D₂ f₁ (fun _ p => f₀ p)
      (fun x p => f₁ x p * (u₁ / D₁ x p)) (fun _ _ => 0) := by
  intro f₀ f₁
  have hu₁ : 0 < u₁ := hu₂.trans hu
  have hphase : ∀ p > 0, ∀ x, HasDerivAt (fun y => f₁ y p) (f₁ x p * (u₁ / D₁ x p)) x := by
    intro p hp x
    refine (((hasDerivAt_diffusionPhase u₁ (hD₁.continuous p hp) (hD₁.pos p hp) x).exp).const_mul
      (f₀ p)).congr_deriv ?_
    simp only [f₁]
    ring
  have hflux : ∀ p > 0, ∀ x, D₁ x p * (f₁ x p * (u₁ / D₁ x p)) = u₁ * f₁ x p := by
    intro p hp x
    have := (hD₁.pos p hp x).ne'
    field_simp
  have h0 : f₁ 0 = f₀ := by
    funext p
    simp [f₁]
  have hder : ∀ p > 0, HasDerivAt f₀
      (c * (-(3 * u₁ / (u₁ - u₂)) * p ^ (-(3 * u₁ / (u₁ - u₂)) - 1))) p := fun p hp =>
    (Real.hasDerivAt_rpow_const (Or.inl hp.ne')).const_mul c
  refine ⟨fun p hp x _ => hphase p hp x, fun p _ x _ => hasDerivAt_const _ _, ?_, ?_, ?_, ?_, ?_,
    ?_, fun p _ => ⟨|f₀ p|, fun _ _ => le_rfl⟩⟩
  · intro p hp x _
    simp only [hflux p hp]
    exact (hphase p hp x).const_mul u₁
  · intro p _ x _
    simp only [mul_zero]
    exact hasDerivAt_const _ _
  · intro p _
    rw [h0]
  · intro p hp
    rw [h0]
    exact (hder p hp).differentiableAt
  · intro p hp
    rw [hflux p hp, h0, (hder p hp).deriv, mul_zero, zero_add]
    simp only [f₀]
    rw [Real.rpow_sub_one hp.ne']
    have := hp.ne'
    have := (sub_pos.2 hu).ne'
    field_simp
    ring
  · intro p hp
    obtain ⟨M, hM⟩ := hD₁.bounded p hp
    have h := (Real.tendsto_exp_atBot.comp (tendsto_diffusionPhase_atBot hu₁ (hD₁.continuous p hp)
      (hD₁.pos p hp) hM)).const_mul (f₀ p)
    rwa [mul_zero] at h

/-! ### With the shock of an ideal gas -/

variable {ρ₁ p₁ ρ₂ p₂ : ℝ}

/-- **The index of the spectrum for a shock in a monatomic gas** (`γ = 5/3`):
`3u₁/(u₁-u₂) = 4M²/(M²-1)`. -/
theorem IsGasShock.spectralIndex (h : IsGasShock (5 / 3) ρ₁ u₁ p₁ ρ₂ u₂ p₂) (hne : u₂ ≠ u₁) :
    3 * u₁ / (u₁ - u₂)
      = 4 * machSq (5 / 3) ρ₁ u₁ p₁ / (machSq (5 / 3) ρ₁ u₁ p₁ - 1) := by
  have hγ : (1 : ℝ) < 5 / 3 := by norm_num
  have hM := h.machSq_pos hγ
  have hc := h.compression hγ hne
  have hu₂ := h.speed₂_pos.ne'
  set M := machSq (5 / 3) ρ₁ u₁ p₁
  have hd : (0 : ℝ) < (5 / 3 - 1) * M + 2 := by nlinarith
  rw [div_eq_div_iff hu₂ hd.ne'] at hc
  have hsub : u₁ - u₂ ≠ 0 := sub_ne_zero.2 hne.symm
  have hM1 : M - 1 ≠ 0 := by
    intro e
    apply hsub
    rw [sub_eq_zero.1 e] at hc
    linarith
  rw [div_eq_div_iff hsub hM1]
  linear_combination (-3 / 2 : ℝ) * hc

/-- **Strong shocks give `p⁻⁴`**: the index `4M²/(M²-1)`, here written with `M` for the square of
the Mach number, tends to `4` as it grows. A spectrum `f ∝ p⁻⁴` of particles with `E = pc` means a
number per energy `∝ E⁻²`, which this statement does not include. -/
theorem tendsto_spectralIndex_strong :
    Tendsto (fun M : ℝ => 4 * M / (M - 1)) atTop (𝓝 4) := by
  have h : Tendsto (fun M : ℝ => 4 + 4 * (M - 1)⁻¹) atTop (𝓝 (4 + 4 * 0)) :=
    ((tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (-1) tendsto_id)).const_mul 4).const_add 4
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with M hM
  have := (sub_pos.2 hM).ne'
  field_simp
  ring

end PhysicsMath.Astrophysics.CosmicRays
