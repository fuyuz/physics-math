module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import PhysicsMath.Astrophysics.AccretionDiscs.ThinDisc

/-!
# The steady accretion disc

A thin disc around a mass with `μ = G M` through which the gas flows inwards at the constant rate
`Ṁ`, with no torque at the inner edge `r₀`. The friction heats the disc, and the heat per area does
not depend on the viscosity.

## Physical assumptions
`SolvesThinDisc` (`ThinDisc.lean`) with Kepler's rotation and fields that do not depend on time.
The vanishing of the torque at the inner edge is a boundary condition (an input).

## Main definitions
- `IsSteadyDisc μ r₀ Mdot ν σ v`
- `viscousHeating ν σ Ω r = ν σ (r Ω')²`: the heat per area and time, both faces together

## Main results
- `exists_accretionRate`: the mass flux of a steady disc is constant
- `IsSteadyDisc.viscosity_mul_density`: **`ν σ = (Ṁ/3π)(1 - √(r₀/r))`**
- `isSteadyDisc_of_viscosity`: such a disc exists for every viscosity `ν > 0`
- `IsSteadyDisc.viscousHeating_eq`: **the heat `(3 μ Ṁ/4π r³)(1 - √(r₀/r))`**
- `IsSteadyDisc.luminosity`: **the disc radiates `μ Ṁ/(2 r₀)`**, half of the energy set free
- `IsSteadyDisc.tendsto_heating_div_release`: far outside it radiates three times the energy that
  is set free there
- `IsSteadyDisc.viscousHeating_lt_max`: the hottest place is `r = (49/36) r₀`
- `SolvesThinDisc.energy_balance`: heat = released energy + work of the torque

## Not covered
The structure of the boundary layer at the inner edge, and the transport of heat inwards.

## References
- N. I. Shakura, R. A. Sunyaev, *Black holes in binary systems. Observational appearance*,
  Astron. Astrophys. **24**, 337 (1973)
- D. Lynden-Bell, J. E. Pringle, *The evolution of viscous discs and the origin of the nebular
  variables*, Mon. Not. R. Astron. Soc. **168**, 603 (1974)
- J. E. Pringle, *Accretion discs in astrophysics*, Annu. Rev. Astron. Astrophys. **19**, 137 (1981)
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace PhysicsMath.Astrophysics.AccretionDiscs

/-- The **heat** `ν σ (r Ω')²` that the friction produces per area and time (both faces together).
-/
noncomputable def viscousHeating (ν σ Ω : ℝ → ℝ) (r : ℝ) : ℝ := ν r * σ r * (r * deriv Ω r) ^ 2

/-- A **steady disc** outside the inner edge `r₀`: a Keplerian thin disc with fields independent of
time, the inward mass flux `Mdot`, and no torque at the edge. -/
structure IsSteadyDisc (μ r₀ Mdot : ℝ) (ν σ v : ℝ → ℝ) : Prop where
  disc : SolvesThinDisc (keplerFrequency μ) (fun _ => ν) (fun _ => σ) (fun _ => v) univ (Ioi r₀)
  /-- The mass that crosses each circle inwards per time. -/
  accretion : ∀ r ∈ Ioi r₀, 2 * π * r * σ r * v r = -Mdot
  /-- The torque vanishes at the inner edge. -/
  torqueFree : Tendsto (fun r => ν r * σ r) (𝓝[>] r₀) (𝓝 0)

variable {μ r r₀ Mdot : ℝ} {ν σ v Ω : ℝ → ℝ}

/-- In a thin disc with fields independent of time the mass flux does not depend on the radius. -/
theorem exists_accretionRate
    (h : SolvesThinDisc Ω (fun _ => ν) (fun _ => σ) (fun _ => v) univ (Ioi r₀)) :
    ∃ Mdot, ∀ r ∈ Ioi r₀, 2 * π * r * σ r * v r = -Mdot := by
  have hd : ∀ r ∈ Ioi r₀, HasDerivAt (fun x => x * σ x * v x) 0 r := by
    intro r hr
    have hm := h.mass 0 (mem_univ _) r hr
    rw [deriv_const, zero_add] at hm
    exact (h.differentiable_massFlux 0 (mem_univ _) r hr).hasDerivAt.congr_deriv
      ((mul_eq_zero.1 hm).resolve_left (one_div_ne_zero (h.radius_pos r hr).ne'))
  obtain ⟨c, hc⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
    (convex_Ioi r₀).isPreconnected (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv)
  refine ⟨-(2 * π * c), fun r hr => ?_⟩
  rw [neg_neg, ← hc r hr]
  ring

private theorem nonneg_of_disc
    (h : SolvesThinDisc Ω (fun _ => ν) (fun _ => σ) (fun _ => v) univ (Ioi r₀)) : 0 ≤ r₀ := by
  by_contra hc
  exact lt_irrefl _ (h.radius_pos 0 (not_le.1 fun h' => hc h'))

theorem IsSteadyDisc.inner_nonneg (h : IsSteadyDisc μ r₀ Mdot ν σ v) : 0 ≤ r₀ :=
  nonneg_of_disc h.disc

/-- **The surface density of a steady disc**: `ν σ = (Ṁ/3π)(1 - √(r₀/r))`. -/
theorem IsSteadyDisc.viscosity_mul_density (h : IsSteadyDisc μ r₀ Mdot ν σ v) (hμ : 0 < μ)
    (hr : r₀ < r) : ν r * σ r = Mdot / (3 * π) * (1 - √(r₀ / r)) := by
  set g : ℝ → ℝ := fun x => √x * ν x * σ x - Mdot / (3 * π) * √x with hg
  have hd : ∀ x ∈ Ioi r₀, HasDerivAt g 0 x := by
    intro x hx
    have hx0 : 0 < x := h.disc.radius_pos x hx
    have hf := (h.disc.differentiable_kepler hμ (mem_univ 0) hx).hasDerivAt
    have hF := h.disc.kepler_massFlux hμ (mem_univ 0) hx
    refine (hf.sub ((hasDerivAt_sqrt hx0.ne').const_mul _)).congr_deriv ?_
    have hs : √x ≠ 0 := (sqrt_pos.2 hx0).ne'
    have ha := h.accretion x hx
    have hπ := pi_ne_zero
    generalize deriv (fun y => √y * ν y * σ y) x = D at hF ⊢
    field_simp
    linear_combination (-1) * ha + 2 * π * hF
  obtain ⟨c, hc⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
    (convex_Ioi r₀).isPreconnected (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv)
  have h0 := h.inner_nonneg
  have hlim : Tendsto g (𝓝[>] r₀) (𝓝 (√r₀ * 0 - Mdot / (3 * π) * √r₀)) := by
    have hs : Tendsto (fun x => √x) (𝓝[>] r₀) (𝓝 (√r₀)) :=
      continuous_sqrt.continuousAt.mono_left nhdsWithin_le_nhds
    refine ((hs.mul h.torqueFree).sub (hs.const_mul _)).congr fun x => ?_
    simp only [hg, mul_assoc]
  have hlim' : Tendsto g (𝓝[>] r₀) (𝓝 c) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx => (hc x hx).symm)
  have hcv := tendsto_nhds_unique hlim' hlim
  have hr0 : 0 < r := h0.trans_lt hr
  have hs : √r ≠ 0 := (sqrt_pos.2 hr0).ne'
  have e := hc r hr
  simp only [hg, hcv] at e
  rw [sqrt_div h0]
  have hπ := pi_ne_zero
  field_simp at e ⊢
  linear_combination e

/-- **A steady disc exists for every viscosity** `ν > 0`, with the density that the theorem above
requires. -/
theorem isSteadyDisc_of_viscosity (hμ : 0 < μ) (hr₀ : 0 < r₀) (hM : Mdot ≠ 0)
    (hν : ∀ r ∈ Ioi r₀, 0 < ν r) :
    let σ := fun r => Mdot / (3 * π) * (1 - √(r₀ / r)) / ν r
    IsSteadyDisc μ r₀ Mdot ν σ (fun r => -Mdot / (2 * π * r * σ r)) := by
  intro σ
  have hpos : ∀ r ∈ Ioi r₀, 0 < r := fun r hr => hr₀.trans hr
  have hf : ∀ x ∈ Ioi r₀, √x * ν x * σ x = Mdot / (3 * π) * (√x - √r₀) := by
    intro x hx
    have hs : √x ≠ 0 := (sqrt_pos.2 (hpos x hx)).ne'
    have hv := (hν x hx).ne'
    simp only [σ, sqrt_div hr₀.le]
    field_simp
  have hfe : ∀ x ∈ Ioi r₀, (fun y => √y * ν y * σ y)
      =ᶠ[𝓝 x] fun y => Mdot / (3 * π) * (√y - √r₀) := fun x hx =>
    eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) hf
  have hfd : ∀ x ∈ Ioi r₀,
      HasDerivAt (fun y => √y * ν y * σ y) (Mdot / (3 * π) * (1 / (2 * √x))) x := fun x hx =>
    (((hasDerivAt_sqrt (hpos x hx).ne').sub_const _).const_mul _).congr_of_eventuallyEq
      (hfe x hx)
  have hge : ∀ x ∈ Ioi r₀, (fun y => √y * deriv (fun z => √z * ν z * σ z) y)
      =ᶠ[𝓝 x] fun _ => Mdot / (6 * π) := by
    intro x hx
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    have hs : √y ≠ 0 := (sqrt_pos.2 (hpos y hy)).ne'
    rw [(hfd y hy).deriv]
    field_simp
    ring
  have hσ : ∀ r ∈ Ioi r₀, σ r ≠ 0 := by
    intro r hr
    have hr0 := hpos r hr
    have h1 : √(r₀ / r) < 1 := by
      rw [sqrt_lt' one_pos, one_pow, div_lt_one hr0]
      exact hr
    exact div_ne_zero (mul_ne_zero (div_ne_zero hM (by positivity)) (sub_pos.2 h1).ne')
      (hν r hr).ne'
  have hd := solvesThinDisc_of_diffusion (T := univ) (ν := fun _ => ν) (σ := fun _ => σ) hμ
    isOpen_Ioi hpos (fun _ _ => hσ) (fun _ _ _ _ => differentiableAt_const _)
    (fun _ _ x hx => (hfd x hx).differentiableAt)
    (fun _ _ x hx => (differentiableAt_const _).congr_of_eventuallyEq (hge x hx))
    (fun _ _ x hx => by rw [(hge x hx).deriv_eq, deriv_const, deriv_const, mul_zero])
  have hv : ∀ x ∈ Ioi r₀, -3 * √x * deriv (fun y => √y * ν y * σ y) x / (x * σ x)
      = -Mdot / (2 * π * x * σ x) := by
    intro x hx
    have hs : √x ≠ 0 := (sqrt_pos.2 (hpos x hx)).ne'
    have hx0 := (hpos x hx).ne'
    have := hσ x hx
    rw [(hfd x hx).deriv]
    field_simp
  have hFe : ∀ x ∈ Ioi r₀, (fun y => y * σ y *
        (-3 * √y * deriv (fun z => √z * ν z * σ z) y / (y * σ y)))
      =ᶠ[𝓝 x] fun y => y * σ y * (-Mdot / (2 * π * y * σ y)) := fun x hx =>
    eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy => by simp only [hv y hy]
  refine ⟨⟨hd.isOpen_radius, hd.radius_pos, hd.differentiable_rotation,
    hd.differentiable_density, fun t ht x hx => ?_, hd.differentiable_torque,
    fun t ht x hx => ?_, fun t ht x hx => ?_⟩, fun x hx => ?_, ?_⟩
  · exact (hd.differentiable_massFlux t ht x hx).congr_of_eventuallyEq (hFe x hx).symm
  · rw [← (hFe x hx).deriv_eq]
    exact hd.mass t ht x hx
  · have e : (fun y => y * σ y * (-Mdot / (2 * π * y * σ y)) * (y ^ 2 * keplerFrequency μ y))
        =ᶠ[𝓝 x] fun y => y * σ y *
          (-3 * √y * deriv (fun z => √z * ν z * σ z) y / (y * σ y))
          * (y ^ 2 * keplerFrequency μ y) :=
      (hFe x hx).symm.mul EventuallyEq.rfl
    rw [e.deriv_eq]
    exact hd.angularMomentum t ht x hx
  · have hx0 := (hpos x hx).ne'
    have := hσ x hx
    field_simp
  · have hlim : Tendsto (fun r => Mdot / (3 * π) * (1 - √(r₀ / r))) (𝓝[>] r₀) (𝓝 0) := by
      have hc : ContinuousAt (fun r => Mdot / (3 * π) * (1 - √(r₀ / r))) r₀ :=
        (continuousAt_const.sub
          (continuousAt_const.div continuousAt_id hr₀.ne').sqrt).const_mul _
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi r₀))
      simpa [div_self hr₀.ne'] using this
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun r hr => ?_)
    have := (hν r hr).ne'
    simp only [σ]
    field_simp

/-- **The heat of a steady disc** `(3 μ Ṁ/4π r³)(1 - √(r₀/r))` does not depend on the
viscosity. -/
theorem IsSteadyDisc.viscousHeating_eq (h : IsSteadyDisc μ r₀ Mdot ν σ v) (hμ : 0 < μ)
    (hr : r₀ < r) :
    viscousHeating ν σ (keplerFrequency μ) r
      = 3 * μ * Mdot / (4 * π * r ^ 3) * (1 - √(r₀ / r)) := by
  have hr0 : 0 < r := h.inner_nonneg.trans_lt hr
  rw [viscousHeating, h.viscosity_mul_density hμ hr,
    (hasDerivAt_keplerFrequency hμ.le hr0).deriv]
  have hs : √r ≠ 0 := (sqrt_pos.2 hr0).ne'
  have hπ := pi_ne_zero
  have hq := sq_sqrt hr0.le
  have hm := sq_sqrt hμ.le
  generalize √(r₀ / r) = a
  generalize √μ = m at hm ⊢
  generalize √r = q at hq hs ⊢
  subst hm hq
  field_simp
  ring

/-- **The luminosity of a steady disc** is `μ Ṁ/(2 r₀)`: half of the energy `μ Ṁ/r₀` that the gas
sets free on the way to the inner edge; the other half is the kinetic energy of the orbit. -/
theorem IsSteadyDisc.luminosity (h : IsSteadyDisc μ r₀ Mdot ν σ v) (hμ : 0 < μ) (hr₀ : 0 < r₀) :
    IntegrableOn (fun r => 2 * π * r * viscousHeating ν σ (keplerFrequency μ) r) (Ioi r₀) ∧
      ∫ r in Ioi r₀, 2 * π * r * viscousHeating ν σ (keplerFrequency μ) r
        = μ * Mdot / (2 * r₀) := by
  set F : ℝ → ℝ := fun r => 3 * μ * Mdot / 2 * (r ^ (-2 : ℝ) - √r₀ * r ^ (-(5 / 2) : ℝ))
    with hF
  have he : EqOn (fun r => 2 * π * r * viscousHeating ν σ (keplerFrequency μ) r) F (Ioi r₀) := by
    intro r (hr : r₀ < r)
    have hr0 : 0 < r := hr₀.trans hr
    have h2 : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
      rw [rpow_neg hr0.le, rpow_two]
    have h5 : r ^ (-(5 / 2) : ℝ) = (r ^ 2 * √r)⁻¹ := by
      rw [rpow_neg hr0.le, sqrt_eq_rpow, ← rpow_two, ← rpow_add hr0]
      norm_num
    have hs : √r ≠ 0 := (sqrt_pos.2 hr0).ne'
    have hπ := pi_ne_zero
    simp only [hF, h.viscousHeating_eq hμ hr, h2, h5, sqrt_div hr₀.le]
    field_simp
    ring
  have i2 := integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hr₀
  have i5 := integrableOn_Ioi_rpow_of_lt (show (-(5 / 2) : ℝ) < -1 by norm_num) hr₀
  have hi : IntegrableOn F (Ioi r₀) := (i2.sub (i5.const_mul _)).const_mul _
  refine ⟨hi.congr_fun he.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul,
    integral_sub i2 (i5.const_mul _), integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) hr₀, integral_Ioi_rpow_of_lt (by norm_num) hr₀]
  have e1 : r₀ ^ (-2 + 1 : ℝ) = r₀⁻¹ := by
    rw [show (-2 + 1 : ℝ) = -1 by norm_num, rpow_neg_one]
  have e2 : r₀ ^ (-(5 / 2) + 1 : ℝ) = (r₀ * √r₀)⁻¹ := by
    rw [show (-(5 / 2) + 1 : ℝ) = -(1 + 1 / 2) by norm_num, rpow_neg hr₀.le,
      rpow_add hr₀, rpow_one, sqrt_eq_rpow]
  have hs : √r₀ ≠ 0 := (sqrt_pos.2 hr₀).ne'
  rw [e1, e2]
  field_simp
  ring

/-- **Far outside, the disc radiates three times what is set free there**: the gas that moves from
`r + dr` to `r` sets free `Ṁ d(-μ/2r)`, and the ring radiates `2π r dr` times the heat. The
difference comes from further inside with the torque (`SolvesThinDisc.energy_balance`). -/
theorem IsSteadyDisc.tendsto_heating_div_release (h : IsSteadyDisc μ r₀ Mdot ν σ v) (hμ : 0 < μ)
    (hM : Mdot ≠ 0) :
    Tendsto (fun r => 2 * π * r * viscousHeating ν σ (keplerFrequency μ) r
      / (Mdot * deriv (fun x => -μ / (2 * x)) r)) atTop (𝓝 3) := by
  have hl : Tendsto (fun r => 3 * (1 - √(r₀ / r))) atTop (𝓝 (3 * (1 - √0))) :=
    ((tendsto_const_nhds.div_atTop tendsto_id).sqrt.const_sub 1).const_mul 3
  rw [sqrt_zero, sub_zero, mul_one] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop r₀] with r hr
  have hr0 : 0 < r := h.inner_nonneg.trans_lt hr
  have hd : deriv (fun x => -μ / (2 * x)) r = μ / (2 * r ^ 2) := by
    have hd := (hasDerivAt_const r (-μ)).div ((hasDerivAt_id' r).const_mul 2)
      (mul_ne_zero two_ne_zero hr0.ne')
    refine hd.deriv.trans ?_
    have := hr0.ne'
    field_simp
    ring
  have hπ := pi_ne_zero
  have hr0' := hr0.ne'
  have hμ0 := hμ.ne'
  rw [hd, h.viscousHeating_eq hμ hr]
  field_simp
  ring

/-- **The hottest place** of a steady disc is `r = (49/36) r₀`. -/
theorem IsSteadyDisc.viscousHeating_lt_max (h : IsSteadyDisc μ r₀ Mdot ν σ v) (hμ : 0 < μ)
    (hr₀ : 0 < r₀) (hM : 0 < Mdot) (hr : r₀ < r) (hne : r ≠ 49 / 36 * r₀) :
    viscousHeating ν σ (keplerFrequency μ) r
      < viscousHeating ν σ (keplerFrequency μ) (49 / 36 * r₀) := by
  have hr0 : 0 < r := hr₀.trans hr
  rw [h.viscousHeating_eq hμ hr, h.viscousHeating_eq hμ (by linarith)]
  have hs : √(r₀ / (49 / 36 * r₀)) = 6 / 7 := by
    rw [show r₀ / (49 / 36 * r₀) = (6 / 7) ^ 2 by field_simp; ring, sqrt_sq (by norm_num)]
  set x := √(r₀ / r) with hx
  have hx0 : 0 < x := sqrt_pos.2 (div_pos hr₀ hr0)
  have hxr : r = r₀ / x ^ 2 := by
    rw [hx, sq_sqrt (div_pos hr₀ hr0).le]
    field_simp
  have hx6 : x ≠ 6 / 7 := by
    intro e
    apply hne
    rw [hxr, e]
    ring
  have key : x ^ 6 * (1 - x) < (6 / 7) ^ 6 * (1 - 6 / 7) := by
    have hb := one_add_mul_le_pow (a := 6 / (7 * x) - 1)
      (by have : 0 < 6 / (7 * x) := by positivity
          linarith) 6
    rw [add_sub_cancel] at hb
    have hsq : 0 < (7 * x - 6) ^ 2 / (7 * x) :=
      div_pos (sq_pos_of_ne_zero fun e => hx6 (by linarith)) (by positivity)
    have he : 1 + ((6 : ℕ) : ℝ) * (6 / (7 * x) - 1) - (7 - 7 * x) = (7 * x - 6) ^ 2 / (7 * x) := by
      have := hx0.ne'
      push_cast
      field_simp
      ring
    have h7 : 7 - 7 * x < (6 / (7 * x)) ^ 6 := by linarith
    have h' := mul_lt_mul_of_pos_left h7 (pow_pos hx0 6)
    have e : x ^ 6 * (6 / (7 * x)) ^ 6 = (6 / 7) ^ 6 := by
      rw [← mul_pow]
      congr 1
      field_simp
    rw [e] at h'
    linarith
  have hC : 0 < 3 * μ * Mdot / (4 * π * r₀ ^ 3) := by positivity
  have e1 : 3 * μ * Mdot / (4 * π * r ^ 3) * (1 - x)
      = 3 * μ * Mdot / (4 * π * r₀ ^ 3) * (x ^ 6 * (1 - x)) := by
    rw [hxr]
    have := hx0.ne'
    field_simp
  have e2 : 3 * μ * Mdot / (4 * π * (49 / 36 * r₀) ^ 3) * (1 - 6 / 7)
      = 3 * μ * Mdot / (4 * π * r₀ ^ 3) * ((6 / 7) ^ 6 * (1 - 6 / 7)) := by
    field_simp
    ring
  rw [hs, e1, e2]
  exact mul_lt_mul_of_pos_left key hC

/-- **The balance of energy** of a steady thin disc with circular orbits `r Ω² = Φ'`: per radius,
the heat is the energy `Ṁ de/dr` set free by the inflow plus the divergence of the work
`2π r³ ν σ Ω' Ω` of the torque. -/
theorem SolvesThinDisc.energy_balance {Φ : ℝ → ℝ}
    (h : SolvesThinDisc Ω (fun _ => ν) (fun _ => σ) (fun _ => v) univ (Ioi r₀))
    (hM : ∀ r ∈ Ioi r₀, 2 * π * r * σ r * v r = -Mdot)
    (hΦ : ∀ r ∈ Ioi r₀, HasDerivAt Φ (r * Ω r ^ 2) r) (hr : r₀ < r) :
    2 * π * r * viscousHeating ν σ Ω r
      = Mdot * deriv (fun x => (x * Ω x) ^ 2 / 2 + Φ x) r
        + deriv (fun x => 2 * π * (x ^ 3 * ν x * σ x * deriv Ω x) * Ω x) r := by
  have hΩ := (h.differentiable_rotation r hr).hasDerivAt
  obtain ⟨he, hl⟩ := hasDerivAt_circularEnergy hΩ (hΦ r hr)
  have hG := (h.differentiable_torque 0 (mem_univ _) r hr).hasDerivAt
  have hf := h.massFlux_eq (mem_univ 0) hr
  rw [hl.deriv] at hf
  have hw : deriv (fun x => 2 * π * (x ^ 3 * ν x * σ x * deriv Ω x) * Ω x) r
      = 2 * π * deriv (fun x => x ^ 3 * ν x * σ x * deriv Ω x) r * Ω r
        + 2 * π * (r ^ 3 * ν r * σ r * deriv Ω r) * deriv Ω r :=
    ((hG.const_mul (2 * π)).mul hΩ).deriv
  rw [he.deriv, hw, ← hf, viscousHeating]
  linear_combination
    -(Ω r * (2 * r * Ω r + r ^ 2 * deriv Ω r)) * hM r hr

end PhysicsMath.Astrophysics.AccretionDiscs
