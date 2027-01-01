module

public import PhysicsMath.Astrophysics.RelativisticStars.FieldEquations
public import PhysicsMath.Mathematics.CubicMean

/-!
# The equation of Tolman, Oppenheimer and Volkoff

With the mass function `μ(r) = (κ/2) ∫₀^r ε s² ds`, a static fluid sphere that is regular at the
centre has `e^{-λ} = 1 - 2μ/r`,

`ν' = (2μ + κ p r³)/(r (r - 2μ))`, and `p' = -(ε + p) ν'/2`.

For `κ = 8πG/c⁴`, the constant that `General/NewtonianLimit.lean` finds, `μ = G m/c²` with the mass
`m(r) = ∫₀^r 4π s² ε/c² ds`, and the last equation is

`p' = -(G/c²) (ε + p) (m + 4π r³ p/c²) / (r² (1 - 2Gm/(c² r)))`.

`RelativisticStar` collects these equations for a star with a surface, with continuous `ε` and `p`.
`Buchdahl.lean` bounds the mass of such a star.

## Physical assumptions
- Einstein's equation, as in `FieldEquations.lean`.

## Inputs
A perfect fluid at rest. No equation of state is assumed.

## Main definitions
- `massFunction κ ε`, `potentialSlope κ ε p`
- `RelativisticStar κ`

## Main results
- `exp_neg_lam_eq_of_einstein`: regularity at the centre fixes `e^{-λ} = 1 - 2μ/r`
- `tov_of_einstein`, `einstein_of_tov`: Einstein's equation ↔ these equations
- `RelativisticStar.ofEinstein`: a solution of Einstein's equation with a surface is a star
- `RelativisticStar.hasDerivAt_pressure_units`: the equation with `G` and `c`

## Not covered
- The exterior, which is the Schwarzschild metric (`Relativity/BlackHoles/Birkhoff.lean`), and the
  matching conditions at the surface.
- The existence of solutions for a given equation of state.

## References
- R. C. Tolman, *Static solutions of Einstein's field equations for spheres of fluid*, Phys. Rev.
  **55**, 364 (1939)
- J. R. Oppenheimer, G. M. Volkoff, *On massive neutron cores*, Phys. Rev. **55**, 374 (1939)
-/

@[expose] public section

open scoped ContDiff Topology Real
open Filter Set MeasureTheory PhysicsMath.Mathematics
open PhysicsMath.Relativity.General PhysicsMath.Relativity.BlackHoles

namespace PhysicsMath.Astrophysics.RelativisticStars

variable {κ R r : ℝ} {ε p nu lam : ℝ → ℝ}

/-- The mass function `μ(r) = (κ/2) ∫₀^r ε s² ds`, a length. -/
noncomputable def massFunction (κ : ℝ) (ε : ℝ → ℝ) (r : ℝ) : ℝ :=
  κ / 2 * ∫ s in (0 : ℝ)..r, s ^ 2 * ε s

/-- `ν' = (2μ + κ p r³)/(r (r - 2μ))`. -/
noncomputable def potentialSlope (κ : ℝ) (ε p : ℝ → ℝ) (r : ℝ) : ℝ :=
  (2 * massFunction κ ε r + κ * p r * r ^ 3) / (r * (r - 2 * massFunction κ ε r))

@[simp]
theorem massFunction_zero (κ : ℝ) (ε : ℝ → ℝ) : massFunction κ ε 0 = 0 := by
  simp [massFunction]

theorem hasDerivAt_massFunction (hε : ContinuousOn ε (Icc 0 R)) (hr : r ∈ Ioo 0 R) :
    HasDerivAt (massFunction κ ε) (κ / 2 * (r ^ 2 * ε r)) r :=
  (hasDerivAt_integral_sq_mul hε hr).const_mul _

theorem continuousOn_massFunction (hε : ContinuousOn ε (Icc 0 R)) (hR : 0 ≤ R) :
    ContinuousOn (massFunction κ ε) (Icc 0 R) :=
  continuousOn_const.mul (continuousOn_integral_sq_mul hε hR)

/-! ### Einstein's equation -/

/-- **Regularity at the centre**: the first field equation, `(r (1 - e^{-λ}))' = κ ε r²`, and a
bounded `e^{-λ}` give `e^{-λ} = 1 - 2μ/r`. -/
theorem exp_neg_lam_eq_of_einstein (hε : ContinuousOn ε (Icc 0 R))
    (hlam : DifferentiableOn ℝ lam (Ioo 0 R)) (hbdd : ∃ C, ∀ r ∈ Ioo 0 R, Real.exp (-lam r) ≤ C)
    (h : ∀ r ∈ Ioo 0 R,
      Real.exp (-lam r) * deriv lam r / r + (1 - Real.exp (-lam r)) / r ^ 2 = κ * ε r)
    (hr : r ∈ Ioo 0 R) : Real.exp (-lam r) = 1 - 2 * massFunction κ ε r / r := by
  have hR : 0 < R := hr.1.trans hr.2
  set F : ℝ → ℝ := fun r => r * (1 - Real.exp (-lam r)) - 2 * massFunction κ ε r with hF
  have hd : ∀ t ∈ Ioo 0 R, HasDerivAt F 0 t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have hL := ((hlam t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
    refine (((hasDerivAt_id t).fun_mul (hL.fun_neg.exp.const_sub 1)).fun_sub
      ((hasDerivAt_massFunction hε ht).const_mul 2)).congr_deriv ?_
    have h1 := h t ht
    field_simp at h1
    simp only [id_eq]
    linear_combination h1
  have hconst : ∀ t ∈ Ioo 0 R, F t = F r := fun t ht =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hd u hu).deriv) ht hr
  have hlim : Tendsto F (𝓝[Ioo 0 R] 0) (𝓝 0) := by
    obtain ⟨C, hC⟩ := hbdd
    have h1 : Tendsto (fun t => t * (1 - Real.exp (-lam t))) (𝓝[Ioo 0 R] 0) (𝓝 0) := by
      have h2 : Tendsto (fun t : ℝ => t * (1 + C)) (𝓝[Ioo 0 R] 0) (𝓝 0) := by
        have h : Continuous fun t : ℝ => t * (1 + C) := by fun_prop
        simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht.1]
      refine mul_le_mul_of_nonneg_left (abs_le.2 ?_) ht.1.le
      have := hC t ht
      have := Real.exp_pos (-lam t)
      exact ⟨by linarith, by linarith⟩
    have h3 : Tendsto (massFunction κ ε) (𝓝[Ioo 0 R] 0) (𝓝 0) := by
      have h := (continuousOn_massFunction (κ := κ) hε hR.le 0 (left_mem_Icc.2 hR.le)).mono
        (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := R))
      simpa [ContinuousWithinAt] using h
    simpa [hF] using h1.sub (h3.const_mul 2)
  have : (𝓝[Ioo 0 R] (0 : ℝ)).NeBot := left_nhdsWithin_Ioo_neBot hR
  have h0 : F r = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hconst t ht).symm
  have hr0 : r ≠ 0 := hr.1.ne'
  simp only [hF] at h0
  field_simp
  linear_combination -h0

/-- With `e^{-λ} = 1 - 2μ/r` the second field equation is `ν' = (2μ + κpr³)/(r (r - 2μ))`. -/
private theorem second_iff {s d : ℝ} (hr : r ≠ 0) (hs : r - 2 * massFunction κ ε r ≠ 0)
    (h : s = 1 - 2 * massFunction κ ε r / r) :
    s * (d / r + 1 / r ^ 2) - 1 / r ^ 2 = κ * p r ↔ d = potentialSlope κ ε p r := by
  have key : s * (d / r + 1 / r ^ 2) - 1 / r ^ 2 - κ * p r
      = (r - 2 * massFunction κ ε r) / r ^ 2 * (d - potentialSlope κ ε p r) := by
    rw [h, potentialSlope]
    field_simp
    ring
  rw [← sub_eq_zero, key, mul_eq_zero, sub_eq_zero (a := d)]
  exact or_iff_right (div_ne_zero hs (pow_ne_zero 2 hr))

private theorem sub_massFunction_pos {s : ℝ} (hr : 0 < r)
    (h : s = 1 - 2 * massFunction κ ε r / r) (hs : 0 < s) :
    0 < r - 2 * massFunction κ ε r := by
  have e : r - 2 * massFunction κ ε r = r * s := by
    rw [h]
    field_simp
  rw [e]
  exact mul_pos hr hs

variable {hpos : ∀ r ∈ Ioo 0 R, 0 < r} {hnu : ContDiffOn ℝ ∞ nu (Ioo 0 R)}
  {hlam : ContDiffOn ℝ ∞ lam (Ioo 0 R)}

/-- **The equations of Tolman, Oppenheimer and Volkoff** from Einstein's equation, for a fluid
sphere with a bounded `e^{-λ}`. -/
theorem tov_of_einstein (hκ : κ ≠ 0) (hε : ContinuousOn ε (Icc 0 R))
    (hbdd : ∃ C, ∀ r ∈ Ioo 0 R, Real.exp (-lam r) ≤ C)
    (h : SatisfiesEinsteinEquation
      (sphericalMetric (staticProfile (Ioo 0 R) isOpen_Ioo hpos nu lam hnu hlam)) 0 κ
      (staticFluid (staticProfile (Ioo 0 R) isOpen_Ioo hpos nu lam hnu hlam) ε p))
    (hr : r ∈ Ioo 0 R) :
    Real.exp (-lam r) = 1 - 2 * massFunction κ ε r / r ∧
      HasDerivAt nu (potentialSlope κ ε p r) r ∧
      HasDerivAt p (-(ε r + p r) * potentialSlope κ ε p r / 2) r := by
  rw [satisfiesEinsteinEquation_staticFluid_iff hκ] at h
  have hm := exp_neg_lam_eq_of_einstein hε (hlam.differentiableOn (by simp)) hbdd
    (fun s hs => (h s hs).1) hr
  have hr0 : r ≠ 0 := hr.1.ne'
  have hs := (sub_massFunction_pos hr.1 hm (Real.exp_pos _)).ne'
  have hd := (second_iff (p := p) hr0 hs hm).1 (h r hr).2.1
  have hN := ((hnu.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
  exact ⟨hm, hN.congr_deriv hd, hd ▸ (h r hr).2.2⟩

/-- The converse: these equations solve Einstein's equation. -/
theorem einstein_of_tov (hκ : κ ≠ 0) (hε : ContinuousOn ε (Icc 0 R))
    (hm : ∀ r ∈ Ioo 0 R, Real.exp (-lam r) = 1 - 2 * massFunction κ ε r / r)
    (hN : ∀ r ∈ Ioo 0 R, HasDerivAt nu (potentialSlope κ ε p r) r)
    (hP : ∀ r ∈ Ioo 0 R, HasDerivAt p (-(ε r + p r) * potentialSlope κ ε p r / 2) r) :
    SatisfiesEinsteinEquation
      (sphericalMetric (staticProfile (Ioo 0 R) isOpen_Ioo hpos nu lam hnu hlam)) 0 κ
      (staticFluid (staticProfile (Ioo 0 R) isOpen_Ioo hpos nu lam hnu hlam) ε p) := by
  rw [satisfiesEinsteinEquation_staticFluid_iff hκ]
  intro r hr
  have hr0 : r ≠ 0 := hr.1.ne'
  have hs := (sub_massFunction_pos hr.1 (hm r hr) (Real.exp_pos _)).ne'
  refine ⟨?_, ?_, ?_⟩
  · -- differentiate `e^{-λ} = 1 - 2μ/r`
    have hL := ((hlam.differentiableOn (by simp)).differentiableAt
      (isOpen_Ioo.mem_nhds hr)).hasDerivAt
    have h1 : HasDerivAt (fun t => 1 - 2 * massFunction κ ε t / t)
        (Real.exp (-lam r) * -deriv lam r) r :=
      hL.fun_neg.exp.congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun t ht => (hm t ht).symm)
    have h2 := (((hasDerivAt_massFunction (κ := κ) hε hr).const_mul 2).fun_div
      (hasDerivAt_id r) hr0).const_sub 1
    have h3 := h1.unique h2
    simp only [id_eq] at h3
    have e : Real.exp (-lam r) * deriv lam r
        = (2 * (κ / 2 * (r ^ 2 * ε r)) * r - 2 * massFunction κ ε r * 1) / r ^ 2 := by
      linear_combination -h3
    rw [e, hm r hr]
    field_simp
    ring
  · rw [(hN r hr).deriv]
    exact (second_iff hr0 hs (hm r hr)).2 rfl
  · rw [(hN r hr).deriv]
    exact hP r hr

/-! ### Stars -/

/-- A static star of an ideal fluid in general relativity with its surface at the radius `R`.
There is no point mass at the centre, `μ(0) = 0`; that `ν` stays finite there is not asked. -/
structure RelativisticStar (κ : ℝ) where
  /-- The radius of the surface, the area of which is `4π R²`. -/
  R : ℝ
  R_pos : 0 < R
  /-- The energy density `ε(r)` in the rest frame of the fluid. -/
  energyDensity : ℝ → ℝ
  /-- The pressure `p(r)`. -/
  pressure : ℝ → ℝ
  /-- `ν(r)`, with `g_tt = e^ν`. -/
  nu : ℝ → ℝ
  continuousOn_energyDensity : ContinuousOn energyDensity (Icc 0 R)
  continuousOn_pressure : ContinuousOn pressure (Ioc 0 R)
  continuousOn_nu : ContinuousOn nu (Ioc 0 R)
  /-- `2μ < r`: no sphere lies inside its Schwarzschild radius, `e^{-λ} = 1 - 2μ/r > 0`. -/
  two_mul_mass_lt : ∀ r ∈ Ioc 0 R, 2 * massFunction κ energyDensity r < r
  /-- The pressure vanishes at the surface. -/
  pressure_surface : pressure R = 0
  /-- The `rr` component of Einstein's equation. -/
  hasDerivAt_nu : ∀ r ∈ Ioo 0 R, HasDerivAt nu (potentialSlope κ energyDensity pressure r) r
  /-- The balance of forces. -/
  hasDerivAt_pressure : ∀ r ∈ Ioo 0 R, HasDerivAt pressure
    (-(energyDensity r + pressure r) * potentialSlope κ energyDensity pressure r / 2) r

namespace RelativisticStar

/-- A solution of Einstein's equation with a bounded `e^{-λ}`, a surface where the pressure
vanishes and `2μ < R` there is a star. Inside, `2μ < r` follows from the signature of the metric. -/
noncomputable def ofEinstein (hκ : κ ≠ 0) (hR : 0 < R) (hε : ContinuousOn ε (Icc 0 R))
    (hpc : ContinuousOn p (Ioc 0 R)) (hnc : ContinuousOn nu (Ioc 0 R))
    (hbdd : ∃ C, ∀ r ∈ Ioo 0 R, Real.exp (-lam r) ≤ C) (hpR : p R = 0)
    (hsurf : 2 * massFunction κ ε R < R)
    (h : SatisfiesEinsteinEquation
      (sphericalMetric (staticProfile (Ioo 0 R) isOpen_Ioo hpos nu lam hnu hlam)) 0 κ
      (staticFluid (staticProfile (Ioo 0 R) isOpen_Ioo hpos nu lam hnu hlam) ε p)) :
    RelativisticStar κ where
  R := R
  R_pos := hR
  energyDensity := ε
  pressure := p
  nu := nu
  continuousOn_energyDensity := hε
  continuousOn_pressure := hpc
  continuousOn_nu := hnc
  two_mul_mass_lt r hr := by
    rcases hr.2.eq_or_lt with rfl | hrR
    · exact hsurf
    have hm := (tov_of_einstein hκ hε hbdd h ⟨hr.1, hrR⟩).1
    exact sub_pos.1 (sub_massFunction_pos hr.1 hm (Real.exp_pos _))
  pressure_surface := hpR
  hasDerivAt_nu _ hr := (tov_of_einstein hκ hε hbdd h hr).2.1
  hasDerivAt_pressure _ hr := (tov_of_einstein hκ hε hbdd h hr).2.2

/-- **The equation of Tolman, Oppenheimer and Volkoff**, for `κ = 8πG/c⁴` and the mass
`m(r) = ∫₀^r 4π s² ε/c² ds`:
`p' = -(G/c²) (ε + p) (m + 4π r³ p/c²) / (r² (1 - 2Gm/(c² r)))`. -/
theorem hasDerivAt_pressure_units {G c : ℝ} (hc : c ≠ 0)
    (s : RelativisticStar (8 * π * G / c ^ 4)) (hr : r ∈ Ioo 0 s.R) :
    HasDerivAt s.pressure
      (-(G / c ^ 2) * (s.energyDensity r + s.pressure r)
        * ((∫ t in (0 : ℝ)..r, 4 * π * t ^ 2 * (s.energyDensity t / c ^ 2))
          + 4 * π * r ^ 3 * s.pressure r / c ^ 2)
        / (r ^ 2 * (1 - 2 * G
          * (∫ t in (0 : ℝ)..r, 4 * π * t ^ 2 * (s.energyDensity t / c ^ 2))
            / (c ^ 2 * r)))) r := by
  set m := ∫ t in (0 : ℝ)..r, 4 * π * t ^ 2 * (s.energyDensity t / c ^ 2) with hm
  have hμ : massFunction (8 * π * G / c ^ 4) s.energyDensity r = G * m / c ^ 2 := by
    have e : m = 4 * π / c ^ 2 * ∫ t in (0 : ℝ)..r, t ^ 2 * s.energyDensity t := by
      rw [hm, ← intervalIntegral.integral_const_mul]
      congr 1
      funext t
      ring
    rw [massFunction, e]
    field_simp
    ring
  refine (s.hasDerivAt_pressure r hr).congr_deriv ?_
  have hr0 : r ≠ 0 := hr.1.ne'
  have h2 := s.two_mul_mass_lt r (Ioo_subset_Ioc_self hr)
  rw [hμ] at h2
  have h3 : r - 2 * (G * m / c ^ 2) ≠ 0 := (sub_pos.2 h2).ne'
  have h4 : c ^ 2 * r - 2 * G * m ≠ 0 := by
    have e : c ^ 2 * r - 2 * G * m = c ^ 2 * (r - 2 * (G * m / c ^ 2)) := by
      field_simp
    rw [e]
    exact mul_ne_zero (pow_ne_zero 2 hc) h3
  have e : 1 - 2 * G * m / (c ^ 2 * r) = (r - 2 * (G * m / c ^ 2)) / r := by
    field_simp
  rw [e, potentialSlope, hμ]
  field_simp
  ring

end RelativisticStar

end PhysicsMath.Astrophysics.RelativisticStars
