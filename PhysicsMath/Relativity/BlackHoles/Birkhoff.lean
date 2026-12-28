module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.PseudoRiemannian.CoordinateChange
public import PhysicsMath.Relativity.BlackHoles.SphericalMetric
public import PhysicsMath.Relativity.General.Examples.Schwarzschild

/-!
# Birkhoff's theorem

A spherically symmetric solution of the vacuum Einstein equation is static: it is the Schwarzschild
metric. For the metrics

`ds² = e^{ν(t,r)} dt² - e^{λ(t,r)} dr² - r² (dθ² + sin² θ dφ²)`

on `t ∈ I`, `r ∈ J`, with intervals `I` and `J`, the vacuum equation holds exactly if `∂_t λ = 0`,
`e^{-λ} = 1 - r_s / r` with a constant `r_s`, and `ν = -λ + f(t)`. In the time `τ` with
`dτ/dt = e^{f/2}` the metric is the Schwarzschild metric. So the field outside a spherical star does
not change even if the star pulsates radially: there are no spherical gravitational waves.

The constant `r_s` may be negative (or zero, flat space). No hypothesis excludes this: that
`r_s = 2 G M / c²` with a positive mass needs information about the source.

## Physical assumptions
- Einstein's equation, `SatisfiesEinsteinEquation`, which follows from stationary action
  (`General/Action/StationaryAction.lean`), in the vacuum with `Λ = 0`.

The form of the metric is an assumption about the chart, not derived from spherical symmetry: the
coordinates are such that the spheres have the area `4 π r²`, no term `dt dr` occurs, `dt` is
timelike and `dr` is spacelike. In particular the region inside a horizon is not covered.

## Main results
- `hasDerivAt_lam_time`: `∂_t λ = 0`
- `birkhoff`: the form of `ν` and `λ`
- `vacuum_iff`: the converse holds too
- `birkhoff_schwarzschild`: the metric is the Schwarzschild metric in another time coordinate
- `birkhoff_pullback`: for `r_s ≥ 0`, it is the pullback of `schwarzschildMetric`

## Not covered
That every spherically symmetric spacetime has coordinates of this form, the interior of black
holes, the maximal extension, a cosmological constant and electric charge.

## References
- G. D. Birkhoff, *Relativity and Modern Physics* (1923)
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §100
-/

@[expose] public section

open scoped ContDiff Topology Matrix Interval
open Filter MeasureTheory PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.BlackHoles

variable (P : SphericalProfile) {y : Fin 4 → ℝ} {t r : ℝ}

/-- The event with the coordinates `(t, r, π/2, 0)`. -/
private noncomputable def equatorPoint (t r : ℝ) : Fin 4 → ℝ := ![t, r, Real.pi / 2, 0]

private theorem equatorPoint_mem (ht : t ∈ P.times) (hr : r ∈ P.radii) :
    equatorPoint t r ∈ P.domain :=
  ⟨ht, hr, half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩

/-- The partial derivative along the coordinate line through `y`. -/
private theorem hasDerivAt_update_comp {F : (Fin 4 → ℝ) → ℝ} (hF : DifferentiableAt ℝ F y)
    (i : Fin 4) :
    HasDerivAt (fun s => F (Function.update y i s)) (partialDeriv i F y) (y i) := by
  have h : HasFDerivAt F (fderiv ℝ F y) (Function.update y i (y i)) := by
    rw [Function.update_eq_self]
    exact hF.hasFDerivAt
  exact h.comp_hasDerivAt (y i) (hasDerivAt_update y i (y i))

/-- `∂_t F(t, r)` is the partial derivative with respect to the coordinate `0`. -/
private theorem hasDerivAt_time {F : ℝ → ℝ → ℝ}
    (hF : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => F (z 0) (z 1)) (equatorPoint t r)) :
    HasDerivAt (fun s => F s r)
      (partialDeriv 0 (fun z => F (z 0) (z 1)) (equatorPoint t r)) t := by
  have h := hasDerivAt_update_comp hF 0
  simpa [equatorPoint] using h

/-- `∂_r F(t, r)` is the partial derivative with respect to the coordinate `1`. -/
private theorem hasDerivAt_radius {F : ℝ → ℝ → ℝ}
    (hF : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => F (z 0) (z 1)) (equatorPoint t r)) :
    HasDerivAt (fun s => F t s)
      (partialDeriv 1 (fun z => F (z 0) (z 1)) (equatorPoint t r)) r := by
  have h := hasDerivAt_update_comp hF 1
  simpa [equatorPoint] using h

/-! ### The vacuum equation implies the Schwarzschild form -/

/-- The content of the vacuum equation at a point: `∂_t λ = 0`, `∂_r (ν + λ) = 0` and
`∂_r (r e^{-λ}) = 1`. -/
private theorem vacuum_equations (h : ∀ y ∈ P.domain, (sphericalMetric P).ricci y = 0)
    (hy : y ∈ P.domain) :
    partialDeriv 0 P.radialExponent y = 0
      ∧ partialDeriv 1 P.timeExponent y + partialDeriv 1 P.radialExponent y = 0
      ∧ 1 + Real.exp (-P.radialExponent y) * (y 1 * partialDeriv 1 P.radialExponent y - 1)
        = 0 := by
  have hr : y 1 ≠ 0 := (P.radii_pos _ hy.2.1).ne'
  have hqt : ∀ z ∈ P.domain, partialDeriv 0 P.radialExponent z = 0 := fun z hz => by
    have h01 := congrFun (congrFun (h z hz) 0) 1
    rw [ricci_sphericalMetric P hz] at h01
    have h2 : partialDeriv 0 P.radialExponent z / z 1 = 0 := by simpa using h01
    exact (div_eq_zero_iff.1 h2).resolve_right (P.radii_pos _ hz.2.1).ne'
  have hqtt : partialDeriv 0 (partialDeriv 0 P.radialExponent) y = 0 := by
    have h0 : partialDeriv 0 P.radialExponent =ᶠ[𝓝 y] fun _ => 0 :=
      Filter.eventually_of_mem (P.isOpen_domain.mem_nhds hy) hqt
    rw [partialDeriv_congr h0, partialDeriv_const]
  have hE := (Real.exp_pos (P.timeExponent y - P.radialExponent y)).ne'
  have h00 := congrFun (congrFun (h y hy) 0) 0
  have h11 := congrFun (congrFun (h y hy) 1) 1
  have h22 := congrFun (congrFun (h y hy) 2) 2
  rw [ricci_sphericalMetric P hy] at h00 h11 h22
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.cons_val_fin_one, Matrix.zero_apply, hqt y hy, hqtt, zero_div,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, sub_zero]
    at h00 h11 h22
  have hA := (mul_eq_zero.1 h00).resolve_left hE
  rw [hA, neg_zero, zero_add, div_eq_zero_iff] at h11
  have hsum := h11.resolve_right hr
  refine ⟨hqt y hy, hsum, ?_⟩
  have hp : partialDeriv 1 P.timeExponent y = -partialDeriv 1 P.radialExponent y := by
    linear_combination hsum
  rw [hp] at h22
  linear_combination h22

/-- In the vacuum `λ` does not depend on the time: `∂_t λ = 0`. -/
theorem hasDerivAt_lam_time (h : ∀ y ∈ P.domain, (sphericalMetric P).ricci y = 0)
    (ht : t ∈ P.times) (hr : r ∈ P.radii) : HasDerivAt (fun s => P.lam s r) 0 t := by
  have hy := equatorPoint_mem P ht hr
  have hd := hasDerivAt_time (F := P.lam)
    (differentiableAt_of_smooth (P.smooth_radialExponent hy))
  exact hd.congr_deriv (vacuum_equations P h hy).1

/-- **Birkhoff's theorem**: a vacuum solution has `e^{-λ} = 1 - r_s/r` with a constant `r_s`, and
`ν = -λ + f(t)`. -/
theorem birkhoff (hI : IsPreconnected P.times) (hJ : IsPreconnected P.radii)
    (h : ∀ y ∈ P.domain, (sphericalMetric P).ricci y = 0) :
    ∃ rs : ℝ, ∃ f : ℝ → ℝ, ContDiffOn ℝ ∞ f P.times ∧ ∀ t ∈ P.times, ∀ r ∈ P.radii,
      Real.exp (-P.lam t r) = 1 - rs / r ∧ P.nu t r = -P.lam t r + f t := by
  rcases P.radii.eq_empty_or_nonempty with hJ0 | ⟨r₀, hr₀⟩
  · exact ⟨0, fun _ => 0, contDiffOn_const, fun t _ r hr => by simp [hJ0] at hr⟩
  rcases P.times.eq_empty_or_nonempty with hI0 | ⟨t₀, ht₀⟩
  · exact ⟨0, fun _ => 0, contDiffOn_const, fun t ht => by simp [hI0] at ht⟩
  -- the derivatives in `t` and `r`
  have hlt : ∀ t ∈ P.times, ∀ r ∈ P.radii, HasDerivAt (fun s => P.lam s r) 0 t :=
    fun t ht r hr => hasDerivAt_lam_time P h ht hr
  have hlr : ∀ t ∈ P.times, ∀ r ∈ P.radii, ∃ p q : ℝ,
      HasDerivAt (fun s => P.nu t s) p r ∧ HasDerivAt (fun s => P.lam t s) q r ∧ p + q = 0
        ∧ 1 + Real.exp (-P.lam t r) * (r * q - 1) = 0 := fun t ht r hr => by
    have hy := equatorPoint_mem P ht hr
    exact ⟨_, _, hasDerivAt_radius (F := P.nu)
        (differentiableAt_of_smooth (P.smooth_timeExponent hy)),
      hasDerivAt_radius (F := P.lam)
        (differentiableAt_of_smooth (P.smooth_radialExponent hy)),
      (vacuum_equations P h hy).2.1, (vacuum_equations P h hy).2.2⟩
  -- `r (1 - e^{-λ})` is constant
  set m : ℝ → ℝ → ℝ := fun t r => r * (1 - Real.exp (-P.lam t r)) with hm
  have hmr : ∀ t ∈ P.times, ∀ r ∈ P.radii, HasDerivAt (fun s => m t s) 0 r :=
    fun t ht r hr => by
      obtain ⟨p, q, -, hq, -, he⟩ := hlr t ht r hr
      refine ((hasDerivAt_id r).fun_mul (hq.fun_neg.exp.const_sub 1)).congr_deriv ?_
      simp only [id_eq]
      linear_combination he
  have hmt : ∀ t ∈ P.times, HasDerivAt (fun s => m s r₀) 0 t := fun t ht => by
    refine (((hlt t ht r₀ hr₀).fun_neg.exp.const_sub 1).const_mul r₀).congr_deriv ?_
    ring
  have hmconst : ∀ t ∈ P.times, ∀ r ∈ P.radii, m t r = m t₀ r₀ := fun t ht r hr => by
    have h1 : m t r = m t r₀ := P.isOpen_radii.is_const_of_deriv_eq_zero hJ
      (fun s hs => (hmr t ht s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hmr t ht s hs).deriv) hr hr₀
    have h2 : m t r₀ = m t₀ r₀ :=
      P.isOpen_times.is_const_of_deriv_eq_zero (f := fun s => m s r₀) hI
        (fun s hs => (hmt s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => (hmt s hs).deriv) ht ht₀
    rw [h1, h2]
  -- `ν + λ` depends on `t` only
  have hsum : ∀ t ∈ P.times, ∀ r ∈ P.radii,
      P.nu t r + P.lam t r = P.nu t r₀ + P.lam t r₀ := fun t ht r hr => by
    have hd : ∀ s ∈ P.radii, HasDerivAt (fun u => P.nu t u + P.lam t u) 0 s := fun s hs => by
      obtain ⟨p, q, hp, hq, hpq, -⟩ := hlr t ht s hs
      exact (hp.add hq).congr_deriv hpq
    exact P.isOpen_radii.is_const_of_deriv_eq_zero (f := fun u => P.nu t u + P.lam t u) hJ
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hd s hs).deriv) hr hr₀
  have hsm : ContDiffOn ℝ ∞ (fun t => P.nu t r₀ + P.lam t r₀) P.times := by
    have hline : ContDiffOn ℝ ∞ (fun t : ℝ => (t, r₀)) P.times :=
      contDiffOn_id.prodMk contDiffOn_const
    have hmaps : Set.MapsTo (fun t : ℝ => (t, r₀)) P.times (P.times ×ˢ P.radii) :=
      fun t ht => Set.mk_mem_prod ht hr₀
    exact (P.smooth_nu.comp hline hmaps).add (P.smooth_lam.comp hline hmaps)
  refine ⟨m t₀ r₀, fun t => P.nu t r₀ + P.lam t r₀, hsm, fun t ht r hr => ⟨?_, ?_⟩⟩
  · have hr0 : r ≠ 0 := (P.radii_pos r hr).ne'
    rw [← hmconst t ht r hr, hm]
    field_simp
    ring
  · linear_combination hsum t ht r hr

/-! ### The converse -/

/-- The derivatives of the exponents of a metric of the Schwarzschild form. -/
private theorem exponent_derivatives {rs : ℝ} {f : ℝ → ℝ}
    (h : ∀ t ∈ P.times, ∀ r ∈ P.radii,
      Real.exp (-P.lam t r) = 1 - rs / r ∧ P.nu t r = -P.lam t r + f t)
    (hy : y ∈ P.domain) :
    partialDeriv 0 P.radialExponent y = 0
      ∧ partialDeriv 1 P.radialExponent y = -(rs / (y 1 * (y 1 - rs)))
      ∧ partialDeriv 1 P.timeExponent y = rs / (y 1 * (y 1 - rs)) := by
  have hr : y 1 ≠ 0 := (P.radii_pos _ hy.2.1).ne'
  have hpos : 0 < 1 - rs / y 1 := (h _ hy.1 _ hy.2.1).1 ▸ Real.exp_pos _
  have hrs : y 1 - rs ≠ 0 := fun h0 => hpos.ne' (by rw [one_sub_div hr, h0, zero_div])
  have hΛ : P.radialExponent =ᶠ[𝓝 y] fun z => -Real.log (1 - rs / z 1) := by
    filter_upwards [P.isOpen_domain.mem_nhds hy] with z hz
    rw [← (h _ hz.1 _ hz.2.1).1, Real.log_exp, neg_neg, SphericalProfile.radialExponent]
  have hF : HasDerivAt (fun s => -Real.log (1 - rs / s)) (-(rs / (y 1 * (y 1 - rs)))) (y 1) := by
    have h1 : HasDerivAt (fun s => 1 - rs / s) (rs / y 1 ^ 2) (y 1) := by
      refine (((hasDerivAt_inv hr).const_mul rs).const_sub 1).congr_deriv ?_
      field_simp
    refine (h1.log hpos.ne').neg.congr_deriv ?_
    rw [one_sub_div hr]
    field_simp
  have hq : ∀ c, partialDeriv c P.radialExponent y
      = if c = 1 then -(rs / (y 1 * (y 1 - rs))) else 0 := fun c => by
    rw [partialDeriv_congr hΛ, partialDeriv_coord (F := fun s => -Real.log (1 - rs / s)) hF]
  have hN := differentiableAt_of_smooth (P.smooth_timeExponent hy)
  have hΛd := differentiableAt_of_smooth (P.smooth_radialExponent hy)
  -- `ν + λ = f(t)` does not change along the radial line
  have hsum : partialDeriv 1 (fun z => P.timeExponent z + P.radialExponent z) y = 0 := by
    have h1 := hasDerivAt_update_comp (hN.fun_add hΛd) 1
    have h2 : (fun s => P.timeExponent (Function.update y 1 s)
          + P.radialExponent (Function.update y 1 s)) =ᶠ[𝓝 (y 1)] fun _ => f (y 0) := by
      filter_upwards [P.isOpen_radii.mem_nhds hy.2.1] with s hs
      have h3 := (h _ hy.1 s hs).2
      simp only [SphericalProfile.timeExponent, SphericalProfile.radialExponent,
        Function.update_self, Function.update_of_ne (show (0 : Fin 4) ≠ 1 by decide)]
      linear_combination h3
    exact h1.unique ((hasDerivAt_const (y 1) (f (y 0))).congr_of_eventuallyEq h2)
  rw [partialDeriv_add hN hΛd] at hsum
  refine ⟨by simp [hq], by simp [hq], ?_⟩
  rw [hq 1, ite_eq_left rfl] at hsum
  linear_combination hsum

/-- A metric of the Schwarzschild form solves the vacuum equation. -/
theorem ricci_eq_zero_of_schwarzschild_form {rs : ℝ} {f : ℝ → ℝ}
    (h : ∀ t ∈ P.times, ∀ r ∈ P.radii,
      Real.exp (-P.lam t r) = 1 - rs / r ∧ P.nu t r = -P.lam t r + f t)
    (hy : y ∈ P.domain) : (sphericalMetric P).ricci y = 0 := by
  have hr : y 1 ≠ 0 := (P.radii_pos _ hy.2.1).ne'
  have hpos : 0 < 1 - rs / y 1 := (h _ hy.1 _ hy.2.1).1 ▸ Real.exp_pos _
  have hrs : y 1 - rs ≠ 0 := fun h0 => hpos.ne' (by rw [one_sub_div hr, h0, zero_div])
  obtain ⟨hqt, hqr, hpr⟩ := exponent_derivatives P h hy
  have hqtt : partialDeriv 0 (partialDeriv 0 P.radialExponent) y = 0 := by
    have h0 : partialDeriv 0 P.radialExponent =ᶠ[𝓝 y] fun _ => 0 :=
      Filter.eventually_of_mem (P.isOpen_domain.mem_nhds hy)
        fun z hz => (exponent_derivatives P h hz).1
    rw [partialDeriv_congr h0, partialDeriv_const]
  have hprr : partialDeriv 1 (partialDeriv 1 P.timeExponent) y
      = -(rs * (2 * y 1 - rs)) / (y 1 ^ 2 * (y 1 - rs) ^ 2) := by
    have h0 : partialDeriv 1 P.timeExponent =ᶠ[𝓝 y] fun z => rs / (z 1 * (z 1 - rs)) :=
      Filter.eventually_of_mem (P.isOpen_domain.mem_nhds hy)
        fun z hz => (exponent_derivatives P h hz).2.2
    have hF : HasDerivAt (fun s => rs / (s * (s - rs)))
        (-(rs * (2 * y 1 - rs)) / (y 1 ^ 2 * (y 1 - rs) ^ 2)) (y 1) := by
      refine ((hasDerivAt_const (y 1) rs).fun_div
        ((hasDerivAt_id (y 1)).fun_mul ((hasDerivAt_id (y 1)).sub_const rs))
        (mul_ne_zero hr hrs)).congr_deriv ?_
      simp only [id_eq]
      field_simp
      ring
    rw [partialDeriv_congr h0, partialDeriv_coord (F := fun s => rs / (s * (s - rs))) hF,
      ite_eq_left rfl]
  have hm : Real.exp (-P.radialExponent y) = 1 - rs / y 1 := (h _ hy.1 _ hy.2.1).1
  have hT : 1 + Real.exp (-P.radialExponent y)
      * (y 1 * (partialDeriv 1 P.radialExponent y - partialDeriv 1 P.timeExponent y) / 2 - 1)
      = 0 := by
    rw [hm, hqr, hpr]
    field_simp
    ring
  have hA : partialDeriv 1 (partialDeriv 1 P.timeExponent) y / 2
      + partialDeriv 1 P.timeExponent y ^ 2 / 4
      - partialDeriv 1 P.timeExponent y * partialDeriv 1 P.radialExponent y / 4
      + partialDeriv 1 P.timeExponent y / y 1 = 0 := by
    rw [hprr, hpr, hqr]
    field_simp
    ring
  have hsum : partialDeriv 1 P.timeExponent y + partialDeriv 1 P.radialExponent y = 0 := by
    rw [hpr, hqr, add_neg_cancel]
  rw [ricci_sphericalMetric P hy]
  simp only [hA, hT, hsum, hqt, hqtt]
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- **The vacuum equation for a spherically symmetric metric**: it holds exactly for the
Schwarzschild form. -/
theorem vacuum_iff (hI : IsPreconnected P.times) (hJ : IsPreconnected P.radii) (κ : ℝ) :
    SatisfiesEinsteinEquation (sphericalMetric P) 0 κ (fun _ => 0)
      ↔ ∃ rs : ℝ, ∃ f : ℝ → ℝ, ∀ t ∈ P.times, ∀ r ∈ P.radii,
        Real.exp (-P.lam t r) = 1 - rs / r ∧ P.nu t r = -P.lam t r + f t := by
  rw [satisfiesEinsteinEquation_vacuum_iff]
  constructor
  · intro h
    obtain ⟨rs, f, -, hf⟩ := birkhoff P hI hJ h
    exact ⟨rs, f, hf⟩
  · rintro ⟨rs, f, h⟩ y hy
    exact ricci_eq_zero_of_schwarzschild_form P h hy

/-! ### The new time coordinate -/

/-- On an open interval, `e^{f/2}` has a smooth antiderivative `τ`, which increases. -/
private theorem exists_newTime {I : Set ℝ} (hI : IsOpen I) (hI' : IsPreconnected I) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f I) :
    ∃ τ : ℝ → ℝ, ContDiffOn ℝ ∞ τ I ∧ (∀ t ∈ I, HasDerivAt τ (Real.exp (f t / 2)) t)
      ∧ StrictMonoOn τ I := by
  rcases I.eq_empty_or_nonempty with hI0 | ⟨t₀, ht₀⟩
  · exact ⟨0, by simp [hI0], by simp [hI0], by simp [hI0, StrictMonoOn]⟩
  set g : ℝ → ℝ := fun s => Real.exp (f s / 2) with hg
  have hgs : ContDiffOn ℝ ∞ g I := (hf.div_const 2).exp
  set τ : ℝ → ℝ := fun t => ∫ s in t₀..t, g s with hτ
  have hd : ∀ t ∈ I, HasDerivAt τ (g t) t := fun t ht => by
    have hsub : [[t₀, t]] ⊆ I := hI'.ordConnected.uIcc_subset ht₀ ht
    exact intervalIntegral.integral_hasDerivAt_right
      (hgs.continuousOn.mono hsub).intervalIntegrable
      (hgs.continuousOn.stronglyMeasurableAtFilter hI t ht)
      (hgs.continuousOn.continuousAt (hI.mem_nhds ht))
  refine ⟨τ, ?_, hd, ?_⟩
  · rw [contDiffOn_infty_iff_deriv_of_isOpen hI]
    exact ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt,
      hgs.congr fun t ht => (hd t ht).deriv⟩
  · refine strictMonoOn_of_deriv_pos hI'.ordConnected.convex
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [(hd t (interior_subset ht)).deriv]
    exact Real.exp_pos _

/-- The change of coordinates `(t, r, θ, φ) ↦ (τ(t), r, θ, φ)`. -/
private def timeChange (τ : ℝ → ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  Function.update y 0 (τ (y 0))

private theorem smooth_timeChange {τ : ℝ → ℝ} (hτ : ContDiffOn ℝ ∞ τ P.times)
    (hy : y ∈ P.domain) : SmoothVecAt (timeChange τ) y := fun a => by
  by_cases ha : a = 0
  · subst ha
    simp only [timeChange, Function.update_self]
    exact (hτ.contDiffAt (P.isOpen_times.mem_nhds hy.1)).comp y
      (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0).contDiffAt
  · simp only [timeChange, Function.update_of_ne ha]
    exact (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) a).contDiffAt

private theorem jacobian_timeChange {τ : ℝ → ℝ} {τ' : ℝ} (hτ : HasDerivAt τ τ' (y 0)) :
    jacobian (timeChange τ) y = Matrix.diagonal (Function.update (fun _ => 1) 0 τ') := by
  ext a b
  rw [jacobian, Matrix.of_apply]
  by_cases ha : a = 0
  · subst ha
    have h : (fun z => timeChange τ z 0) = fun z => τ (z 0) := by
      funext z
      rw [timeChange, Function.update_self]
    rw [h, partialDeriv_coord hτ, Matrix.diagonal_apply, Function.update_self]
    simp only [eq_comm]
  · have h : (fun z => timeChange τ z a) = fun z => z a := by
      funext z
      rw [timeChange, Function.update_of_ne ha]
    rw [h, partialDeriv_coord (F := fun s => s) (hasDerivAt_id (y a)),
      Matrix.diagonal_apply, Function.update_of_ne ha]
    simp only [eq_comm]

/-- The Schwarzschild components pulled back by the change of time are those of the metric. -/
private theorem toFun_eq_pullback {rs : ℝ} {f τ : ℝ → ℝ}
    (h : ∀ t ∈ P.times, ∀ r ∈ P.radii,
      Real.exp (-P.lam t r) = 1 - rs / r ∧ P.nu t r = -P.lam t r + f t)
    (hτ : ∀ t ∈ P.times, HasDerivAt τ (Real.exp (f t / 2)) t) (hy : y ∈ P.domain) :
    (sphericalMetric P).toFun y
      = (jacobian (timeChange τ) y)ᵀ
        * Matrix.diagonal (fun a => schwarzschildDiagonal rs a (timeChange τ y))
        * jacobian (timeChange τ) y := by
  rw [jacobian_timeChange (hτ _ hy.1), Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal, sphericalMetric_toFun]
  congr 1
  funext a
  have h1 : timeChange τ y 1 = y 1 := Function.update_of_ne (by decide) _ _
  have h2 : timeChange τ y 2 = y 2 := Function.update_of_ne (by decide) _ _
  obtain ⟨hl, hn⟩ := h _ hy.1 _ hy.2.1
  fin_cases a
  · simp only [Fin.zero_eta, Function.update_self, sphericalDiagonal, schwarzschildDiagonal,
      Matrix.cons_val_zero, h1, SphericalProfile.timeExponent]
    rw [hn, Real.exp_add, hl]
    have he : Real.exp (f (y 0)) = Real.exp (f (y 0) / 2) * Real.exp (f (y 0) / 2) := by
      rw [← Real.exp_add, add_halves]
    rw [he]
    ring
  · have he : Real.exp (P.lam (y 0) (y 1)) = (1 - rs / y 1)⁻¹ := by
      rw [← hl, Real.exp_neg, inv_inv]
    simp [sphericalDiagonal, schwarzschildDiagonal, h1, SphericalProfile.radialExponent, he]
  · simp [sphericalDiagonal, schwarzschildDiagonal, h1]
  · simp [sphericalDiagonal, schwarzschildDiagonal, h1, h2]

/-- **A spherically symmetric vacuum field is static**: there are a constant `r_s` and a new time
`τ(t)` such that the metric has the components of the Schwarzschild metric in the coordinates
`(τ, r, θ, φ)`. These do not depend on `τ`. -/
theorem birkhoff_schwarzschild (hI : IsPreconnected P.times) (hJ : IsPreconnected P.radii)
    (h : ∀ y ∈ P.domain, (sphericalMetric P).ricci y = 0) :
    ∃ rs : ℝ, ∃ τ : ℝ → ℝ, ContDiffOn ℝ ∞ τ P.times ∧ StrictMonoOn τ P.times
      ∧ (∀ t ∈ P.times, 0 < deriv τ t)
      ∧ ∀ y ∈ P.domain, (sphericalMetric P).toFun y
        = (jacobian (fun z => Function.update z 0 (τ (z 0))) y)ᵀ
          * Matrix.diagonal (fun a => schwarzschildDiagonal rs a (Function.update y 0 (τ (y 0))))
          * jacobian (fun z => Function.update z 0 (τ (z 0))) y := by
  obtain ⟨rs, f, hf, hform⟩ := birkhoff P hI hJ h
  obtain ⟨τ, hτs, hτd, hτm⟩ := exists_newTime P.isOpen_times hI hf
  refine ⟨rs, τ, hτs, hτm, fun t ht => ?_, fun y hy => toFun_eq_pullback P hform hτd hy⟩
  rw [(hτd t ht).deriv]
  exact Real.exp_pos _

/-- **For `r_s ≥ 0`** the metric is the pullback of `schwarzschildMetric r_s` by a change of the
time coordinate. -/
theorem birkhoff_pullback {rs : ℝ} (hrs : 0 ≤ rs) (hI : IsPreconnected P.times) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f P.times)
    (h : ∀ t ∈ P.times, ∀ r ∈ P.radii,
      Real.exp (-P.lam t r) = 1 - rs / r ∧ P.nu t r = -P.lam t r + f t) :
    ∃ φ : (schwarzschildMetric rs hrs).CoordChange, φ.domain = P.domain
      ∧ (∀ y ∈ P.domain, ∀ i, i ≠ 0 → φ.toFun y i = y i)
      ∧ ∀ y ∈ P.domain,
        ((schwarzschildMetric rs hrs).pullback φ).toFun y = (sphericalMetric P).toFun y := by
  obtain ⟨τ, hτs, hτd, -⟩ := exists_newTime P.isOpen_times hI hf
  have hmaps : ∀ y ∈ P.domain, timeChange τ y ∈ schwarzschildDomain rs := fun y hy => by
    have h1 : timeChange τ y 1 = y 1 := Function.update_of_ne (by decide) _ _
    have h2 : timeChange τ y 2 = y 2 := Function.update_of_ne (by decide) _ _
    refine ⟨?_, h2 ▸ hy.2.2.1, h2 ▸ hy.2.2.2⟩
    have hr := P.radii_pos _ hy.2.1
    have hpos : 0 < 1 - rs / y 1 := (h _ hy.1 _ hy.2.1).1 ▸ Real.exp_pos _
    rw [h1]
    rwa [sub_pos, div_lt_one hr] at hpos
  have hdet : ∀ y ∈ P.domain, (jacobian (timeChange τ) y).det ≠ 0 := fun y hy => by
    rw [jacobian_timeChange (hτd _ hy.1), Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    intro a _
    by_cases ha : a = 0
    · subst ha
      rw [Function.update_self]
      exact (Real.exp_pos _).ne'
    · rw [Function.update_of_ne ha]
      exact one_ne_zero
  refine ⟨{
      domain := P.domain
      isOpen_domain := P.isOpen_domain
      toFun := timeChange τ
      smooth := fun y hy => smooth_timeChange P hτs hy
      mapsTo := hmaps
      det_ne_zero := hdet }, rfl, fun y _ i hi => Function.update_of_ne hi _ _, fun y hy => ?_⟩
  exact (toFun_eq_pullback P h hτd hy).symm

end PhysicsMath.Relativity.BlackHoles
