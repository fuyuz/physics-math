module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Astrophysics.RelativisticStars.TOV

/-!
# Buchdahl's bound

A static star whose energy density does not increase outwards has `2μ(R)/R ≤ 8/9`, that is
`2GM/(c² R) ≤ 8/9`, and `< 8/9` if `g_tt` stays away from zero at the centre. So the redshift of
light from its surface is at most `2`, and no static star comes near its Schwarzschild radius.
Neither an equation of state nor the sign of the pressure or of the energy density is used.

## Proof
With `w = μ/r³`, `y = √(1 - 2μ/r)` and `ζ = e^{ν/2}`, the field equations give
`(e^{-λ/2} ζ'/r)' = ζ w'/y`. The mean density does not increase, `w' ≤ 0`, so `e^{-λ/2} ζ'/r` is
at least its value `ζ(R) M/(R³ y(R))` at the surface, where `M = μ(R)`. With `w ≥ M/R³` this shows
that `ζ + ζ(R) Y/(2 y(R))` increases, where `Y = √(1 - 2M r²/R³)` belongs to a star of constant
density. Comparing the centre with the surface gives `y(R) ≥ 1/3`.

## Physical assumptions
- Einstein's equation, through `RelativisticStar` (`TOV.lean`), with `κ ≥ 0`.

## Inputs
An energy density that does not increase outwards.

## Main results
- `RelativisticStar.compactness_le`: `2M/R ≤ 8/9`
- `RelativisticStar.compactness_lt`: `2M/R < 8/9` for a regular centre
- `RelativisticStar.redshift_le`
- `RelativisticStar.compactness_le_units`: `2GM/(c² R) ≤ 8/9`

## Not covered
Stars whose density increases outwards, anisotropic matter, electric charge, a cosmological
constant, and time-dependent configurations.

## References
- H. A. Buchdahl, *General relativistic fluid spheres*, Phys. Rev. **116**, 1027 (1959)
-/

@[expose] public section

open scoped Topology Real
open Filter Set MeasureTheory PhysicsMath.Mathematics

namespace PhysicsMath.Astrophysics.RelativisticStars

namespace RelativisticStar

variable {κ r : ℝ} (s : RelativisticStar κ)

/-- The mass `M = μ(R)` of the star, as a length. -/
noncomputable def totalMass : ℝ := massFunction κ s.energyDensity s.R

/-! ### The three functions of the proof -/

/-- `w = μ/r³`, a third of `κ/2` times the mean energy density inside `r`. -/
private noncomputable def meanMass (r : ℝ) : ℝ := massFunction κ s.energyDensity r / r ^ 3

/-- `y = √(1 - 2μ/r) = e^{-λ/2}`. -/
private noncomputable def root (r : ℝ) : ℝ := √(1 - 2 * massFunction κ s.energyDensity r / r)

/-- `e^{-λ/2} ζ'/r` with `ζ = e^{ν/2}`, rewritten with the field equations. -/
private noncomputable def flux (r : ℝ) : ℝ :=
  Real.exp (s.nu r / 2) * (s.meanMass r + κ * s.pressure r / 2) / s.root r

private theorem mass_eq_meanMass (hr : r ≠ 0) :
    massFunction κ s.energyDensity r = s.meanMass r * r ^ 3 := by
  rw [meanMass]
  field_simp

private theorem base_pos (hr : r ∈ Ioc 0 s.R) :
    0 < 1 - 2 * massFunction κ s.energyDensity r / r := by
  rw [sub_pos, div_lt_one hr.1]
  exact s.two_mul_mass_lt r hr

private theorem root_pos (hr : r ∈ Ioc 0 s.R) : 0 < s.root r :=
  Real.sqrt_pos.2 (s.base_pos hr)

private theorem root_sq (hr : r ∈ Ioc 0 s.R) : s.root r ^ 2 = 1 - 2 * s.meanMass r * r ^ 2 := by
  have := hr.1.ne'
  rw [root, Real.sq_sqrt (s.base_pos hr).le, meanMass]
  field_simp

private theorem antitoneOn_meanMass (hκ : 0 ≤ κ)
    (ha : AntitoneOn s.energyDensity (Icc 0 s.R)) : AntitoneOn s.meanMass (Ioc 0 s.R) := by
  intro a ha' b hb hab
  have h := antitoneOn_integral_sq_mul_div_cube s.continuousOn_energyDensity ha ha' hb hab
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ κ / 2 by positivity)
  simpa only [meanMass, massFunction, mul_div_assoc] using this

private theorem continuousOn_mu : ContinuousOn (massFunction κ s.energyDensity) (Ioc 0 s.R) :=
  (continuousOn_massFunction s.continuousOn_energyDensity s.R_pos.le).mono Ioc_subset_Icc_self

private theorem continuousOn_meanMass : ContinuousOn s.meanMass (Ioc 0 s.R) :=
  s.continuousOn_mu.div (continuous_pow 3).continuousOn fun _ hr => pow_ne_zero 3 hr.1.ne'

private theorem continuousOn_root : ContinuousOn s.root (Ioc 0 s.R) :=
  (continuousOn_const.sub ((continuousOn_const.mul s.continuousOn_mu).div continuousOn_id
    fun _ hr => hr.1.ne')).sqrt

private theorem continuousOn_zeta :
    ContinuousOn (fun r => Real.exp (s.nu r / 2)) (Ioc 0 s.R) :=
  (s.continuousOn_nu.div_const 2).rexp

private theorem hasDerivAt_zeta (hr : r ∈ Ioo 0 s.R) :
    HasDerivAt (fun r => Real.exp (s.nu r / 2)) (Real.exp (s.nu r / 2)
      * (potentialSlope κ s.energyDensity s.pressure r / 2)) r :=
  ((s.hasDerivAt_nu r hr).div_const 2).exp

/-- `ν'/2 = r (w + κp/2)/y²`. -/
private theorem half_potentialSlope (hr : r ∈ Ioo 0 s.R) :
    potentialSlope κ s.energyDensity s.pressure r / 2
      = r * (s.meanMass r + κ * s.pressure r / 2) / s.root r ^ 2 := by
  have hr0 : r ≠ 0 := hr.1.ne'
  have h : r - 2 * massFunction κ s.energyDensity r = r * s.root r ^ 2 := by
    rw [s.root_sq (Ioo_subset_Ioc_self hr), s.mass_eq_meanMass hr0]
    ring
  have := (s.root_pos (Ioo_subset_Ioc_self hr)).ne'
  rw [potentialSlope, h, s.mass_eq_meanMass hr0]
  field_simp

/-- `(e^{-λ/2} ζ'/r)' = ζ w'/y`. -/
private theorem hasDerivAt_flux (hr : r ∈ Ioo 0 s.R) {w' : ℝ}
    (hdw : HasDerivAt s.meanMass w' r)
    (hw' : κ * s.energyDensity r = 2 * (r * w' + 3 * s.meanMass r)) :
    HasDerivAt s.flux (Real.exp (s.nu r / 2) * w' / s.root r) r := by
  have hr' := Ioo_subset_Ioc_self hr
  have hr0 : r ≠ 0 := hr.1.ne'
  have hy := (s.root_pos hr').ne'
  have hdy : HasDerivAt s.root (-(w' * r ^ 2 + 2 * s.meanMass r * r) / s.root r) r := by
    have h1 : HasDerivAt (fun t => 1 - 2 * s.meanMass t * t ^ 2)
        (-(2 * w' * r ^ 2 + 2 * s.meanMass r * (2 * r))) r := by
      refine (((hdw.const_mul 2).fun_mul (hasDerivAt_pow 2 r)).const_sub 1).congr_deriv ?_
      push_cast
      ring
    have h2 : (fun t => 1 - 2 * massFunction κ s.energyDensity t / t) =ᶠ[𝓝 r]
        fun t => 1 - 2 * s.meanMass t * t ^ 2 := by
      filter_upwards [Ioi_mem_nhds hr.1] with t (ht : 0 < t)
      have := ht.ne'
      rw [s.mass_eq_meanMass this]
      field_simp
    refine ((h1.congr_of_eventuallyEq h2).sqrt (s.base_pos hr').ne').congr_deriv ?_
    have e : √(1 - 2 * massFunction κ s.energyDensity r / r) = s.root r := rfl
    rw [e]
    field_simp
  refine ((((s.hasDerivAt_zeta hr).fun_mul (hdw.add (((s.hasDerivAt_pressure r hr).const_mul
    κ).div_const 2))).fun_div hdy hy)).congr_deriv ?_
  have hsl : potentialSlope κ s.energyDensity s.pressure r
      = 2 * (r * (s.meanMass r + κ * s.pressure r / 2) / s.root r ^ 2) := by
    rw [← s.half_potentialSlope hr]
    ring
  have hbal : κ * (-(s.energyDensity r + s.pressure r)
        * potentialSlope κ s.energyDensity s.pressure r / 2)
      = -(κ * s.energyDensity r + κ * s.pressure r)
        * potentialSlope κ s.energyDensity s.pressure r / 2 := by ring
  simp only [Pi.add_apply]
  rw [hbal, hw', hsl]
  field_simp
  ring

/-- The mean density does not increase, so neither does `e^{-λ/2} ζ'/r`. -/
private theorem antitoneOn_flux (hκ : 0 ≤ κ) (ha : AntitoneOn s.energyDensity (Icc 0 s.R)) :
    AntitoneOn s.flux (Ioc 0 s.R) := by
  have hd : ∀ r ∈ Ioo 0 s.R, ∃ d ≤ 0, HasDerivAt s.flux d r := by
    intro r hr
    have hr0 : r ≠ 0 := hr.1.ne'
    set w' := (κ / 2 * (r ^ 2 * s.energyDensity r) * r ^ 3
      - massFunction κ s.energyDensity r * (3 * r ^ 2)) / (r ^ 3) ^ 2 with hw'
    have hdw : HasDerivAt s.meanMass w' r := by
      refine ((hasDerivAt_massFunction (κ := κ) s.continuousOn_energyDensity hr).fun_div
        (hasDerivAt_pow 3 r) (pow_ne_zero 3 hr0)).congr_deriv ?_
      norm_num [hw']
    have hneg : w' ≤ 0 := by
      rw [← hdw.hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffWithinAt hr)]
      exact ((s.antitoneOn_meanMass hκ ha).mono Ioo_subset_Ioc_self).derivWithin_nonpos
    have hdens : κ * s.energyDensity r = 2 * (r * w' + 3 * s.meanMass r) := by
      rw [hw', meanMass]
      field_simp
      ring
    exact ⟨_, div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hneg)
      (s.root_pos (Ioo_subset_Ioc_self hr)).le, s.hasDerivAt_flux hr hdw hdens⟩
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc _ _)
    ((s.continuousOn_zeta.mul (s.continuousOn_meanMass.add
      ((continuousOn_const.mul s.continuousOn_pressure).div_const 2))).div
      s.continuousOn_root fun _ hr => (s.root_pos hr).ne')
    (f' := deriv s.flux) (fun r hr => ?_) fun r hr => ?_
  all_goals
    rw [interior_Ioc] at hr
    obtain ⟨d, hd0, hdQ⟩ := hd r hr
  · exact hdQ.differentiableAt.hasDerivAt.hasDerivWithinAt
  · rwa [hdQ.deriv]

/-- Comparison with a star of constant density: `ζ + ζ(R) Y/(2 y(R))` increases, where
`Y = √(1 - 2M r²/R³)`. -/
private theorem monotoneOn_compare (hκ : 0 ≤ κ)
    (ha : AntitoneOn s.energyDensity (Icc 0 s.R)) (hM : 0 ≤ s.totalMass)
    (hbaseY : ∀ r ∈ Ioc 0 s.R, 0 < 1 - 2 * s.totalMass / s.R ^ 3 * r ^ 2) :
    MonotoneOn (fun r => Real.exp (s.nu r / 2)
      + Real.exp (s.nu s.R / 2) / (2 * s.root s.R)
        * √(1 - 2 * s.totalMass / s.R ^ 3 * r ^ 2)) (Ioc 0 s.R) := by
  have hR := s.R_pos
  have hRmem : s.R ∈ Ioc 0 s.R := right_mem_Ioc.2 hR
  have hyR := s.root_pos hRmem
  set M := s.totalMass with hMdef
  set k := Real.exp (s.nu s.R / 2) / (2 * s.root s.R) with hk
  set Y : ℝ → ℝ := fun r => √(1 - 2 * M / s.R ^ 3 * r ^ 2) with hY
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc _ _)
    (s.continuousOn_zeta.add (by fun_prop : Continuous fun r => k * Y r).continuousOn)
    (f' := fun r => Real.exp (s.nu r / 2) * (potentialSlope κ s.energyDensity s.pressure r / 2)
      + k * (-(2 * M / s.R ^ 3) * r / Y r)) (fun r hr => ?_) fun r hr => ?_
  · rw [interior_Ioc] at hr ⊢
    have hdY : HasDerivAt Y (-(2 * M / s.R ^ 3) * r / Y r) r := by
      refine ((((hasDerivAt_pow 2 r).const_mul (2 * M / s.R ^ 3)).const_sub 1).sqrt
        (hbaseY r (Ioo_subset_Ioc_self hr)).ne').congr_deriv ?_
      have e : √(1 - 2 * M / s.R ^ 3 * r ^ 2) = Y r := rfl
      rw [e]
      push_cast
      ring
    exact ((s.hasDerivAt_zeta hr).add (hdY.const_mul k)).hasDerivWithinAt
  rw [interior_Ioc] at hr
  have hr' := Ioo_subset_Ioc_self hr
  have hr0 := hr.1
  have hyr := s.root_pos hr'
  have hYr : 0 < Y r := Real.sqrt_pos.2 (hbaseY r hr')
  have hwR : s.meanMass s.R = M / s.R ^ 3 := rfl
  have hwr : M / s.R ^ 3 ≤ s.meanMass r :=
    hwR ▸ s.antitoneOn_meanMass hκ ha hr' hRmem hr.2.le
  have hyY : s.root r ≤ Y r := by
    refine (sq_le_sq₀ hyr.le hYr.le).1 ?_
    rw [s.root_sq hr', Real.sq_sqrt (hbaseY r hr').le]
    have := mul_le_mul_of_nonneg_right hwr (sq_nonneg r)
    linear_combination 2 * this
  have hQR : s.flux s.R = Real.exp (s.nu s.R / 2) * (M / s.R ^ 3) / s.root s.R := by
    rw [flux, hwR, s.pressure_surface, mul_zero, zero_div, add_zero]
  have hQle : s.flux s.R ≤ s.flux r := s.antitoneOn_flux hκ ha hr' hRmem hr.2.le
  have hQR0 : 0 ≤ s.flux s.R := by
    rw [hQR]
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)) hyR.le
  have hsl : Real.exp (s.nu r / 2) * (potentialSlope κ s.energyDensity s.pressure r / 2)
      = r * s.flux r / s.root r := by
    rw [s.half_potentialSlope hr, flux]
    have := hyr.ne'
    field_simp
  have hle : r * s.flux s.R / Y r ≤ r * s.flux r / s.root r :=
    div_le_div₀ (mul_nonneg hr0.le (hQR0.trans hQle))
      (mul_le_mul_of_nonneg_left hQle hr0.le) hyr hyY
  have e : k * (-(2 * M / s.R ^ 3) * r / Y r) = -(r * s.flux s.R / Y r) := by
    rw [hQR, hk]
    have := hyR.ne'
    field_simp
  rw [hsl, e]
  linarith

/-- The inequality behind the bound: if `ζ = e^{ν/2}` is at least `δ` inside the star, then
`δ + ζ(R)/(2 y(R)) ≤ (3/2) ζ(R)`, where `y(R) = √(1 - 2M/R)`. -/
private theorem add_le_of_le_exp (hκ : 0 ≤ κ)
    (ha : AntitoneOn s.energyDensity (Icc 0 s.R)) (hM : 0 ≤ s.totalMass) {δ : ℝ}
    (hδ : ∀ r ∈ Ioo 0 s.R, δ ≤ Real.exp (s.nu r / 2)) :
    δ + Real.exp (s.nu s.R / 2) / (2 * √(1 - 2 * s.totalMass / s.R))
      ≤ 3 / 2 * Real.exp (s.nu s.R / 2) := by
  have hR := s.R_pos
  have hRmem : s.R ∈ Ioc 0 s.R := right_mem_Ioc.2 hR
  have hyR := s.root_pos hRmem
  have hroot : s.root s.R = √(1 - 2 * s.totalMass / s.R) := rfl
  have hsurf : 2 * s.totalMass / s.R ^ 3 * s.R ^ 2 = 2 * s.totalMass / s.R := by
    have := hR.ne'
    field_simp
  have hbaseY : ∀ r ∈ Ioc 0 s.R, 0 < 1 - 2 * s.totalMass / s.R ^ 3 * r ^ 2 := fun r hr => by
    have h1 : 2 * s.totalMass / s.R ^ 3 * r ^ 2 ≤ 2 * s.totalMass / s.R ^ 3 * s.R ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le hr.2 2) (by positivity)
    have h2 : 0 < 1 - 2 * s.totalMass / s.R := s.base_pos hRmem
    linarith
  set k := Real.exp (s.nu s.R / 2) / (2 * s.root s.R) with hk
  set Y : ℝ → ℝ := fun r => √(1 - 2 * s.totalMass / s.R ^ 3 * r ^ 2) with hY
  have hYR : Y s.R = s.root s.R := by simp only [hY, hroot, hsurf]
  have hbound : ∀ r ∈ Ioo 0 s.R,
      δ + k * Y r ≤ Real.exp (s.nu s.R / 2) + k * s.root s.R := fun r hr => by
    have h := s.monotoneOn_compare hκ ha hM hbaseY (Ioo_subset_Ioc_self hr) hRmem hr.2.le
    rw [← hYR]
    exact le_trans (add_le_add (hδ r hr) le_rfl) h
  have hlim : Tendsto (fun r => δ + k * Y r) (𝓝[Ioo 0 s.R] 0) (𝓝 (δ + k)) := by
    have h : Continuous fun r => δ + k * Y r := by fun_prop
    have e : δ + k * Y 0 = δ + k := by simp [hY]
    exact e ▸ (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have : (𝓝[Ioo 0 s.R] (0 : ℝ)).NeBot := left_nhdsWithin_Ioo_neBot hR
  have h := le_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin hbound)
  have e1 : k * s.root s.R = Real.exp (s.nu s.R / 2) / 2 := by
    rw [hk]
    have := hyR.ne'
    field_simp
  rw [← hroot, ← hk]
  linear_combination h + e1

private theorem compactness_of_sqrt {x : ℝ} (hx : 1 / 3 ≤ √(1 - x)) : x ≤ 8 / 9 := by
  have h := (Real.le_sqrt' (by norm_num)).1 hx
  norm_num at h
  linarith

private theorem sqrt_pos_surface : 0 < √(1 - 2 * s.totalMass / s.R) := by
  refine Real.sqrt_pos.2 ?_
  rw [sub_pos, div_lt_one s.R_pos]
  exact s.two_mul_mass_lt s.R (right_mem_Ioc.2 s.R_pos)

/-- **Buchdahl's bound**: a static star with an energy density that does not increase outwards has
`2M/R ≤ 8/9`. -/
theorem compactness_le (hκ : 0 ≤ κ) (ha : AntitoneOn s.energyDensity (Icc 0 s.R)) :
    2 * s.totalMass / s.R ≤ 8 / 9 := by
  rcases le_or_gt s.totalMass 0 with hM | hM
  · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) s.R_pos.le).trans (by norm_num)
  have h := s.add_le_of_le_exp hκ ha hM.le (δ := 0) fun _ _ => (Real.exp_pos _).le
  have hy := s.sqrt_pos_surface
  rw [zero_add, div_le_iff₀ (mul_pos two_pos hy)] at h
  refine compactness_of_sqrt ?_
  have hz := Real.exp_pos (s.nu s.R / 2)
  refine le_of_mul_le_mul_left ?_ hz
  linear_combination (1 / 3 : ℝ) * h

/-- **Buchdahl's bound** for a regular centre, where `g_tt = e^ν` stays away from zero:
`2M/R < 8/9`. -/
theorem compactness_lt (hκ : 0 ≤ κ) (ha : AntitoneOn s.energyDensity (Icc 0 s.R))
    (hreg : BddBelow (s.nu '' Ioo 0 s.R)) : 2 * s.totalMass / s.R < 8 / 9 := by
  rcases le_or_gt s.totalMass 0 with hM | hM
  · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) s.R_pos.le).trans_lt (by norm_num)
  obtain ⟨C, hC⟩ := hreg
  have h := s.add_le_of_le_exp hκ ha hM.le (δ := Real.exp (C / 2)) fun r hr =>
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (hC (mem_image_of_mem _ hr)) zero_le_two)
  have hy := s.sqrt_pos_surface
  have hz := Real.exp_pos (s.nu s.R / 2)
  have h1 : Real.exp (s.nu s.R / 2) / (2 * √(1 - 2 * s.totalMass / s.R))
      < 3 / 2 * Real.exp (s.nu s.R / 2) :=
    lt_of_lt_of_le (lt_add_of_pos_left _ (Real.exp_pos (C / 2))) h
  rw [div_lt_iff₀ (mul_pos two_pos hy)] at h1
  have h2 : 1 / 3 < √(1 - 2 * s.totalMass / s.R) := by
    refine lt_of_mul_lt_mul_left ?_ hz.le
    linear_combination (1 / 3 : ℝ) * h1
  have h3 := (Real.lt_sqrt (by norm_num)).1 h2
  norm_num at h3
  linarith

/-- **The redshift from the surface** of a static star, `1/√(1 - 2M/R) - 1`, is at most `2`. -/
theorem redshift_le (hκ : 0 ≤ κ) (ha : AntitoneOn s.energyDensity (Icc 0 s.R)) :
    1 / √(1 - 2 * s.totalMass / s.R) - 1 ≤ 2 := by
  have h := s.compactness_le hκ ha
  have h1 : 1 / 3 ≤ √(1 - 2 * s.totalMass / s.R) := by
    refine (Real.le_sqrt' (by norm_num)).2 ?_
    norm_num
    linarith
  have h2 := one_div_le_one_div_of_le (by norm_num) h1
  norm_num at h2 ⊢
  linarith

/-- **Buchdahl's bound with `G` and `c`**: `2GM/(c² R) ≤ 8/9` for the mass
`M = ∫₀^R 4π r² ε/c² dr`. -/
theorem compactness_le_units {G c : ℝ} (hG : 0 ≤ G) (hc : c ≠ 0)
    (s : RelativisticStar (8 * π * G / c ^ 4))
    (ha : AntitoneOn s.energyDensity (Icc 0 s.R)) :
    2 * G * (∫ r in (0 : ℝ)..s.R, 4 * π * r ^ 2 * (s.energyDensity r / c ^ 2)) / (c ^ 2 * s.R)
      ≤ 8 / 9 := by
  have hc4 : (0 : ℝ) < c ^ 4 := by positivity
  have hκ : 0 ≤ 8 * π * G / c ^ 4 := div_nonneg (by positivity) hc4.le
  refine le_of_eq_of_le ?_ (s.compactness_le hκ ha)
  have e : ∫ r in (0 : ℝ)..s.R, 4 * π * r ^ 2 * (s.energyDensity r / c ^ 2)
      = 4 * π / c ^ 2 * ∫ r in (0 : ℝ)..s.R, r ^ 2 * s.energyDensity r := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext r
    ring
  rw [e, totalMass, massFunction]
  have := s.R_pos.ne'
  field_simp
  ring

end RelativisticStar

end PhysicsMath.Astrophysics.RelativisticStars
