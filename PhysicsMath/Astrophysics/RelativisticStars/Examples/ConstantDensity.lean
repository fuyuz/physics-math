module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Astrophysics.RelativisticStars.Buchdahl

/-!
# A star of constant density: Schwarzschild's interior solution

For a constant energy density `ε₀` and `y(r) = √(1 - κ ε₀ r²/3)`,

`p/ε₀ = (y(r) - y(R))/(3 y(R) - y(r))`, `e^{ν/2} = (3 y(R) - y(r))/2`,
`e^{-λ} = 1 - κ ε₀ r²/3`.

The compactness is `2M/R = κ ε₀ R²/3`. A star with a regular centre exists exactly if
`2M/R < 8/9`: the denominator of the central pressure vanishes at `8/9`.

## Physical assumptions
- Einstein's equation, as in `TOV.lean`.

## Inputs
The constant energy density `ε₀ ≥ 0`, an idealization of an incompressible fluid.

## Main results
- `constantDensityStar`: the star, for `κ ε₀ R²/3 < 8/9`
- `constantDensity_solves_einstein`: its metric solves Einstein's equation
- `exists_regular_constantDensity_iff`: a regular star exists exactly if `2M/R < 8/9`

## References
- K. Schwarzschild, *Über das Gravitationsfeld einer Kugel aus inkompressibler Flüssigkeit nach der
  Einsteinschen Theorie*, Sitzungsber. Preuss. Akad. Wiss. (1916), 424
- R. C. Tolman, *Static solutions of Einstein's field equations for spheres of fluid*, Phys. Rev.
  **55**, 364 (1939)
-/

@[expose] public section

open scoped ContDiff Topology Real
open Filter Set MeasureTheory
open PhysicsMath.Relativity.General PhysicsMath.Relativity.BlackHoles

namespace PhysicsMath.Astrophysics.RelativisticStars

variable {κ ε₀ R r : ℝ}

/-- `y(r) = √(1 - κ ε₀ r²/3)`, the value of `e^{-λ/2}`. -/
noncomputable def interiorRoot (κ ε₀ r : ℝ) : ℝ := √(1 - κ * ε₀ / 3 * r ^ 2)

/-- The pressure `ε₀ (y - y(R))/(3 y(R) - y)` of Schwarzschild's interior solution. -/
noncomputable def interiorPressure (κ ε₀ R r : ℝ) : ℝ :=
  ε₀ * (interiorRoot κ ε₀ r - interiorRoot κ ε₀ R)
    / (3 * interiorRoot κ ε₀ R - interiorRoot κ ε₀ r)

/-- `ν = 2 log ((3 y(R) - y)/2)`. -/
noncomputable def interiorNu (κ ε₀ R r : ℝ) : ℝ :=
  2 * Real.log ((3 * interiorRoot κ ε₀ R - interiorRoot κ ε₀ r) / 2)

/-- `λ = -log (1 - κ ε₀ r²/3)`. -/
noncomputable def interiorLam (κ ε₀ r : ℝ) : ℝ := -Real.log (1 - κ * ε₀ / 3 * r ^ 2)

private theorem massFunction_const (κ ε₀ r : ℝ) :
    massFunction κ (fun _ => ε₀) r = κ * ε₀ / 3 * r ^ 3 / 2 := by
  rw [massFunction, intervalIntegral.integral_mul_const, integral_pow]
  push_cast
  ring

/-- The bounds on `y` inside a star with `κ ε₀ R²/3 < 8/9`. -/
private theorem interior_bounds (ha : 0 ≤ κ * ε₀) (hC : κ * ε₀ / 3 * R ^ 2 < 8 / 9)
    (hr : r ∈ Icc 0 R) :
    0 < 1 - κ * ε₀ / 3 * r ^ 2 ∧ interiorRoot κ ε₀ R ≤ interiorRoot κ ε₀ r ∧
      0 < 3 * interiorRoot κ ε₀ R - interiorRoot κ ε₀ r := by
  have ha3 : 0 ≤ κ * ε₀ / 3 := by positivity
  have hle : κ * ε₀ / 3 * r ^ 2 ≤ κ * ε₀ / 3 * R ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hr.2 2) ha3
  have h1 : interiorRoot κ ε₀ r ≤ 1 := by
    have := mul_nonneg ha3 (sq_nonneg r)
    exact Real.sqrt_le_one.2 (by linarith)
  have h2 : 1 / 3 < interiorRoot κ ε₀ R :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num; linarith)
  exact ⟨by linarith, Real.sqrt_le_sqrt (by linarith), by linarith⟩

private theorem hasDerivAt_interiorRoot (h : 0 < 1 - κ * ε₀ / 3 * r ^ 2) :
    HasDerivAt (interiorRoot κ ε₀) (-(κ * ε₀ / 3 * r) / interiorRoot κ ε₀ r) r := by
  refine ((((hasDerivAt_pow 2 r).const_mul (κ * ε₀ / 3)).const_sub 1).sqrt h.ne').congr_deriv ?_
  have e : √(1 - κ * ε₀ / 3 * r ^ 2) = interiorRoot κ ε₀ r := rfl
  rw [e]
  push_cast
  ring

/-- **The star of constant density** with `2M/R = κ ε₀ R²/3 < 8/9`. -/
noncomputable def constantDensityStar (hR : 0 < R) (ha : 0 ≤ κ * ε₀)
    (hC : κ * ε₀ / 3 * R ^ 2 < 8 / 9) : RelativisticStar κ where
  R := R
  R_pos := hR
  energyDensity _ := ε₀
  pressure := interiorPressure κ ε₀ R
  nu := interiorNu κ ε₀ R
  continuousOn_energyDensity := continuousOn_const
  continuousOn_pressure := by
    have hy : Continuous (interiorRoot κ ε₀) := by
      unfold interiorRoot
      fun_prop
    exact (continuousOn_const.mul (hy.continuousOn.sub continuousOn_const)).div
      (continuousOn_const.sub hy.continuousOn) fun r hr =>
        (interior_bounds ha hC (Ioc_subset_Icc_self hr)).2.2.ne'
  continuousOn_nu := by
    have hy : Continuous (interiorRoot κ ε₀) := by
      unfold interiorRoot
      fun_prop
    refine continuousOn_const.mul (ContinuousOn.log
      ((continuousOn_const.sub hy.continuousOn).div_const 2) fun r hr => ?_)
    exact (div_pos (interior_bounds ha hC (Ioc_subset_Icc_self hr)).2.2 two_pos).ne'
  two_mul_mass_lt r hr := by
    have h := (interior_bounds ha hC (Ioc_subset_Icc_self hr)).1
    have := mul_pos hr.1 h
    rw [massFunction_const]
    linear_combination this
  pressure_surface := by
    rw [interiorPressure, sub_self, mul_zero, zero_div]
  hasDerivAt_nu r hr := by
    obtain ⟨h1, -, h3⟩ := interior_bounds ha hC (Ioo_subset_Icc_self hr)
    have hy : 0 < interiorRoot κ ε₀ r := Real.sqrt_pos.2 h1
    have hysq : interiorRoot κ ε₀ r ^ 2 = 1 - κ * ε₀ / 3 * r ^ 2 := Real.sq_sqrt h1.le
    have h := ((((hasDerivAt_interiorRoot h1).const_sub
      (3 * interiorRoot κ ε₀ R)).div_const 2).log (div_pos h3 two_pos).ne').const_mul 2
    refine h.congr_deriv ?_
    have e : r - 2 * (κ * ε₀ / 3 * r ^ 3 / 2) = r * interiorRoot κ ε₀ r ^ 2 := by
      rw [hysq]
      ring
    have hr0 := hr.1.ne'
    have h3' := h3.ne'
    have hy' := hy.ne'
    rw [potentialSlope, massFunction_const, e, interiorPressure]
    field_simp
    ring
  hasDerivAt_pressure r hr := by
    obtain ⟨h1, -, h3⟩ := interior_bounds ha hC (Ioo_subset_Icc_self hr)
    have hy : 0 < interiorRoot κ ε₀ r := Real.sqrt_pos.2 h1
    have hysq : interiorRoot κ ε₀ r ^ 2 = 1 - κ * ε₀ / 3 * r ^ 2 := Real.sq_sqrt h1.le
    have hd := hasDerivAt_interiorRoot h1
    have h := ((hd.sub_const (interiorRoot κ ε₀ R)).const_mul ε₀).fun_div
      (hd.const_sub (3 * interiorRoot κ ε₀ R)) h3.ne'
    refine h.congr_deriv ?_
    have e : r - 2 * (κ * ε₀ / 3 * r ^ 3 / 2) = r * interiorRoot κ ε₀ r ^ 2 := by
      rw [hysq]
      ring
    have hr0 := hr.1.ne'
    have h3' := h3.ne'
    have hy' := hy.ne'
    rw [potentialSlope, massFunction_const, e, interiorPressure]
    field_simp
    ring

/-- The pressure is not negative inside the star. -/
theorem interiorPressure_nonneg (hε : 0 ≤ ε₀) (ha : 0 ≤ κ * ε₀)
    (hC : κ * ε₀ / 3 * R ^ 2 < 8 / 9) (hr : r ∈ Icc 0 R) : 0 ≤ interiorPressure κ ε₀ R r := by
  obtain ⟨-, h2, h3⟩ := interior_bounds ha hC hr
  exact div_nonneg (mul_nonneg hε (sub_nonneg.2 h2)) h3.le

/-- The centre of the star is regular. -/
theorem bddBelow_constantDensityStar_nu (hR : 0 < R) (ha : 0 ≤ κ * ε₀)
    (hC : κ * ε₀ / 3 * R ^ 2 < 8 / 9) :
    BddBelow ((constantDensityStar hR ha hC).nu '' Ioo 0 R) := by
  refine ⟨2 * Real.log ((3 * interiorRoot κ ε₀ R - 1) / 2), ?_⟩
  rintro _ ⟨r, -, rfl⟩
  have h0 := (interior_bounds ha hC (left_mem_Icc.2 hR.le)).2.2
  have e : interiorRoot κ ε₀ 0 = 1 := by simp [interiorRoot]
  rw [e] at h0
  have h1 : interiorRoot κ ε₀ r ≤ 1 := by
    have := mul_nonneg (div_nonneg ha (show (0 : ℝ) ≤ 3 by norm_num)) (sq_nonneg r)
    exact Real.sqrt_le_one.2 (by linarith)
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) zero_le_two

/-- **A regular star of constant density** and radius `R` exists exactly if its compactness
`2M/R = κ ε₀ R²/3` is below `8/9`. -/
theorem exists_regular_constantDensity_iff (hR : 0 < R) (hκ : 0 ≤ κ) (hε : 0 ≤ ε₀) :
    (∃ s : RelativisticStar κ, s.R = R ∧ (∀ r, s.energyDensity r = ε₀)
      ∧ BddBelow (s.nu '' Ioo 0 s.R)) ↔ κ * ε₀ / 3 * R ^ 2 < 8 / 9 := by
  constructor
  · rintro ⟨s, rfl, hs, hreg⟩
    have he : s.energyDensity = fun _ => ε₀ := funext hs
    have h := s.compactness_lt hκ (he ▸ antitoneOn_const) hreg
    have e : 2 * s.totalMass / s.R = κ * ε₀ / 3 * s.R ^ 2 := by
      rw [RelativisticStar.totalMass, he, massFunction_const]
      have := s.R_pos.ne'
      field_simp
    rwa [e] at h
  · intro hC
    exact ⟨constantDensityStar hR (mul_nonneg hκ hε) hC, rfl, fun _ => rfl,
      bddBelow_constantDensityStar_nu hR (mul_nonneg hκ hε) hC⟩

/-- The exponents of the interior solution are smooth inside the star. -/
theorem contDiffOn_interior (ha : 0 ≤ κ * ε₀) (hC : κ * ε₀ / 3 * R ^ 2 < 8 / 9) :
    ContDiffOn ℝ ∞ (interiorNu κ ε₀ R) (Ioo 0 R) ∧
      ContDiffOn ℝ ∞ (interiorLam κ ε₀) (Ioo 0 R) := by
  have hb : ContDiffOn ℝ ∞ (fun r : ℝ => 1 - κ * ε₀ / 3 * r ^ 2) (Ioo 0 R) := by fun_prop
  have hne : ∀ r ∈ Ioo 0 R, 1 - κ * ε₀ / 3 * r ^ 2 ≠ 0 := fun r hr =>
    (interior_bounds ha hC (Ioo_subset_Icc_self hr)).1.ne'
  have hy : ContDiffOn ℝ ∞ (interiorRoot κ ε₀) (Ioo 0 R) := hb.sqrt hne
  refine ⟨contDiffOn_const.mul (ContDiffOn.log ((contDiffOn_const.sub hy).div_const 2)
    fun r hr => ?_), (hb.log hne).neg⟩
  exact (div_pos (interior_bounds ha hC (Ioo_subset_Icc_self hr)).2.2 two_pos).ne'

/-- **Schwarzschild's interior solution** solves Einstein's equation. -/
theorem constantDensity_solves_einstein (hκ : κ ≠ 0) (hR : 0 < R) (ha : 0 ≤ κ * ε₀)
    (hC : κ * ε₀ / 3 * R ^ 2 < 8 / 9) :
    SatisfiesEinsteinEquation
      (sphericalMetric (staticProfile (Ioo 0 R) isOpen_Ioo (fun _ hr => hr.1)
        (interiorNu κ ε₀ R) (interiorLam κ ε₀) (contDiffOn_interior ha hC).1
        (contDiffOn_interior ha hC).2)) 0 κ
      (staticFluid (staticProfile (Ioo 0 R) isOpen_Ioo (fun _ hr => hr.1)
        (interiorNu κ ε₀ R) (interiorLam κ ε₀) (contDiffOn_interior ha hC).1
        (contDiffOn_interior ha hC).2) (fun _ => ε₀) (interiorPressure κ ε₀ R)) := by
  set s := constantDensityStar hR ha hC
  refine einstein_of_tov (R := R) hκ continuousOn_const (fun r hr => ?_)
    s.hasDerivAt_nu s.hasDerivAt_pressure
  have h := (interior_bounds ha hC (Ioo_subset_Icc_self hr)).1
  rw [interiorLam, neg_neg, Real.exp_log h, massFunction_const]
  have := hr.1.ne'
  field_simp

end PhysicsMath.Astrophysics.RelativisticStars
