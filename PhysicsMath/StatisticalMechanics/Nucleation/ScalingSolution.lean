module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import PhysicsMath.Mathematics.FlatPowers
public import PhysicsMath.StatisticalMechanics.Nucleation.Coarsening

/-!
# The scaling solution of Lifshitz, Slyozov and Wagner

A large collection of grains is described by the density `f(R, t)` of their radii, which obeys
`∂_t f + ∂_R (f Ṙ) = 0` with the law of growth `Ṙ = (α/R)(1/R_c − 1/R)` of `Coarsening`.

## Physical assumptions
The continuity equation for the density of radii with this law of growth is an input (the
mean-field approximation of `Coarsening` in the limit of many grains). The scaling solution is an
exact solution of it. That a system with general initial data approaches this solution, that is,
selects the value `27/4` of the constant `γ` below, is not proved.

## Main definitions
- `lswRadius`, `lswProfile`, `lswDensity`

## Main results
- `lswDensity_continuity`: `∂_t f + ∂_R (f Ṙ) = 0` with `R_c(t)³ = R_c(0)³ + (4/9) α t`
- `lsw_mean_radius`: `R_c` is the mean radius; `lsw_volume`: the volume is conserved
- `exists_cube_lt_iff`: `z³ < γ(z − 1)` has a solution `z > 0` exactly if `γ > 27/4`
- `grain_vanishes_of_lt`: if the critical radius grows with `γ = 3α/(dR_c³/dt) < 27/4`, every grain
  shrinks relative to it and vanishes in a finite time

## References
- I. M. Lifshitz, V. V. Slyozov, *The kinetics of precipitation from supersaturated solid
  solutions*, J. Phys. Chem. Solids 19, 35 (1961)
- C. Wagner, *Theorie der Alterung von Niederschlägen durch Umlösen (Ostwald-Reifung)*,
  Z. Elektrochem. 65, 581 (1961)
-/

@[expose] public section

open MeasureTheory Set Real PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.Nucleation

/-- The critical radius with `R_c(t)³ = r₀³ + γ' t`. -/
noncomputable def lswRadius (γ' r₀ t : ℝ) : ℝ := (r₀ ^ 3 + γ' * t) ^ (1 / 3 : ℝ)

/-- The profile `φ(u) = u² (u+3)^{-7/3} (3/2 − u)^{-11/3} e^{-3/(3 − 2u)}` for `u < 3/2`, `0`
beyond (only `u ≥ 0` has a meaning). -/
noncomputable def lswProfile (u : ℝ) : ℝ :=
  u ^ 2 * (u + 3) ^ (-(7 / 3) : ℝ) * flatPow (11 / 3) (3 / 2) (3 / 2 - u)

/-- The density `f(R, t) = R_c^{-4} φ(R/R_c)` of the radii, with `R_c³ = r₀³ + (4/9) α t`. -/
noncomputable def lswDensity (α r₀ R t : ℝ) : ℝ :=
  (lswRadius (4 / 9 * α) r₀ t ^ 4)⁻¹ * lswProfile (R / lswRadius (4 / 9 * α) r₀ t)

/-- The reduced flux `(u − 1) φ/u² − (4/27) u φ`. -/
private noncomputable def lswFlux (u : ℝ) : ℝ :=
  -(4 / 27) * ((u + 3) ^ (-(4 / 3) : ℝ) * flatPow (5 / 3) (3 / 2) (3 / 2 - u))

private theorem flatPow_relations (w : ℝ) :
    flatPow (8 / 3) (3 / 2) w = w * flatPow (11 / 3) (3 / 2) w ∧
      flatPow (5 / 3) (3 / 2) w = w ^ 2 * flatPow (11 / 3) (3 / 2) w := by
  have h1 := flatPow_eq_mul (8 / 3) (3 / 2) w
  have h2 := flatPow_eq_mul (5 / 3) (3 / 2) w
  rw [show (8 / 3 : ℝ) + 1 = 11 / 3 by norm_num] at h1
  rw [show (5 / 3 : ℝ) + 1 = 8 / 3 by norm_num] at h2
  exact ⟨h1, by rw [h2, h1, sq, mul_assoc]⟩

private theorem rpow_neg_four_thirds {x : ℝ} (hx : 0 < x) :
    x ^ (-(4 / 3) : ℝ) = x ^ (-(7 / 3) : ℝ) * x := by
  rw [show (-(4 / 3) : ℝ) = -(7 / 3) + 1 by norm_num, rpow_add hx, rpow_one]

private theorem lswFlux_eq {u : ℝ} (hu : 0 < u) :
    lswFlux u = (u - 1) / u ^ 2 * lswProfile u - 4 / 27 * (u * lswProfile u) := by
  have h3 : (0 : ℝ) < u + 3 := by linarith
  rw [lswFlux, lswProfile, (flatPow_relations _).2, rpow_neg_four_thirds h3]
  have := hu.ne'
  field_simp
  ring

private theorem hasDerivAt_lswFlux {u : ℝ} (hu : -3 < u) :
    HasDerivAt lswFlux (4 / 9 * lswProfile u) u := by
  have h3 : (0 : ℝ) < u + 3 := by linarith
  have h1 := ((hasDerivAt_id u).add_const 3).rpow_const (p := -(4 / 3)) (Or.inl h3.ne')
  have h2 := (hasDerivAt_flatPow (5 / 3) (by norm_num : (0 : ℝ) < 3 / 2) (3 / 2 - u)).comp u
    ((hasDerivAt_id u).const_sub (3 / 2))
  refine ((h1.mul h2).const_mul (-(4 / 27))).congr_deriv ?_
  have e1 : (5 / 3 : ℝ) + 2 = 11 / 3 := by norm_num
  have e2 : (5 / 3 : ℝ) + 1 = 8 / 3 := by norm_num
  have e3 : (-(4 / 3) : ℝ) - 1 = -(7 / 3) := by norm_num
  simp only [Function.comp_apply, id_eq, e1, e2, e3, lswProfile]
  rw [(flatPow_relations _).1, (flatPow_relations _).2, rpow_neg_four_thirds h3]
  ring

private theorem differentiableAt_lswProfile {u : ℝ} (hu : -3 < u) :
    DifferentiableAt ℝ lswProfile u := by
  have h3 : u + 3 ≠ 0 := by linarith
  have h2 := (hasDerivAt_flatPow (11 / 3) (by norm_num : (0 : ℝ) < 3 / 2) (3 / 2 - u)).comp u
    ((hasDerivAt_id u).const_sub (3 / 2))
  exact ((differentiableAt_pow 2).mul ((differentiableAt_id.add_const 3).rpow_const
    (Or.inl h3))).mul h2.differentiableAt

theorem lswRadius_pos {γ' r₀ t : ℝ} (hγ : 0 ≤ γ') (hr : 0 < r₀) (ht : 0 ≤ t) :
    0 < lswRadius γ' r₀ t :=
  rpow_pos_of_pos (add_pos_of_pos_of_nonneg (pow_pos hr 3) (mul_nonneg hγ ht)) _

theorem lswRadius_cube {γ' r₀ t : ℝ} (h : 0 ≤ r₀ ^ 3 + γ' * t) :
    lswRadius γ' r₀ t ^ 3 = r₀ ^ 3 + γ' * t := by
  rw [lswRadius, ← rpow_mul_natCast h]
  norm_num

/-- **The scaling solution of Lifshitz, Slyozov and Wagner** solves the continuity equation
`∂_t f + ∂_R (f Ṙ) = 0` for all radii `R > 0` and times `t ≥ 0`. -/
theorem lswDensity_continuity {α r₀ R t : ℝ} (hα : 0 ≤ α) (hr : 0 < r₀) (hR : 0 < R)
    (ht : 0 ≤ t) :
    ∃ q, HasDerivAt (fun s => lswDensity α r₀ R s) (-q) t ∧
      HasDerivAt (fun r => lswDensity α r₀ r t
        * growthRate α (lswRadius (4 / 9 * α) r₀ t) r) q R := by
  have hγ : (0 : ℝ) ≤ 4 / 9 * α := by positivity
  set ρ := lswRadius (4 / 9 * α) r₀ t with hρ
  have hρ0 : 0 < ρ := lswRadius_pos hγ hr ht
  set u := R / ρ with hu
  have hu0 : 0 < u := div_pos hR hρ0
  have hu3 : -3 < u := by linarith
  have hφ := (differentiableAt_lswProfile hu3).hasDerivAt
  set φ' := deriv lswProfile u
  have hx0 : 0 < r₀ ^ 3 + 4 / 9 * α * t :=
    add_pos_of_pos_of_nonneg (pow_pos hr 3) (mul_nonneg hγ ht)
  have hρ3 : ρ ^ 3 = r₀ ^ 3 + 4 / 9 * α * t := lswRadius_cube hx0.le
  have hρd : HasDerivAt (lswRadius (4 / 9 * α) r₀) (4 / 27 * α / ρ ^ 2) t := by
    have h := (((hasDerivAt_id t).const_mul (4 / 9 * α)).const_add (r₀ ^ 3)).rpow_const
      (p := 1 / 3) (Or.inl hx0.ne')
    refine h.congr_deriv ?_
    have e : (r₀ ^ 3 + 4 / 9 * α * t) ^ (1 / 3 - 1 : ℝ) = (ρ ^ 2)⁻¹ := by
      rw [hρ, lswRadius, ← rpow_mul_natCast hx0.le, ← rpow_neg hx0.le]
      norm_num
    rw [id_eq, e]
    ring
  refine ⟨α / ρ ^ 7 * (4 / 27 * (4 * lswProfile u + u * φ')), ?_, ?_⟩
  · have hv : HasDerivAt (fun s => R / lswRadius (4 / 9 * α) r₀ s)
        (-(R * (4 / 27 * α / ρ ^ 2)) / ρ ^ 2) t := by
      refine ((hasDerivAt_const t R).div hρd hρ0.ne').congr_deriv ?_
      rw [← hρ]
      ring
    have h := ((hρd.pow 4).inv (pow_ne_zero 4 hρ0.ne')).mul (hφ.comp t hv)
    refine h.congr_deriv ?_
    simp only [Pi.pow_apply, Pi.inv_apply, Function.comp_apply, ← hρ, ← hu]
    rw [hu]
    have := hρ0.ne'
    push_cast
    field_simp
    ring
  · have hflux : HasDerivAt (fun v => lswFlux v + 4 / 27 * (v * lswProfile v))
        (4 / 27 * (4 * lswProfile u + u * φ')) u := by
      refine ((hasDerivAt_lswFlux hu3).add (((hasDerivAt_id u).mul hφ).const_mul
        (4 / 27))).congr_deriv ?_
      simp only [id_eq]
      ring
    have h := (hflux.comp R ((hasDerivAt_id R).div_const ρ)).const_mul (α / ρ ^ 6)
    have e : (fun r => lswDensity α r₀ r t * growthRate α ρ r) =ᶠ[𝓝 R]
        fun r => α / ρ ^ 6 * ((fun v => lswFlux v + 4 / 27 * (v * lswProfile v)) ∘
          fun r => id r / ρ) r := by
      filter_upwards [eventually_gt_nhds hR] with r hr0
      have hv : 0 < r / ρ := div_pos hr0 hρ0
      simp only [Function.comp_apply, id_eq]
      rw [lswDensity, ← hρ, growthRate, ite_eq_left hr0, lswFlux_eq hv]
      have := hρ0.ne'
      have := hr0.ne'
      field_simp
      ring
    refine (h.congr_of_eventuallyEq e).congr_deriv ?_
    have := hρ0.ne'
    field_simp

/-! ## The mean radius and the volume -/

theorem lswProfile_of_ge {u : ℝ} (hu : 3 / 2 ≤ u) : lswProfile u = 0 := by
  rw [lswProfile, flatPow_of_nonpos (by linarith), mul_zero]

theorem lswProfile_pos {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) (3 / 2)) : 0 < lswProfile u :=
  mul_pos (mul_pos (pow_pos hu.1 2) (rpow_pos_of_pos (by linarith [hu.1]) _))
    (flatPow_pos (by linarith [hu.2]))

private theorem continuousOn_lswProfile : ContinuousOn lswProfile (Ioi (-3)) := fun _ hu =>
  (differentiableAt_lswProfile hu).continuousAt.continuousWithinAt

private theorem intervalIntegrable_lswProfile (n : ℕ) :
    IntervalIntegrable (fun u => u ^ n * lswProfile u) volume 0 (3 / 2) := by
  refine ContinuousOn.intervalIntegrable ((continuousOn_pow n).mul
    (continuousOn_lswProfile.mono fun u hu => ?_))
  rw [uIcc_of_le (by norm_num)] at hu
  exact lt_of_lt_of_le (by norm_num : (-3 : ℝ) < 0) hu.1

/-- The first moment of the profile equals its zeroth: the mean of `u = R/R_c` is `1`. -/
theorem integral_mul_lswProfile :
    ∫ u in (0 : ℝ)..3 / 2, u * lswProfile u = ∫ u in (0 : ℝ)..3 / 2, lswProfile u := by
  have h0 : (0 : ℝ) ≤ 3 / 2 := by norm_num
  have hd : ∀ u ∈ Ioo (0 : ℝ) (3 / 2),
      HasDerivAt (fun u => u ^ 3 * lswFlux u) (3 * (u * lswProfile u - lswProfile u)) u := by
    intro u hu
    refine ((hasDerivAt_pow 3 u).mul (hasDerivAt_lswFlux (by linarith [hu.1]))).congr_deriv ?_
    rw [lswFlux_eq hu.1]
    have := hu.1.ne'
    norm_num
    field_simp
    ring
  have hc : ContinuousOn (fun u => u ^ 3 * lswFlux u) (Icc 0 (3 / 2)) := fun u hu =>
    ((continuous_pow 3).continuousAt.mul
      (hasDerivAt_lswFlux (by linarith [hu.1])).continuousAt).continuousWithinAt
  have h1 := intervalIntegrable_lswProfile 1
  simp only [pow_one] at h1
  have h2 := intervalIntegrable_lswProfile 0
  simp only [pow_zero, one_mul] at h2
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0 hc hd
    ((h1.sub h2).const_mul 3)
  have hend : lswFlux (3 / 2) = 0 := by
    rw [lswFlux, flatPow_of_nonpos (sub_self _).le, mul_zero, mul_zero]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h1 h2, hend, mul_zero,
    zero_pow three_ne_zero, zero_mul, sub_zero] at h
  exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left three_ne_zero)

theorem integral_lswProfile_pos : 0 < ∫ u in (0 : ℝ)..3 / 2, lswProfile u := by
  have h := intervalIntegrable_lswProfile 0
  simp only [pow_zero, one_mul] at h
  exact intervalIntegral.intervalIntegral_pos_of_pos_on h (fun _ hu => lswProfile_pos hu)
    (by norm_num)

/-- A moment of the profile over all radii is the integral up to `3/2`. -/
private theorem setIntegral_Ioi_lswProfile (n : ℕ) :
    ∫ u in Ioi (0 : ℝ), u ^ n * lswProfile u = ∫ u in (0 : ℝ)..3 / 2, u ^ n * lswProfile u := by
  rw [intervalIntegral.integral_of_le (by norm_num)]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    fun u hu => ?_
  have : 3 / 2 ≤ u := le_of_lt (not_le.1 fun h => hu.2 ⟨hu.1, h⟩)
  rw [lswProfile_of_ge this, mul_zero]

/-- The moments of the density scale with powers of the critical radius. -/
theorem integral_pow_mul_lswDensity {α r₀ t : ℝ} (hα : 0 ≤ α) (hr : 0 < r₀) (ht : 0 ≤ t)
    (n : ℕ) :
    ∫ R in Ioi (0 : ℝ), R ^ n * lswDensity α r₀ R t
      = lswRadius (4 / 9 * α) r₀ t ^ n / lswRadius (4 / 9 * α) r₀ t ^ 3
        * ∫ u in (0 : ℝ)..3 / 2, u ^ n * lswProfile u := by
  have hρ0 : 0 < lswRadius (4 / 9 * α) r₀ t := lswRadius_pos (by positivity) hr ht
  set ρ := lswRadius (4 / 9 * α) r₀ t with hρ
  have h := integral_comp_mul_left_Ioi (fun u => u ^ n * lswProfile u) 0 (inv_pos.2 hρ0)
  rw [mul_zero, inv_inv, smul_eq_mul, setIntegral_Ioi_lswProfile] at h
  have e : (fun R => R ^ n * lswDensity α r₀ R t)
      = fun R => ρ ^ n / ρ ^ 4 * ((ρ⁻¹ * R) ^ n * lswProfile (ρ⁻¹ * R)) := by
    funext R
    rw [lswDensity, ← hρ, show ρ⁻¹ * R = R / ρ from inv_mul_eq_div ρ R, div_pow]
    have := hρ0.ne'
    field_simp
  rw [e, integral_const_mul, h]
  have := hρ0.ne'
  field_simp

/-- **The critical radius of the scaling solution is the mean radius** of the grains. -/
theorem lsw_mean_radius {α r₀ t : ℝ} (hα : 0 ≤ α) (hr : 0 < r₀) (ht : 0 ≤ t) :
    ∫ R in Ioi (0 : ℝ), R * lswDensity α r₀ R t
      = lswRadius (4 / 9 * α) r₀ t * ∫ R in Ioi (0 : ℝ), lswDensity α r₀ R t := by
  have h1 := integral_pow_mul_lswDensity hα hr ht 1
  have h0 := integral_pow_mul_lswDensity hα hr ht 0
  simp only [pow_one, pow_zero, one_mul] at h1 h0
  rw [h1, h0, integral_mul_lswProfile]
  ring

/-- **The volume of the grains is conserved** by the scaling solution. -/
theorem lsw_volume {α r₀ t : ℝ} (hα : 0 ≤ α) (hr : 0 < r₀) (ht : 0 ≤ t) :
    ∫ R in Ioi (0 : ℝ), R ^ 3 * lswDensity α r₀ R t
      = ∫ u in (0 : ℝ)..3 / 2, u ^ 3 * lswProfile u := by
  have hρ0 : 0 < lswRadius (4 / 9 * α) r₀ t := lswRadius_pos (by positivity) hr ht
  rw [integral_pow_mul_lswDensity hα hr ht, div_self (pow_ne_zero 3 hρ0.ne'), one_mul]

/-! ## Why `4/9` -/

/-- `z³ < γ (z − 1)` has a positive solution exactly if `γ > 27/4`. -/
theorem exists_cube_lt_iff {γ : ℝ} (hγ : 0 ≤ γ) :
    (∃ z : ℝ, 0 < z ∧ z ^ 3 < γ * (z - 1)) ↔ 27 / 4 < γ := by
  constructor
  · rintro ⟨z, hz, h⟩
    by_contra hle
    push Not at hle
    have h1 : 1 < z := by
      by_contra h1
      have := mul_nonpos_of_nonneg_of_nonpos hγ (sub_nonpos.2 (not_lt.1 h1))
      exact (pow_pos hz 3).not_ge (h.le.trans this)
    have h2 := mul_le_mul_of_nonneg_right hle (sub_pos.2 h1).le
    have h3 := mul_nonneg (by linarith : (0 : ℝ) ≤ z + 3) (sq_nonneg (z - 3 / 2))
    nlinarith
  · exact fun h => ⟨3 / 2, by norm_num, by linarith⟩

private theorem cube_sub_ge {γ z : ℝ} (hγ : 0 < γ) (hγ' : γ < 27 / 4) (hz : 0 ≤ z) :
    min (1 - 4 * γ / 27) (γ / 9) ≤ z ^ 3 - γ * (z - 1) := by
  have e : z ^ 3 - γ * (z - 1)
      = (1 - 4 * γ / 27) * z ^ 3 + 4 * γ / 27 * ((z + 3) * (z - 3 / 2) ^ 2) := by ring
  have h1 : (0 : ℝ) ≤ 1 - 4 * γ / 27 := by linarith
  have h2 : 0 ≤ 4 * γ / 27 * ((z + 3) * (z - 3 / 2) ^ 2) :=
    mul_nonneg (by positivity) (mul_nonneg (by linarith) (sq_nonneg _))
  rcases le_total 1 z with h | h
  · refine (min_le_left _ _).trans ?_
    rw [e]
    have := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 3) h) h1
    linarith
  · refine (min_le_right _ _).trans ?_
    rw [e]
    have h3 : 3 / 4 ≤ (z + 3) * (z - 3 / 2) ^ 2 := by
      have h4 : (1 / 4 : ℝ) ≤ (z - 3 / 2) ^ 2 := by nlinarith
      nlinarith
    have h5 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 4 * γ / 27 by positivity)
    have h6 := mul_nonneg h1 (pow_nonneg hz 3)
    linarith

/-- The rate of the cube of the radius relative to the critical one, `z = R/R_c`, for
`R_c³ = r₀³ + γ' t`: it is `(γ'/R_c³) (γ (z − 1) − z³)` with `γ = 3α/γ'`. -/
private theorem hasDerivAt_cube_relativeRadius {α γ' r₀ t : ℝ} {R : ℝ → ℝ} (hγ' : 0 < γ')
    (hr : 0 < r₀) (ht : 0 ≤ t) (hpos : 0 < R t)
    (hR : HasDerivAt R (growthRate α (lswRadius γ' r₀ t) (R t)) t) :
    HasDerivAt (fun s => R s ^ 3 / (r₀ ^ 3 + γ' * s)) (γ' / (r₀ ^ 3 + γ' * t) *
      (3 * α / γ' * (R t / lswRadius γ' r₀ t - 1) - (R t / lswRadius γ' r₀ t) ^ 3)) t := by
  have hx0 : 0 < r₀ ^ 3 + γ' * t :=
    add_pos_of_pos_of_nonneg (pow_pos hr 3) (mul_nonneg hγ'.le ht)
  have hxd : HasDerivAt (fun s => r₀ ^ 3 + γ' * s) γ' t :=
    (((hasDerivAt_id t).const_mul γ').const_add (r₀ ^ 3)).congr_deriv (mul_one _)
  refine ((hR.pow 3).div hxd hx0.ne').congr_deriv ?_
  have hρ3 : lswRadius γ' r₀ t ^ 3 = r₀ ^ 3 + γ' * t := lswRadius_cube hx0.le
  have := (lswRadius_pos hγ'.le hr ht).ne'
  have := hpos.ne'
  have := hγ'.ne'
  have := hx0.ne'
  rw [growthRate, ite_eq_left hpos, Pi.pow_apply, div_pow, hρ3]
  push_cast
  field_simp

/-- **Every grain vanishes** if the critical radius grows too fast: let `R_c³ = r₀³ + γ' t` with
`γ = 3α/γ' < 27/4`, and let `R` obey the law of growth and stay positive on `[0, T]`. Then `R/R_c`
decreases, and `T ≤ r₀³ (e^{z₀³/δ} − 1)/γ'`, where `z₀ = R(0)/r₀` and
`δ = min (1 − 4γ/27) (γ/9)`. -/
theorem grain_vanishes_of_lt {α γ' r₀ T : ℝ} (hα : 0 < α) (hγ' : 0 < γ') (hr : 0 < r₀)
    (hγ : 3 * α / γ' < 27 / 4) (hT : 0 ≤ T) {R : ℝ → ℝ} (hpos : ∀ t ∈ Icc 0 T, 0 < R t)
    (hR : ∀ t ∈ Icc 0 T, HasDerivAt R (growthRate α (lswRadius γ' r₀ t) (R t)) t) :
    AntitoneOn (fun t => R t / lswRadius γ' r₀ t) (Icc 0 T) ∧
      T ≤ r₀ ^ 3 * (exp ((R 0 / r₀) ^ 3 / min (1 - 4 * (3 * α / γ') / 27) (3 * α / γ' / 9)) - 1)
        / γ' := by
  set γ := 3 * α / γ' with hγdef
  have hγ0 : 0 < γ := div_pos (mul_pos (by norm_num) hα) hγ'
  set δ := min (1 - 4 * γ / 27) (γ / 9) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
  set x := fun t => r₀ ^ 3 + γ' * t with hx
  have hx0 : ∀ t ∈ Icc 0 T, 0 < x t := fun t ht =>
    add_pos_of_pos_of_nonneg (pow_pos hr 3) (mul_nonneg hγ'.le ht.1)
  have hxd : ∀ t, HasDerivAt x γ' t := fun t =>
    (((hasDerivAt_id t).const_mul γ').const_add (r₀ ^ 3)).congr_deriv (mul_one _)
  -- the cube of the relative radius
  set y := fun t => R t ^ 3 / x t with hy
  have hyd : ∀ t ∈ Icc 0 T, HasDerivAt y (γ' / x t *
      (γ * (R t / lswRadius γ' r₀ t - 1) - (R t / lswRadius γ' r₀ t) ^ 3)) t := fun t ht =>
    hasDerivAt_cube_relativeRadius hγ' hr ht.1 (hpos t ht) (hR t ht)
  have hyρ : ∀ t ∈ Icc 0 T, (R t / lswRadius γ' r₀ t) ^ 3 = y t := fun t ht => by
    rw [div_pow, lswRadius_cube (hx0 t ht).le]
  have hz0 : ∀ t ∈ Icc 0 T, 0 ≤ R t / lswRadius γ' r₀ t := fun t ht =>
    div_nonneg (hpos t ht).le (lswRadius_pos hγ'.le hr ht.1).le
  have hdec : ∀ t ∈ Icc 0 T,
      γ' / x t * (γ * (R t / lswRadius γ' r₀ t - 1) - (R t / lswRadius γ' r₀ t) ^ 3)
        ≤ -(δ * (γ' / x t)) := by
    intro t ht
    have h := cube_sub_ge hγ0 hγ (hz0 t ht)
    rw [mul_comm δ, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hγ'.le (hx0 t ht).le)
  have hyanti : AntitoneOn y (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun t ht => (hyd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hyd t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
    have ht' := interior_subset ht
    exact (hdec t ht').trans (neg_nonpos.2 (mul_nonneg hδ0.le
      (div_nonneg hγ'.le (hx0 t ht').le)))
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hTm : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  refine ⟨fun a ha b hb hab => ?_, ?_⟩
  · refine le_of_pow_le_pow_left₀ three_ne_zero (hz0 a ha) ?_
    rw [hyρ a ha, hyρ b hb]
    exact hyanti ha hb hab
  · have hW : AntitoneOn (fun t => y t + δ * log (x t)) (Icc 0 T) := by
      have hWd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => y t + δ * log (x t))
          (γ' / x t * (γ * (R t / lswRadius γ' r₀ t - 1) - (R t / lswRadius γ' r₀ t) ^ 3)
            + δ * (γ' / x t)) t := fun t ht =>
        (hyd t ht).add (((hxd t).log (hx0 t ht).ne').const_mul δ)
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
        (fun t ht => (hWd t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hWd t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
      have := hdec t (interior_subset ht)
      linarith
    have h := hW h0 hTm hT
    have hyT : 0 < y T := div_pos (pow_pos (hpos T hTm) 3) (hx0 T hTm)
    have hx00 : x 0 = r₀ ^ 3 := by simp [hx]
    have hy0 : y 0 = (R 0 / r₀) ^ 3 := by rw [hy, div_pow]; simp only [hx00]
    simp only [hx00, hy0] at h
    have hlog : log (x T / r₀ ^ 3) ≤ (R 0 / r₀) ^ 3 / δ := by
      rw [log_div (hx0 T hTm).ne' (pow_ne_zero 3 hr.ne'), le_div_iff₀ hδ0]
      linarith
    rw [log_le_iff_le_exp (div_pos (hx0 T hTm) (pow_pos hr 3)),
      div_le_iff₀ (pow_pos hr 3)] at hlog
    rw [le_div_iff₀ hγ']
    simp only [hx] at hlog
    linarith

end PhysicsMath.StatisticalMechanics.Nucleation
