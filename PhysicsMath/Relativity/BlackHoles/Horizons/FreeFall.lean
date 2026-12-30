module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import PhysicsMath.Relativity.BlackHoles.Horizons.Causality
public import PhysicsMath.Relativity.General.LocalGeodesic

/-!
# Free fall through the horizon

A body that falls radially into a Schwarzschild black hole, at rest at infinity, has in
Eddington–Finkelstein coordinates the velocity `u^v = 1/(1 + s)`, `u^r = -s` with `s = √(r_s/r)`, in
units of length (`τ` is `c` times the proper time). From the radius `r₀` at `τ = 0`,

`r(τ) = (r₀^(3/2) - (3/2) √r_s τ)^(2/3)`,
`v(τ) = v₀ - 2 r_s (w³/3 - w²/2 + w - log (1 + w))` with `w = √(r/r_s)`.

It passes the horizon after a finite proper time and reaches `r → 0` a further `(2/3) r_s` later,
less than the bound `π r_s/2` for any causal curve. For an observer far away, who uses the time
`x⁰ = v - r_*(r)`, it takes forever to reach the horizon.

## Physical assumptions
- Freely falling bodies move on geodesics (`General/Postulates.lean`).

## Inputs
The form of the metric (`eddingtonMatrix`).

## Main definitions
- `fallRadius`, `fallAdvancedTime`, `fallCurve`, `fallVelocity`
- `horizonTime`, `singularityTime`, `tortoise`

## Main results
- `metric_fallVelocity`: `g(u, u) = 1`
- `isGeodesicOn_fallCurve`
- `isFutureCausalEddingtonOn_fallCurve`
- `fallRadius_horizonTime`, `fallRadius_lt_iff`, `tendsto_fallRadius_singularityTime`
- `singularityTime_sub_horizonTime`, `singularityTime_sub_horizonTime_lt`
- `tendsto_staticTime_fallCurve`

## References
- D. Finkelstein, *Past-Future Asymmetry of the Gravitational Field of a Point Particle*,
  Phys. Rev. 110, 965 (1958)
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §102
-/

@[expose] public section

open scoped Matrix ContDiff Topology
open Filter Set PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.BlackHoles

/-- The radius `r(τ) = (r₀^(3/2) - (3/2) √r_s τ)^(2/3)`. -/
noncomputable def fallRadius (rs r₀ τ : ℝ) : ℝ := (r₀ * √r₀ - 3 / 2 * √rs * τ) ^ (2 / 3 : ℝ)

/-- The advanced time `v(τ) = v₀ - 2 r_s (w³/3 - w²/2 + w - log (1 + w))`, `w = √(r/r_s)`. -/
noncomputable def fallAdvancedTime (rs r₀ v₀ τ : ℝ) : ℝ :=
  let w := √(fallRadius rs r₀ τ / rs)
  v₀ - 2 * rs * (w ^ 3 / 3 - w ^ 2 / 2 + w - Real.log (1 + w))

/-- The worldline `(v(τ), r(τ), π/2, 0)` of the falling body. -/
noncomputable def fallCurve (rs r₀ v₀ τ : ℝ) : Fin 4 → ℝ :=
  ![fallAdvancedTime rs r₀ v₀ τ, fallRadius rs r₀ τ, Real.pi / 2, 0]

/-- The velocity `(1/(1 + s), -s, 0, 0)`, `s = √(r_s/r)`. -/
noncomputable def fallVelocity (rs r₀ τ : ℝ) : Fin 4 → ℝ :=
  ![(1 + √(rs / fallRadius rs r₀ τ))⁻¹, -√(rs / fallRadius rs r₀ τ), 0, 0]

/-- The proper time `2 (r₀^(3/2) - r_s^(3/2))/(3 √r_s)` at which the body passes the horizon. -/
noncomputable def horizonTime (rs r₀ : ℝ) : ℝ := 2 * (r₀ * √r₀ - rs * √rs) / (3 * √rs)

/-- The proper time `2 r₀^(3/2)/(3 √r_s)` at which the radius reaches zero. -/
noncomputable def singularityTime (rs r₀ : ℝ) : ℝ := 2 * (r₀ * √r₀) / (3 * √rs)

/-- The radius `r_* = r + r_s log (r/r_s - 1)` of Regge and Wheeler, with `r_*' = 1/f`. -/
noncomputable def tortoise (rs r : ℝ) : ℝ := r + rs * Real.log (r / rs - 1)

variable {rs r₀ v₀ τ r : ℝ}

/-- `r_*' = 1/(1 - r_s/r)` outside the horizon. -/
theorem hasDerivAt_tortoise (hrs : 0 < rs) (hr : rs < r) :
    HasDerivAt (tortoise rs) (1 - rs / r)⁻¹ r := by
  have h1 : r / rs - 1 ≠ 0 := (sub_pos.2 ((one_lt_div hrs).2 hr)).ne'
  refine ((hasDerivAt_id r).fun_add ((((hasDerivAt_id r).div_const rs).sub_const 1).log
    h1 |>.const_mul rs)).congr_deriv ?_
  have h2 : r ≠ 0 := (hrs.trans hr).ne'
  have h3 : r - rs ≠ 0 := (sub_pos.2 hr).ne'
  have h4 := hrs.ne'
  simp only [id_eq]
  field_simp
  ring

private theorem rpow_mul_sqrt {a : ℝ} (ha : 0 ≤ a) : (a * √a) ^ (2 / 3 : ℝ) = a := by
  have h : a * √a = a ^ (3 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' ha (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [h, ← Real.rpow_mul ha, show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, Real.rpow_one]

/-- At `τ = 0` the body is at `r₀`. -/
theorem fallRadius_zero (h : 0 ≤ r₀) : fallRadius rs r₀ 0 = r₀ := by
  rw [fallRadius, mul_zero, sub_zero, rpow_mul_sqrt h]

private theorem base_pos (hrs : 0 < rs) (hτ : τ < singularityTime rs r₀) :
    0 < r₀ * √r₀ - 3 / 2 * √rs * τ := by
  have hs := Real.sqrt_pos.2 hrs
  rw [singularityTime, lt_div_iff₀ (by positivity)] at hτ
  linear_combination (1 / 2 : ℝ) * hτ

theorem fallRadius_pos (hrs : 0 < rs) (hτ : τ < singularityTime rs r₀) :
    0 < fallRadius rs r₀ τ :=
  Real.rpow_pos_of_pos (base_pos hrs hτ) _

private theorem hasDerivAt_fallRadius (hrs : 0 < rs) (hτ : τ < singularityTime rs r₀) :
    HasDerivAt (fallRadius rs r₀) (-√(rs / fallRadius rs r₀ τ)) τ := by
  set X := r₀ * √r₀ - 3 / 2 * √rs * τ with hX
  have hX0 : 0 < X := base_pos hrs hτ
  have hr : fallRadius rs r₀ τ = X ^ (2 / 3 : ℝ) := rfl
  have hsq : √(fallRadius rs r₀ τ) = X ^ (1 / 3 : ℝ) := by
    rw [hr, Real.sqrt_eq_rpow, ← Real.rpow_mul hX0.le]
    norm_num
  have e : X ^ ((2 : ℝ) / 3 - 1) = (X ^ (1 / 3 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hX0.le]
    norm_num
  refine ((((hasDerivAt_id τ).const_mul (3 / 2 * √rs)).const_sub (r₀ * √r₀)).rpow_const
    (p := 2 / 3) (Or.inl hX0.ne')).congr_deriv ?_
  simp only [id_eq]
  rw [← hX, e, Real.sqrt_div hrs.le, hsq]
  ring

/-- With `w = √(r/r_s)`: `s = 1/w`, `r = r_s w²` and `dw/dτ = -1/(2 r_s w²)`. -/
private theorem fall_facts (hrs : 0 < rs) (hτ : τ < singularityTime rs r₀) :
    0 < √(fallRadius rs r₀ τ / rs)
      ∧ √(rs / fallRadius rs r₀ τ) = (√(fallRadius rs r₀ τ / rs))⁻¹
      ∧ fallRadius rs r₀ τ = rs * √(fallRadius rs r₀ τ / rs) ^ 2
      ∧ HasDerivAt (fun τ => √(fallRadius rs r₀ τ / rs))
        (-(2 * rs * √(fallRadius rs r₀ τ / rs) ^ 2)⁻¹) τ := by
  have hr := fallRadius_pos hrs hτ
  have hq : 0 < fallRadius rs r₀ τ / rs := div_pos hr hrs
  have hw := Real.sqrt_pos.2 hq
  have hs : √(rs / fallRadius rs r₀ τ) = (√(fallRadius rs r₀ τ / rs))⁻¹ := by
    rw [← Real.sqrt_inv, inv_div]
  refine ⟨hw, hs, ?_, ?_⟩
  · rw [Real.sq_sqrt hq.le]
    field_simp
  · refine (((hasDerivAt_fallRadius hrs hτ).div_const rs).sqrt hq.ne').congr_deriv ?_
    rw [hs]
    have := hrs.ne'
    have := hw.ne'
    field_simp

private theorem hasDerivAt_fallAdvancedTime (hrs : 0 < rs) (hτ : τ < singularityTime rs r₀) :
    HasDerivAt (fallAdvancedTime rs r₀ v₀) (1 + √(rs / fallRadius rs r₀ τ))⁻¹ τ := by
  obtain ⟨hw, hs, -, hd⟩ := fall_facts hrs hτ
  have h1 : 1 + √(fallRadius rs r₀ τ / rs) ≠ 0 := (add_pos one_pos hw).ne'
  refine (((((((hd.fun_pow 3).div_const 3).fun_sub ((hd.fun_pow 2).div_const 2)).fun_add hd).fun_sub
    ((hd.const_add 1).log h1)).const_mul (2 * rs)).const_sub v₀).congr_deriv ?_
  rw [hs]
  have := hrs.ne'
  have := hw.ne'
  push_cast
  field_simp
  ring

private theorem hasDerivAt_fallCurve (hrs : 0 < rs) (hτ : τ < singularityTime rs r₀) :
    HasDerivAt (fallCurve rs r₀ v₀) (fallVelocity rs r₀ τ) τ := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · exact hasDerivAt_fallAdvancedTime hrs hτ
  · exact hasDerivAt_fallRadius hrs hτ
  · exact hasDerivAt_const τ (Real.pi / 2)
  · exact hasDerivAt_const τ (0 : ℝ)

private theorem fallCurve_mem (hrs : 0 < rs) (hτ : τ < singularityTime rs r₀) :
    fallCurve rs r₀ v₀ τ ∈ eddingtonDomain :=
  ⟨fallRadius_pos hrs hτ, half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩

/-- **`τ` is the proper time**: `g(u, u) = 1`. -/
theorem metric_fallVelocity (hrs : 0 < rs) (hτ : τ < singularityTime rs r₀) :
    fallVelocity rs r₀ τ ⬝ᵥ (eddingtonMatrix (fun r => 1 - rs / r) (fallCurve rs r₀ v₀ τ)
      *ᵥ fallVelocity rs r₀ τ) = 1 := by
  obtain ⟨hw, hs, hr, -⟩ := fall_facts hrs hτ
  have h1 : fallCurve rs r₀ v₀ τ 1 = fallRadius rs r₀ τ := rfl
  have hf : 1 - rs / fallRadius rs r₀ τ = 1 - √(rs / fallRadius rs r₀ τ) ^ 2 := by
    rw [Real.sq_sqrt (div_nonneg hrs.le (fallRadius_pos hrs hτ).le)]
  rw [eddington_norm, h1]
  simp only [fallVelocity, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hf]
  have h2 : 1 + √(rs / fallRadius rs r₀ τ) ≠ 0 :=
    (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)).ne'
  field_simp
  ring

/-- **The curve is a geodesic** of the Eddington–Finkelstein metric, also at the horizon and
inside. -/
theorem isGeodesicOn_fallCurve (hrs : 0 < rs) (hf : ContDiffOn ℝ ∞ (fun r => 1 - rs / r) (Ioi 0)) :
    IsGeodesicOn (eddingtonMetric _ hf) (fallCurve rs r₀ v₀) (Iio (singularityTime rs r₀)) := by
  refine ⟨fun τ hτ => fallCurve_mem hrs hτ,
    fun τ hτ => (hasDerivAt_fallCurve hrs hτ).differentiableAt,
    fun τ (hτ : τ < singularityTime rs r₀) => ?_⟩
  have heq : deriv (fallCurve rs r₀ v₀) =ᶠ[𝓝 τ] fallVelocity rs r₀ :=
    Filter.eventually_of_mem (isOpen_Iio.mem_nhds hτ) fun t ht =>
      (hasDerivAt_fallCurve hrs ht).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  obtain ⟨hw, hs, hr, hd⟩ := fall_facts hrs hτ
  set w := √(fallRadius rs r₀ τ / rs) with hwdef
  have hr0 := fallRadius_pos hrs hτ
  have hsd : HasDerivAt (fun t => √(rs / fallRadius rs r₀ t)) (2 * rs * w ^ 4)⁻¹ τ := by
    have h : (fun t => √(rs / fallRadius rs r₀ t))
        =ᶠ[𝓝 τ] fun t => (√(fallRadius rs r₀ t / rs))⁻¹ :=
      Filter.Eventually.of_forall fun t => by
        beta_reduce
        rw [← Real.sqrt_inv, inv_div]
    refine ((hd.fun_inv hw.ne').congr_of_eventuallyEq h).congr_deriv ?_
    rw [← hwdef]
    have := hrs.ne'
    have := hw.ne'
    field_simp
  have h1 : fallCurve rs r₀ v₀ τ 1 = fallRadius rs r₀ τ := rfl
  have key : ∀ r : ℝ, r ≠ 0 → deriv (fun r => 1 - rs / r) r = rs / r ^ 2 := fun r h => by
    refine (((hasDerivAt_const r rs).fun_div (hasDerivAt_id r) h).const_sub 1).deriv.trans ?_
    simp only [id_eq]
    ring
  have hfd := key _ hr0.ne'
  have h1w : 1 + w⁻¹ ≠ 0 := (add_pos one_pos (inv_pos.2 hw)).ne'
  have hw1 : w + 1 ≠ 0 := (add_pos hw one_pos).ne'
  -- the geodesic term
  have hG : geodesicTerm (eddingtonMetric _ hf) (fallCurve rs r₀ v₀ τ) (fallVelocity rs r₀ τ)
      = ![(2 * rs * w ^ 4)⁻¹ / (1 + w⁻¹) ^ 2, (2 * rs * w ^ 4)⁻¹, 0, 0] := by
    have hv : fallVelocity rs r₀ τ = ![(1 + w⁻¹)⁻¹, -w⁻¹, 0, 0] := by rw [fallVelocity, hs]
    obtain ⟨h0, h01⟩ := christoffel_eddingtonMetric_radial hf (fallCurve_mem (v₀ := v₀) hrs hτ)
      (1 + w⁻¹)⁻¹ (-w⁻¹)
    rw [geodesicTerm, hv, Fin.sum_univ_four, h0, h01, h1, hfd]
    have hfw : 1 - rs / fallRadius rs r₀ τ = 1 - (w ^ 2)⁻¹ := by
      have := hrs.ne'
      rw [hr]
      field_simp
    ext i
    fin_cases i <;> simp [hfw] <;> rw [hr] <;> have := hrs.ne' <;> have := hw.ne' <;>
      field_simp; ring
  rw [(hasDerivAt_fallCurve hrs hτ).deriv, hG]
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · refine ((hsd.const_add 1).fun_inv (by rw [hs]; exact h1w)).congr_deriv ?_
    rw [hs]
    simp [neg_div]
  · exact hsd.fun_neg
  · refine (hasDerivAt_const τ (0 : ℝ)).congr_deriv ?_
    simp
  · refine (hasDerivAt_const τ (0 : ℝ)).congr_deriv ?_
    simp

/-- **The falling body moves on a causal curve towards the future**, through the horizon. -/
theorem isFutureCausalEddingtonOn_fallCurve (hrs : 0 < rs) {s : Set ℝ}
    (hs : s ⊆ Iio (singularityTime rs r₀)) :
    IsFutureCausalEddingtonOn (fun r => 1 - rs / r) (fallCurve rs r₀ v₀) (fallVelocity rs
      r₀) s := by
  intro τ hτ
  have h0 : 0 < (1 + √(rs / fallRadius rs r₀ τ))⁻¹ :=
    inv_pos.2 (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _))
  exact ⟨fallCurve_mem hrs (hs hτ), hasDerivAt_fallCurve hrs (hs hτ),
    by rw [metric_fallVelocity hrs (hs hτ)]; exact zero_le_one, h0.le, fun h => absurd h h0.ne'⟩

/-! ### The horizon and the singularity -/

theorem horizonTime_lt_singularityTime (hrs : 0 < rs) :
    horizonTime rs r₀ < singularityTime rs r₀ := by
  have hs := Real.sqrt_pos.2 hrs
  rw [horizonTime, singularityTime]
  exact div_lt_div_of_pos_right (by nlinarith [mul_pos hrs hs]) (by positivity)

private theorem base_horizonTime (hrs : 0 < rs) :
    r₀ * √r₀ - 3 / 2 * √rs * horizonTime rs r₀ = rs * √rs := by
  have := (Real.sqrt_pos.2 hrs).ne'
  rw [horizonTime]
  field_simp
  ring

/-- **The body reaches the horizon at a finite proper time.** -/
theorem fallRadius_horizonTime (hrs : 0 < rs) : fallRadius rs r₀ (horizonTime rs r₀) = rs := by
  rw [fallRadius, base_horizonTime hrs, rpow_mul_sqrt hrs.le]

/-- It is outside before and inside after that time. -/
theorem fallRadius_lt_iff (hrs : 0 < rs) (hτ : τ < singularityTime rs r₀) :
    fallRadius rs r₀ τ < rs ↔ horizonTime rs r₀ < τ := by
  have hs := Real.sqrt_pos.2 hrs
  have h : fallRadius rs r₀ τ < rs
      ↔ fallRadius rs r₀ τ < fallRadius rs r₀ (horizonTime rs r₀) := by
    rw [fallRadius_horizonTime hrs]
  rw [h, fallRadius, fallRadius, Real.rpow_lt_rpow_iff (base_pos hrs hτ).le
    (base_pos hrs (horizonTime_lt_singularityTime hrs)).le (by norm_num),
    sub_lt_sub_iff_left, mul_lt_mul_iff_right₀ (by positivity)]

/-- The radius goes to zero at `singularityTime`. -/
theorem tendsto_fallRadius_singularityTime (hrs : 0 < rs) :
    Tendsto (fallRadius rs r₀) (𝓝 (singularityTime rs r₀)) (𝓝 0) := by
  have hc : Continuous (fallRadius rs r₀) := by
    unfold fallRadius
    exact (by fun_prop : Continuous fun τ : ℝ => r₀ * √r₀ - 3 / 2 * √rs * τ).rpow_const
      fun _ => Or.inr (by norm_num)
  have h0 : fallRadius rs r₀ (singularityTime rs r₀) = 0 := by
    have e : r₀ * √r₀ - 3 / 2 * √rs * singularityTime rs r₀ = 0 := by
      have := (Real.sqrt_pos.2 hrs).ne'
      rw [singularityTime]
      field_simp
      ring
    rw [fallRadius, e, Real.zero_rpow (by norm_num)]
  exact h0 ▸ hc.tendsto _

/-- **From the horizon to `r = 0` it takes `(2/3) r_s`.** -/
theorem singularityTime_sub_horizonTime (hrs : 0 < rs) :
    singularityTime rs r₀ - horizonTime rs r₀ = 2 / 3 * rs := by
  have := (Real.sqrt_pos.2 hrs).ne'
  rw [singularityTime, horizonTime]
  field_simp
  ring

/-- This is less than the bound `π r_s/2` of `IsFutureCausalEddingtonOn.properTime_le`. -/
theorem singularityTime_sub_horizonTime_lt (hrs : 0 < rs) :
    singularityTime rs r₀ - horizonTime rs r₀ < Real.pi * rs / 2 := by
  rw [singularityTime_sub_horizonTime hrs]
  nlinarith [mul_le_mul_of_nonneg_right Real.two_le_pi hrs.le]

/-- **For an observer far away the body never reaches the horizon**: the time `x⁰ = v - r_*(r)`
tends to `+∞` as the body approaches it. -/
theorem tendsto_staticTime_fallCurve (hrs : 0 < rs) :
    Tendsto (fun τ => fallAdvancedTime rs r₀ v₀ τ - tortoise rs (fallRadius rs r₀ τ))
      (𝓝[<] horizonTime rs r₀) atTop := by
  set τh := horizonTime rs r₀ with hτh
  have hlt : τh < singularityTime rs r₀ := horizonTime_lt_singularityTime hrs
  have hr : Tendsto (fallRadius rs r₀) (𝓝[<] τh) (𝓝 rs) := by
    have h := (hasDerivAt_fallRadius hrs hlt).continuousAt.tendsto
    rw [hτh, fallRadius_horizonTime hrs] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hv : Tendsto (fallAdvancedTime rs r₀ v₀) (𝓝[<] τh) (𝓝 (fallAdvancedTime rs r₀ v₀ τh)) :=
    (hasDerivAt_fallAdvancedTime hrs hlt).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hq : Tendsto (fun τ => fallRadius rs r₀ τ / rs - 1) (𝓝[<] τh) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (hr.div_const rs).sub_const 1
      rwa [div_self hrs.ne', sub_self] at h
    · filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ < τh)
      have h1 : τ < singularityTime rs r₀ := hτ.trans hlt
      have h2 : rs < fallRadius rs r₀ τ := by
        have h3 : fallRadius rs r₀ τh < fallRadius rs r₀ τ :=
          Real.rpow_lt_rpow (base_pos hrs hlt).le (sub_lt_sub_left
            (mul_lt_mul_of_pos_left hτ (mul_pos (by norm_num) (Real.sqrt_pos.2 hrs))) _)
            (by norm_num)
        rwa [hτh, fallRadius_horizonTime hrs] at h3
      exact sub_pos.2 ((one_lt_div hrs).2 h2)
  have hlog := (Real.tendsto_log_nhdsGT_zero.comp hq).const_mul_atBot hrs
  have h := tendsto_neg_atBot_atTop.comp (hlog.atBot_add (hr.neg.neg))
  refine (hv.sub_const 0 |>.add_atTop h).congr fun τ => ?_
  simp only [Function.comp_apply, tortoise]
  ring

end PhysicsMath.Relativity.BlackHoles
