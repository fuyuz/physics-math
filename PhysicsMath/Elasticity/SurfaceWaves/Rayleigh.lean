module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Real.Sqrt
public import PhysicsMath.Elasticity.SurfaceWaves.Basic

/-!
# Rayleigh's wave

A wave that is bound to the free surface `z = 0` of the half space `z ≤ 0`. With `ξ = ρ c²/mu` and
`κ = mu/(lam + 2 mu)`, the decay with depth is given by `q = √(1 - κξ)` for the longitudinal part
and `s = √(1 - ξ)` for the transverse part. The surface is free of traction iff
`(2 - ξ)² = 4 √(1 - ξ) √(1 - κξ)`, which has exactly one solution `ξ` in `(0, 1)` if
`lam + mu > 0`. So there is one speed, below both speeds in the bulk, and it does not depend on the
wavelength.

## Physical assumptions
- The equation of Navier and Cauchy `SolvesNavierCauchy` without body force.
- The surface `z = 0` is free: `σ · e_z = 0`.

## Main definitions
- `rayleighWave k q s c`
- `IsSurfaceFree lam mu u`
- `rayleighCubic κ ξ`

## Main results
- `solvesNavierCauchy_rayleighWave`
- `isSurfaceFree_rayleighWave_iff`: Rayleigh's equation
- `rayleighEquation_iff_cubic`, `existsUnique_rayleighRoot`
- `exists_rayleigh_speed`: one speed for all wave numbers
- `rayleighRoot_of_lam_eq_mu`: `c = c_t √(2 - 2/√3)` for `lam = mu`
- `rayleighRoot_mem_Ioo_of_nonneg`: `0.87 c_t < c < 0.96 c_t` for `lam ≥ 0`
- `rayleighWave_ellipse`: at the surface the particles move on ellipses, against the direction of
  a rolling wheel

## References
- Lord Rayleigh, *On Waves Propagated along the Plane Surface of an Elastic Solid*,
  Proc. Lond. Math. Soc. **s1-17**, 4 (1885)
- L. D. Landau, E. M. Lifshitz, *Theory of Elasticity*, §24
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics PhysicsMath.Elasticity.Linear
  PhysicsMath.Elasticity.Statics
open Real Set Filter
open scoped Topology

namespace PhysicsMath.Elasticity.SurfaceWaves

variable {ρ lam mu k q s c ξ κ z : ℝ}

/-- The profile of the displacement along the direction of travel. -/
noncomputable def rayleighU (k q s z : ℝ) : ℝ :=
  exp (k * q * z) - 2 * q * s / (1 + s ^ 2) * exp (k * s * z)

/-- The profile of the displacement normal to the surface. -/
noncomputable def rayleighW (k q s z : ℝ) : ℝ :=
  q * (exp (k * q * z) - 2 / (1 + s ^ 2) * exp (k * s * z))

/-- **Rayleigh's wave** with the decay rates `kq` and `ks`. -/
noncomputable def rayleighWave (k q s c : ℝ) : VectorField :=
  surfaceWave k c (rayleighU k q s) (fun _ => 0) (rayleighW k q s)

/-- The surface `z = 0` is free of traction: `σ_i3 = 0` on it. -/
def IsSurfaceFree (lam mu : ℝ) (u : VectorField) : Prop :=
  ∀ x : Event, x 3 = 0 → ∀ i, stress lam mu u x i 2 = 0

private theorem contDiff_rayleighU : ContDiff ℝ 2 (rayleighU k q s) := by
  unfold rayleighU
  fun_prop

private theorem contDiff_rayleighW : ContDiff ℝ 2 (rayleighW k q s) := by
  unfold rayleighW
  fun_prop

private theorem hasDerivAt_two_exp (a b α β z : ℝ) :
    HasDerivAt (fun z => a * exp (α * z) - b * exp (β * z))
      (a * α * exp (α * z) - b * β * exp (β * z)) z := by
  have h : ∀ γ : ℝ, HasDerivAt (fun z => exp (γ * z)) (exp (γ * z) * γ) z := fun γ => by
    simpa using ((hasDerivAt_id z).const_mul γ).exp
  refine (((h α).const_mul a).sub ((h β).const_mul b)).congr_deriv ?_
  ring

private theorem deriv_two_exp (a b α β : ℝ) :
    deriv (fun z => a * exp (α * z) - b * exp (β * z))
      = fun z => a * α * exp (α * z) - b * β * exp (β * z) :=
  funext fun z => (hasDerivAt_two_exp a b α β z).deriv

private theorem rayleighU_eq : rayleighU k q s
    = fun z => 1 * exp (k * q * z) - 2 * q * s / (1 + s ^ 2) * exp (k * s * z) := by
  funext z
  rw [rayleighU, one_mul]

private theorem rayleighW_eq : rayleighW k q s
    = fun z => q * exp (k * q * z) - q * (2 / (1 + s ^ 2)) * exp (k * s * z) := by
  funext z
  rw [rayleighW]
  ring

private theorem one_add_sq_pos (s : ℝ) : (0 : ℝ) < 1 + s ^ 2 := by positivity

/-- **Rayleigh's wave solves the equations of motion**, for the decay rates
`q = √(1 - c²/c_l²)` and `s = √(1 - c²/c_t²)`. -/
theorem solvesNavierCauchy_rayleighWave (hq : (lam + 2 * mu) * (1 - q ^ 2) = ρ * c ^ 2)
    (hs : mu * (1 - s ^ 2) = ρ * c ^ 2) :
    SolvesNavierCauchy ρ lam mu 0 (rayleighWave k q s c) := by
  have h0 : ContDiff ℝ 2 (fun _ : ℝ => (0 : ℝ)) := contDiff_const
  rw [rayleighWave, solvesNavierCauchy_iff_forall_isSolutionAt
    (contDiff_surfaceWave contDiff_rayleighU h0 contDiff_rayleighW)]
  intro x
  have hne := (one_add_sq_pos s).ne'
  have hP : SatisfiesProfileEquations ρ lam mu k c (rayleighU k q s) (fun _ => 0)
      (rayleighW k q s) (x 3) := by
    have hρ : ρ * (k * c) ^ 2 = k ^ 2 * (ρ * c ^ 2) := by ring
    constructor
    · rw [rayleighU_eq, rayleighW_eq, deriv_two_exp, deriv_two_exp, deriv_two_exp, hρ]
      beta_reduce
      generalize exp (k * q * x 3) = e, exp (k * s * x 3) = f
      field_simp
      linear_combination k ^ 2 * (e * (1 + s ^ 2)) * hq - k ^ 2 * (2 * q * s * f) * hs
    · simp
    · rw [rayleighU_eq, rayleighW_eq, deriv_two_exp, deriv_two_exp, deriv_two_exp, hρ]
      beta_reduce
      generalize exp (k * q * x 3) = e, exp (k * s * x 3) = f
      field_simp
      linear_combination k ^ 2 * q * (e * (1 + s ^ 2)) * hq - k ^ 2 * q * (2 * f) * hs
  exact isSolutionAt_surfaceWave contDiff_rayleighU h0 contDiff_rayleighW hP

/-- The traction on the surface: the shear stress vanishes identically, the normal stress is
proportional to `(2 - ξ)² - 4 q s`. -/
private theorem stress_rayleighWave (hmu : mu ≠ 0)
    (hq : (lam + 2 * mu) * (1 - q ^ 2) = ρ * c ^ 2) (hs : mu * (1 - s ^ 2) = ρ * c ^ 2)
    (x : Event) (hx : x 3 = 0) (i : Fin 3) :
    stress lam mu (rayleighWave k q s c) x i 2
      = (![0, 0, k * mu * ((2 - ρ * c ^ 2 / mu) ^ 2 - 4 * s * q) / (1 + s ^ 2)
          * sin (phase k c x)] : Fin 3 → ℝ) i := by
  have hne := (one_add_sq_pos s).ne'
  have h0 : Differentiable ℝ (fun _ : ℝ => (0 : ℝ)) := differentiable_const _
  rw [rayleighWave, stress_surfaceWave (contDiff_rayleighU.differentiable two_ne_zero) h0
    (contDiff_rayleighW.differentiable two_ne_zero), hx]
  have hU : deriv (rayleighU k q s) 0 = k * q - 2 * q * s / (1 + s ^ 2) * (k * s) := by
    rw [rayleighU_eq, deriv_two_exp]
    simp
  have hW : deriv (rayleighW k q s) 0 = q * (k * q) - q * (2 / (1 + s ^ 2)) * (k * s) := by
    rw [rayleighW_eq, deriv_two_exp]
    simp
  have hU0 : rayleighU k q s 0 = 1 - 2 * q * s / (1 + s ^ 2) := by simp [rayleighU]
  have hW0 : rayleighW k q s 0 = q * (1 - 2 / (1 + s ^ 2)) := by simp [rayleighW]
  have h1 : k * q - 2 * q * s / (1 + s ^ 2) * (k * s) + k * (q * (1 - 2 / (1 + s ^ 2))) = 0 := by
    field_simp
    ring
  have h2 : lam * (q * (k * q) - q * (2 / (1 + s ^ 2)) * (k * s)
        - k * (1 - 2 * q * s / (1 + s ^ 2)))
        + 2 * mu * (q * (k * q) - q * (2 / (1 + s ^ 2)) * (k * s))
      = k * mu * ((2 - ρ * c ^ 2 / mu) ^ 2 - 4 * s * q) / (1 + s ^ 2) := by
    have h3 : ρ * c ^ 2 / mu = 1 - s ^ 2 := by
      rw [← hs]
      field_simp
    rw [h3]
    field_simp
    linear_combination (-(k * (1 + s ^ 2))) * hq + k * (1 + s ^ 2) * hs
  fin_cases i
  · simp [hU, hW0, h1]
  · simp
  · simp only [Fin.reduceFinMk, Matrix.cons_val, hW, hU0, h2]

/-- **Rayleigh's equation**: the surface is free of traction iff
`(2 - ξ)² = 4 s q`, where `ξ = ρ c²/mu`, `q = √(1 - c²/c_l²)` and `s = √(1 - c²/c_t²)`. -/
theorem isSurfaceFree_rayleighWave_iff (hmu : mu ≠ 0) (hk : k ≠ 0)
    (hq : (lam + 2 * mu) * (1 - q ^ 2) = ρ * c ^ 2) (hs : mu * (1 - s ^ 2) = ρ * c ^ 2) :
    IsSurfaceFree lam mu (rayleighWave k q s c)
      ↔ (2 - ρ * c ^ 2 / mu) ^ 2 = 4 * s * q := by
  have hne := (one_add_sq_pos s).ne'
  constructor
  · intro h
    obtain ⟨x, hx, hθ⟩ : ∃ x : Event, x 3 = 0 ∧ phase k c x = π / 2 :=
      ⟨![0, π / 2 / k, 0, 0], rfl, by simp [phase]; field_simp⟩
    have h1 := h x hx 2
    rw [stress_rayleighWave hmu hq hs x hx] at h1
    simp only [Matrix.cons_val, hθ, sin_pi_div_two, mul_one, div_eq_zero_iff,
      hne, or_false, mul_eq_zero, hk, hmu, false_or] at h1
    exact sub_eq_zero.1 h1
  · intro h x hx i
    rw [stress_rayleighWave hmu hq hs x hx]
    fin_cases i <;> simp [h]

/-- The wave decays into the body: both profiles vanish for `z → -∞`. -/
theorem tendsto_rayleigh_profiles (hk : 0 < k) (hq : 0 < q) (hs : 0 < s) :
    Tendsto (rayleighU k q s) atBot (𝓝 0) ∧ Tendsto (rayleighW k q s) atBot (𝓝 0) := by
  have h : ∀ γ : ℝ, 0 < γ → Tendsto (fun z => exp (γ * z)) atBot (𝓝 0) := fun γ hγ =>
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hγ)
  constructor
  · have := (h _ (mul_pos hk hq)).sub ((h _ (mul_pos hk hs)).const_mul (2 * q * s / (1 + s ^ 2)))
    rw [mul_zero, sub_zero] at this
    exact this
  · have := ((h _ (mul_pos hk hq)).sub
      ((h _ (mul_pos hk hs)).const_mul (2 / (1 + s ^ 2)))).const_mul q
    rw [mul_zero, sub_zero, mul_zero] at this
    exact this

/-- At the surface the particles move on **ellipses** with the half axes `α = 1 - 2qs/(1+s²) > 0`
along the direction of travel and `|β|`, `β = q (1 - 2/(1+s²)) < 0`, normal to the surface. The
signs are opposite: with `z` upwards and the wave running towards `+x`, a particle at the top of its
ellipse moves towards `-x`, against the direction of a rolling wheel. -/
theorem rayleighWave_ellipse (hq : 0 < q) (hq1 : q < 1) (hs : 0 ≤ s) (hs1 : s < 1) (x : Event)
    (hx : x 3 = 0) :
    let α := 1 - 2 * q * s / (1 + s ^ 2)
    let β := q * (1 - 2 / (1 + s ^ 2))
    0 < α ∧ β < 0 ∧ rayleighWave k q s c x 0 = α * cos (phase k c x)
      ∧ rayleighWave k q s c x 2 = β * sin (phase k c x)
      ∧ (rayleighWave k q s c x 0 / α) ^ 2 + (rayleighWave k q s c x 2 / β) ^ 2 = 1 := by
  intro α β
  have hpos := one_add_sq_pos s
  have hα : 0 < α := by
    refine sub_pos.2 ((div_lt_one hpos).2 ?_)
    nlinarith [mul_le_mul_of_nonneg_right hq1.le hs, mul_pos (sub_pos.2 hs1) (sub_pos.2 hs1)]
  have hβ : β < 0 := by
    refine mul_neg_of_pos_of_neg hq (sub_neg.2 ((one_lt_div hpos).2 ?_))
    nlinarith
  have h0 : rayleighWave k q s c x 0 = α * cos (phase k c x) := by
    change rayleighU k q s (x 3) * cos (phase k c x) = _
    simp [rayleighU, hx, α]
  have h2 : rayleighWave k q s c x 2 = β * sin (phase k c x) := by
    change rayleighW k q s (x 3) * sin (phase k c x) = _
    simp [rayleighW, hx, β]
  refine ⟨hα, hβ, h0, h2, ?_⟩
  rw [h0, h2, mul_div_cancel_left₀ _ hα.ne', mul_div_cancel_left₀ _ hβ.ne, cos_sq_add_sin_sq]

/-! ### Rayleigh's equation -/

/-- The cubic `ξ³ - 8ξ² + (24 - 16κ) ξ - 16 (1 - κ)`. -/
def rayleighCubic (κ ξ : ℝ) : ℝ := ξ ^ 3 - 8 * ξ ^ 2 + (24 - 16 * κ) * ξ - 16 * (1 - κ)

/-- For `ξ ≠ 0` Rayleigh's equation is equivalent to the cubic. -/
theorem rayleighEquation_iff_cubic (hξ : ξ ≠ 0) (hξ1 : ξ ≤ 1) (hκ : κ * ξ ≤ 1) :
    (2 - ξ) ^ 2 = 4 * √(1 - ξ) * √(1 - κ * ξ) ↔ rayleighCubic κ ξ = 0 := by
  have h1 : 0 ≤ 1 - ξ := sub_nonneg.2 hξ1
  have h2 : 0 ≤ 1 - κ * ξ := sub_nonneg.2 hκ
  have h3 : (4 * √(1 - ξ) * √(1 - κ * ξ)) ^ 2 = 16 * (1 - ξ) * (1 - κ * ξ) := by
    rw [mul_pow, mul_pow, sq_sqrt h1, sq_sqrt h2]
    ring
  have h4 : ((2 - ξ) ^ 2) ^ 2 - 16 * (1 - ξ) * (1 - κ * ξ) = ξ * rayleighCubic κ ξ := by
    unfold rayleighCubic
    ring
  rw [← sq_eq_sq₀ (sq_nonneg _) (by positivity), h3, ← sub_eq_zero, h4, mul_eq_zero,
    or_iff_right hξ]

/-- **There is exactly one root in `(0, 1)`** if `κ < 1`, that is `lam + mu > 0`. -/
theorem existsUnique_rayleighRoot (hκ : κ < 1) : ∃! ξ, ξ ∈ Ioo 0 1 ∧ rayleighCubic κ ξ = 0 := by
  have h0 : rayleighCubic κ 0 < 0 := by
    have : rayleighCubic κ 0 = -16 * (1 - κ) := by unfold rayleighCubic; ring
    linarith
  have h1 : rayleighCubic κ 1 = 1 := by unfold rayleighCubic; ring
  have hcont : Continuous (rayleighCubic κ) := by unfold rayleighCubic; fun_prop
  obtain ⟨ξ, hξ, hr⟩ := intermediate_value_Ioo zero_le_one hcont.continuousOn
    (show (0 : ℝ) ∈ Ioo (rayleighCubic κ 0) (rayleighCubic κ 1) from
      ⟨h0, by rw [h1]; exact one_pos⟩)
  refine ⟨ξ, ⟨hξ, hr⟩, fun y ⟨hy, hyr⟩ => ?_⟩
  by_contra hne
  -- with two roots `ξ` and `y` the third one is `8 - ξ - y > 1`, and the cubic is negative at `1`
  have hfac : (y - ξ) * (y ^ 2 + y * ξ + ξ ^ 2 - 8 * (y + ξ) + 24 - 16 * κ) = 0 := by
    have : rayleighCubic κ y - rayleighCubic κ ξ = 0 := by rw [hyr, hr, sub_self]
    unfold rayleighCubic at this
    linear_combination this
  have hq := (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 hne)
  have h2 : rayleighCubic κ 1 = (1 - ξ) * (1 - y) * (1 - (8 - ξ - y)) := by
    have hr' := hr
    unfold rayleighCubic at hr' ⊢
    linear_combination hr' + (1 - ξ) * hq
  have h3 : (1 - ξ) * (1 - y) * (1 - (8 - ξ - y)) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (sub_pos.2 hξ.2) (sub_pos.2 hy.2))
      (by linarith [hξ.2, hy.2])
  linarith

/-- For `lam = mu`, that is `κ = 1/3`, the root is `2 - 2/√3`, so `c ≈ 0.919 c_t`. -/
theorem rayleighRoot_of_lam_eq_mu (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    rayleighCubic (1 / 3) ξ = 0 ↔ ξ = 2 - 2 / √3 := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hs : (0 : ℝ) < √3 := by positivity
  have h1 : (3 : ℝ) / 2 < √3 := (lt_sqrt (by norm_num)).2 (by norm_num)
  have h2 : √3 < 2 := (sqrt_lt' two_pos).2 (by norm_num)
  have hmem : 2 - 2 / √3 ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · rw [sub_pos, div_lt_iff₀ hs]
      linarith
    · have : 1 < 2 / √3 := (one_lt_div hs).2 h2
      linarith
  have hroot : rayleighCubic (1 / 3) (2 - 2 / √3) = 0 := by
    have h4 : (2 / √3) ^ 2 = 4 / 3 := by
      rw [div_pow, h3]
      norm_num
    unfold rayleighCubic
    linear_combination (-(2 / √3) - 2) * h4
  refine ⟨fun h => ?_, fun h => h ▸ hroot⟩
  exact (existsUnique_rayleighRoot (by norm_num)).unique ⟨hξ, h⟩ ⟨hmem, hroot⟩

/-- For `lam ≥ 0`, that is `0 ≤ κ ≤ 1/2`, the root lies between `0.87²` and `0.96²`. -/
theorem rayleighRoot_mem_Ioo_of_nonneg (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2) (hξ : ξ ∈ Ioo (0 : ℝ) 1)
    (h : rayleighCubic κ ξ = 0) : ξ ∈ Ioo (0.87 ^ 2 : ℝ) (0.96 ^ 2) := by
  have hmono : ∀ y ≤ (1 : ℝ), rayleighCubic 0 y ≤ rayleighCubic κ y
      ∧ rayleighCubic κ y ≤ rayleighCubic (1 / 2) y := by
    intro y hy
    have e : ∀ a b : ℝ, rayleighCubic b y - rayleighCubic a y = 16 * (b - a) * (1 - y) := by
      intro a b
      unfold rayleighCubic
      ring
    have h1 := mul_nonneg hκ0 (sub_nonneg.2 hy)
    have h2 := mul_nonneg (sub_nonneg.2 hκ) (sub_nonneg.2 hy)
    exact ⟨by linarith [e 0 κ], by linarith [e κ (1 / 2)]⟩
  have hlo : rayleighCubic κ (0.87 ^ 2) < 0 :=
    (hmono _ (by norm_num)).2.trans_lt (by norm_num [rayleighCubic])
  have hhi : 0 < rayleighCubic κ (0.96 ^ 2) :=
    lt_of_lt_of_le (by norm_num [rayleighCubic]) (hmono _ (by norm_num)).1
  have hcont : Continuous (rayleighCubic κ) := by unfold rayleighCubic; fun_prop
  obtain ⟨y, hy, hyr⟩ := intermediate_value_Ioo (by norm_num : (0.87 : ℝ) ^ 2 ≤ 0.96 ^ 2)
    hcont.continuousOn (show (0 : ℝ) ∈ Ioo _ _ from ⟨hlo, hhi⟩)
  have hy01 : y ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_trans (by norm_num) hy.1, lt_trans hy.2 (by norm_num)⟩
  rwa [(existsUnique_rayleighRoot (by linarith)).unique ⟨hξ, h⟩ ⟨hy01, hyr⟩]

/-- **The speed of Rayleigh's wave**: for `rho, mu > 0` and `lam + mu > 0` there is one speed `c`
between `0` and the speed `√(mu/ρ)` of transverse waves such that, for every wave number `k ≠ 0`,
Rayleigh's wave with this speed leaves the surface free, and no other speed in this range does.
There is no dispersion. -/
theorem exists_rayleigh_speed (hρ : 0 < ρ) (hmu : 0 < mu) (hl : 0 < lam + mu) :
    ∃ c₀ ∈ Ioo 0 √(mu / ρ), ∀ k : ℝ, k ≠ 0 → ∀ c ∈ Ioo 0 √(mu / ρ),
      (IsSurfaceFree lam mu (rayleighWave k √(1 - ρ * c ^ 2 / (lam + 2 * mu))
        √(1 - ρ * c ^ 2 / mu) c) ↔ c = c₀) := by
  have hL : 0 < lam + 2 * mu := by linarith
  set κ := mu / (lam + 2 * mu) with hκ
  have hκ1 : κ < 1 := (div_lt_one hL).2 (by linarith)
  have hκ0 : 0 < κ := div_pos hmu hL
  obtain ⟨ξ, ⟨hξ, hr⟩, huniq⟩ := existsUnique_rayleighRoot hκ1
  have hct : √(mu / ρ) ^ 2 = mu / ρ := sq_sqrt (div_pos hmu hρ).le
  have hξ' : ∀ c ∈ Ioo 0 √(mu / ρ), ρ * c ^ 2 / mu ∈ Ioo (0 : ℝ) 1 := by
    intro c hc
    have h1 : c ^ 2 < mu / ρ := hct ▸ pow_lt_pow_left₀ hc.2 hc.1.le two_ne_zero
    have h2 : 0 < c := hc.1
    refine ⟨by positivity, (div_lt_one hmu).2 ?_⟩
    have := (lt_div_iff₀ hρ).1 h1
    linarith
  set c₀ := √(mu * ξ / ρ) with hc₀
  have hc₀sq : c₀ ^ 2 = mu * ξ / ρ := sq_sqrt (div_nonneg (mul_nonneg hmu.le hξ.1.le) hρ.le)
  have hc₀ξ : ρ * c₀ ^ 2 / mu = ξ := by
    rw [hc₀sq]
    field_simp
  have hc₀mem : c₀ ∈ Ioo 0 √(mu / ρ) := by
    refine ⟨sqrt_pos.2 (div_pos (mul_pos hmu hξ.1) hρ), sqrt_lt_sqrt
      (div_nonneg (mul_nonneg hmu.le hξ.1.le) hρ.le) ?_⟩
    exact div_lt_div_of_pos_right (mul_lt_of_lt_one_right hmu hξ.2) hρ
  refine ⟨c₀, hc₀mem, fun k hk c hc => ?_⟩
  have h01 := hξ' c hc
  set y := ρ * c ^ 2 / mu with hy
  have hyκ : ρ * c ^ 2 / (lam + 2 * mu) = κ * y := by
    rw [hy, hκ]
    field_simp
  have hκy : κ * y ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hκ1.le h01.1.le, h01.2]
  have hq : (lam + 2 * mu) * (1 - √(1 - ρ * c ^ 2 / (lam + 2 * mu)) ^ 2) = ρ * c ^ 2 := by
    rw [sq_sqrt (by rw [hyκ]; exact sub_nonneg.2 hκy)]
    field_simp
    ring
  have hs : mu * (1 - √(1 - y) ^ 2) = ρ * c ^ 2 := by
    rw [sq_sqrt (sub_nonneg.2 h01.2.le), hy]
    field_simp
    ring
  rw [isSurfaceFree_rayleighWave_iff hmu.ne' hk hq hs, ← hy, hyκ,
    rayleighEquation_iff_cubic h01.1.ne' h01.2.le hκy]
  constructor
  · intro h
    have h1 : y = ξ := huniq y ⟨h01, h⟩
    have h2 : c ^ 2 = c₀ ^ 2 := by
      rw [hc₀sq, ← h1, hy]
      field_simp
    exact (sq_eq_sq₀ hc.1.le hc₀mem.1.le).1 h2
  · intro h
    have h1 : y = ξ := by rw [hy, h, hc₀ξ]
    rw [h1]
    exact hr

end PhysicsMath.Elasticity.SurfaceWaves
