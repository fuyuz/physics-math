module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import PhysicsMath.ClassicalMechanics.Scattering.Asymptotics
public import PhysicsMath.Relativity.ClassicalTests.Arcseconds
public import PhysicsMath.Relativity.ClassicalTests.ScatteringRays

/-!
# The deflection of light

A light ray that comes from infinity and has a closest approach `r₀` has `r₀ > 3 r_s/2`, goes back
to infinity, and its angle changes by `π + δ(r_s/r₀)` (`deflectionAngle`). For small `r_s/r₀` this
is `δ ≈ 2 r_s/b = 4 G M/(c² b)`, twice the angle of a Newtonian particle with the speed `c` at
infinity.

## Physical assumptions
- Light moves on null geodesics (`General/Postulates.lean`).

## Inputs
For the sun: `r_s = 2953.25 m` and the radius `6.957·10⁸ m`.

## Main results
- `deflection`: the change of the angle along every such geodesic
- `exists_deflected_ray`: such geodesics exist
- `tendsto_deflectionAngle_impactParameter`, `tendsto_deflectionAngle_impactParameter_second`
- `tendsto_deflectionAngle_div_newton`: the ratio to the Newtonian angle tends to `2`
- `newtonian_deflection`: that angle, from the hyperbolic motions
- `sun_deflection`: between `1.75''` and `1.752''`

## Not covered
The logarithmic behaviour of `δ` near the photon sphere (only `δ → ∞` is proved).

## References
- R. M. Wald, *General Relativity*, §6.3
- F. W. Dyson, A. S. Eddington, C. Davidson, *A determination of the deflection of light by the
  sun's gravitational field*, Phil. Trans. R. Soc. Lond. A 220, 291 (1920)
- A. Prša et al., *Nominal values for selected solar and planetary quantities: IAU 2015
  Resolution B3*, Astron. J. 152, 41 (2016): the radius of the sun and `G M`, which gives `r_s`
-/

@[expose] public section

open Real Set Filter
open PhysicsMath.Relativity.General PhysicsMath.Relativity.BlackHoles
open PhysicsMath.ClassicalMechanics.Scattering PhysicsMath.ClassicalMechanics.Lagrangian
open scoped Topology InnerProductSpace

namespace PhysicsMath.Relativity.ClassicalTests

variable {rs l₀ : ℝ} {hrs : 0 ≤ rs} {x : ℝ → Fin 4 → ℝ}

/-- A geodesic whose radius tends to infinity does not stay at one radius. -/
private theorem not_forall_radius_eq (hinf : Tendsto (fun l => x l 1) atBot atTop) (r : ℝ) :
    ¬ ∀ l, x l 1 = r := fun hc =>
  not_tendsto_nhds_of_tendsto_atTop hinf r (by
    rw [show (fun l => x l 1) = fun _ => r from funext hc]
    exact tendsto_const_nhds)

private theorem energy_ne_zero_of_tendsto (h : IsEquatorialGeodesic rs hrs 0 x univ)
    (hinf : Tendsto (fun l => x l 1) atBot atTop) (l₀ : ℝ) : energy rs x l₀ ≠ 0 := by
  intro hE0
  refine not_forall_radius_eq hinf (x l₀ 1) fun l => ?_
  have hzero : ∀ a, deriv x a 1 = 0 := fun a => by
    by_contra hc
    exact h.energy_ne_zero (mem_univ l₀) (Or.inr ⟨a, mem_univ a, hc⟩) hE0
  exact is_const_of_deriv_eq_zero
    (fun a => (h.hasDerivAt_radius (mem_univ a)).differentiableAt)
    (fun a => by rw [(h.hasDerivAt_radius (mem_univ a)).deriv, hzero]) l l₀

/-- A ray that comes from infinity has its smallest radius outside the photon sphere. -/
private theorem photonSphere_lt_of_isMin (h : IsEquatorialGeodesic rs hrs 0 x univ)
    (hinf : Tendsto (fun l => x l 1) atBot atTop) (hmin : ∀ l, x l₀ 1 ≤ x l 1)
    (hp : deriv x l₀ 1 = 0) (hL : angularMomentum x l₀ ≠ 0) : 3 * rs / 2 < x l₀ 1 := by
  have hr₀ : 0 < x l₀ 1 := h.radius_pos (mem_univ l₀)
  rcases lt_trichotomy (x l₀ 1) (3 * rs / 2) with hc | hc | hc
  · -- below the photon sphere the radius has a maximum where `r' = 0`
    exfalso
    have hacc : radialAcceleration rs 0 (angularMomentum x l₀) (x l₀ 1) < 0 := by
      have e : radialAcceleration rs 0 (angularMomentum x l₀) (x l₀ 1)
          = angularMomentum x l₀ ^ 2 * (x l₀ 1 - 3 * rs / 2) / x l₀ 1 ^ 4 := by
        rw [radialAcceleration]
        field_simp
        ring
      rw [e]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.2 hc))
        (by positivity)
    have hd := h.hasDerivAt_radialVelocity (mem_univ l₀) (mem_univ l₀)
    have hslope := (hasDerivAt_iff_tendsto_slope.1 hd).eventually_lt_const hacc
    have hright : ∀ᶠ a in 𝓝[>] l₀, deriv x a 1 < 0 := by
      filter_upwards [nhdsGT_le_nhdsNE l₀ hslope,
        self_mem_nhdsWithin] with a ha (ha' : l₀ < a)
      rw [slope_def_field, hp, sub_zero, div_neg_iff] at ha
      rcases ha with ha | ha
      · exact absurd ha.2 (not_lt.2 (sub_nonneg.2 ha'.le))
      · exact ha.1
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hright
    have hanti : StrictAntiOn (fun a => x a 1) (Icc l₀ u) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun a _ => (h.hasDerivAt_radius (mem_univ a)).continuousAt.continuousWithinAt)
        fun a ha => ?_
      rw [interior_Icc] at ha
      rw [(h.hasDerivAt_radius (mem_univ a)).deriv]
      exact hsub ⟨ha.1, ha.2.le⟩
    have hu' : l₀ < u := hu
    exact absurd (hmin u) (not_le.2 (hanti ⟨le_rfl, hu'.le⟩ ⟨hu'.le, le_rfl⟩ hu'))
  · exfalso
    have hacc : radialAcceleration rs 0 (angularMomentum x l₀) (x l₀ 1) = 0 := by
      have hrs0 : rs ≠ 0 := by
        intro h0
        rw [h0] at hc
        linarith
      rw [radialAcceleration, hc]
      field_simp
      ring
    exact not_forall_radius_eq hinf (x l₀ 1) fun l =>
      h.radius_const_of_equilibrium (mem_univ l₀) hp hacc l (mem_univ l)
  · exact hc

/-- The limits along a curve that is run through with the affine parameter `E λ + c`, in either
direction. -/
private theorem tendsto_comp_affine {r φ : ℝ → ℝ} {Φ E c φ₀ σ : ℝ} (hE : E ≠ 0)
    (hrbot : Tendsto r atBot atTop) (hrtop : Tendsto r atTop atTop)
    (htop : Tendsto φ atTop (𝓝 Φ)) (hbot : Tendsto φ atBot (𝓝 (-Φ))) (hσ : |σ| = 1)
    (hΦ : 0 ≤ Φ) :
    Tendsto (fun l => r (E * l + c)) atTop atTop
      ∧ ∃ φm φp : ℝ, Tendsto (fun l => φ₀ + σ * φ (E * l + c)) atBot (𝓝 φm)
        ∧ Tendsto (fun l => φ₀ + σ * φ (E * l + c)) atTop (𝓝 φp) ∧ |φp - φm| = 2 * Φ := by
  have hdiff : ∀ a : ℝ, |a| = 2 * Φ → |σ * a| = 2 * Φ := fun a ha => by
    rw [abs_mul, hσ, one_mul, ha]
  have h2Φ : |2 * Φ| = 2 * Φ := abs_of_nonneg (by linarith)
  rcases lt_or_gt_of_ne hE with hEneg | hEpos
  · have h1 : Tendsto (fun l => E * l + c) atTop atBot :=
      tendsto_atBot_add_const_right _ c (tendsto_id.const_mul_atTop_of_neg hEneg)
    have h2 : Tendsto (fun l => E * l + c) atBot atTop :=
      tendsto_atTop_add_const_right _ c (tendsto_id.const_mul_atBot_of_neg hEneg)
    refine ⟨hrbot.comp h1, _, _, ((htop.comp h2).const_mul σ).const_add φ₀,
      ((hbot.comp h1).const_mul σ).const_add φ₀, ?_⟩
    have e : φ₀ + σ * -Φ - (φ₀ + σ * Φ) = σ * -(2 * Φ) := by ring
    rw [e]
    exact hdiff _ (by rw [abs_neg, h2Φ])
  · have h1 : Tendsto (fun l => E * l + c) atTop atTop :=
      tendsto_atTop_add_const_right _ c (tendsto_id.const_mul_atTop hEpos)
    have h2 : Tendsto (fun l => E * l + c) atBot atBot :=
      tendsto_atBot_add_const_right _ c (tendsto_id.const_mul_atBot hEpos)
    refine ⟨hrtop.comp h1, _, _, ((hbot.comp h2).const_mul σ).const_add φ₀,
      ((htop.comp h1).const_mul σ).const_add φ₀, ?_⟩
    have e : φ₀ + σ * Φ - (φ₀ + σ * -Φ) = σ * (2 * Φ) := by ring
    rw [e]
    exact hdiff _ h2Φ

/-- **The deflection of light.** A null geodesic in the equatorial plane, defined for all parameter
values, that comes from infinity and has a smallest radius `r₀ = r(λ₀)`, has `r₀ > 3 r_s/2`, goes
back to infinity, and its angle tends to limits `φ₋`, `φ₊` with
`|φ₊ - φ₋| = π + δ(r_s/r₀)`. Its impact parameter `b = |L/E|` is `r₀/√(1 - r_s/r₀)`. -/
theorem deflection (h : IsEquatorialGeodesic rs hrs 0 x univ)
    (hinf : Tendsto (fun l => x l 1) atBot atTop) (hmin : ∀ l, x l₀ 1 ≤ x l 1) :
    3 * rs / 2 < x l₀ 1 ∧ Tendsto (fun l => x l 1) atTop atTop
      ∧ energy rs x l₀ ≠ 0
      ∧ |angularMomentum x l₀| = impactParameter rs (x l₀ 1) * |energy rs x l₀|
      ∧ ∃ φm φp : ℝ, Tendsto (fun l => x l 3) atBot (𝓝 φm)
        ∧ Tendsto (fun l => x l 3) atTop (𝓝 φp)
        ∧ |φp - φm| = π + deflectionAngle (rs / x l₀ 1) := by
  set r₀ := x l₀ 1 with hr₀def
  set E := energy rs x l₀ with hEdef
  set L := angularMomentum x l₀ with hLdef
  have hr₀ : 0 < r₀ := h.radius_pos (mem_univ l₀)
  have hp : deriv x l₀ 1 = 0 :=
    IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall hmin)
      (h.hasDerivAt_radius (mem_univ l₀))
  have hE : E ≠ 0 := energy_ne_zero_of_tendsto h hinf l₀
  have hf0 : 0 < 1 - rs / r₀ := h.lapse_pos (mem_univ l₀)
  have hEL : E ^ 2 = L ^ 2 * ((1 - rs / r₀) / r₀ ^ 2) := by
    have h1 := h.radial_light (mem_univ l₀) (mem_univ l₀)
    rw [hp, ← hEdef, ← hLdef, ← hr₀def] at h1
    linear_combination -h1
  have hL : L ≠ 0 := by
    intro hL0
    rw [hL0] at hEL
    exact hE (pow_eq_zero_iff two_ne_zero |>.1 (by rw [hEL]; ring))
  have h₀ : 3 * rs / 2 < r₀ := photonSphere_lt_of_isMin h hinf hmin hp hL
  have hb : |L| = impactParameter rs r₀ * |E| := by
    refine (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg (impactParameter_pos hrs h₀).le
      (abs_nonneg _))).1 ?_
    rw [mul_pow, sq_abs, sq_abs, hEL, impactParameter, div_pow, sq_sqrt hf0.le]
    have h1 := hr₀.ne'
    have h2 := hf0.ne'
    have h3 : r₀ - rs ≠ 0 := (show 0 < r₀ - rs by linarith).ne'
    field_simp
  obtain ⟨y, τ, hy⟩ := exists_isLightRay hrs h₀
  obtain ⟨-, hx0, hx'⟩ := closestApproach_bounds hrs h₀
  obtain ⟨c, t₀, σ, φ₀, hσ, heq⟩ :=
    h.exists_eqOn_lightRay hy h₀ (mem_univ l₀) h₀ hE hb
  rw [← hEdef] at heq
  have hr1 : (fun l => x l 1) = fun l => y (E * l + c) 1 := funext fun l => by
    rw [heq (mem_univ l)]
    simp [copyCurve]
  have hr3 : (fun l => x l 3) = fun l => φ₀ + σ * y (E * l + c) 3 := funext fun l => by
    rw [heq (mem_univ l)]
    simp [copyCurve]
  set Φ := (π + deflectionAngle (rs / r₀)) / 2 with hΦ
  have hΦ0 : 0 ≤ Φ := by
    have := two_mul_le_deflectionAngle hx0 hx'
    have := pi_pos
    rw [hΦ]
    linarith
  obtain ⟨htop, hbot⟩ := hy.tendsto_angle hx'
  have hσ1 : |σ| = 1 := by
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, hσ, one_pow]
  obtain ⟨hr, φm, φp, hm, hp', hd⟩ := tendsto_comp_affine (c := c) (φ₀ := φ₀) hE
    hy.tendsto_radius_atBot hy.tendsto_radius_atTop htop hbot hσ1 hΦ0
  refine ⟨h₀, hr1 ▸ hr, hE, hb, φm, φp, hr3 ▸ hm, hr3 ▸ hp', ?_⟩
  rw [hd]
  ring

/-- **The rays of the theorem exist**: for every `r₀ > 3 r_s/2` there is a null geodesic for all
parameter values that comes from infinity and has the smallest radius `r₀`, at `λ = 0`. -/
theorem exists_deflected_ray (hrs : 0 ≤ rs) {r₀ : ℝ} (h₀ : 3 * rs / 2 < r₀) :
    ∃ x : ℝ → Fin 4 → ℝ, IsEquatorialGeodesic rs hrs 0 x univ
      ∧ Tendsto (fun l => x l 1) atBot atTop ∧ Tendsto (fun l => x l 1) atTop atTop
      ∧ x 0 1 = r₀ ∧ ∀ l, x 0 1 ≤ x l 1 := by
  obtain ⟨hr, -, -⟩ := closestApproach_bounds hrs h₀
  obtain ⟨y, τ, hy⟩ := exists_isLightRay hrs h₀
  exact ⟨y, hy.geodesic, hy.tendsto_radius_atBot, hy.tendsto_radius_atTop, hy.radius_zero,
    fun l => hy.radius_zero.le.trans (hy.le_radius l)⟩

/-! ### In terms of the impact parameter -/

/-- `r_s/b = x √(1 - x)` with `x = r_s/r₀`. -/
theorem div_impactParameter (rs r₀ : ℝ) :
    rs / impactParameter rs r₀ = rs / r₀ * √(1 - rs / r₀) := by
  rw [impactParameter, div_div_eq_mul_div, div_mul_eq_mul_div]

private theorem tendsto_sqrt_one_sub :
    Tendsto (fun x : ℝ => √(1 - x)) (𝓝[>] 0) (𝓝 1) := by
  have h : Continuous fun x : ℝ => √(1 - x) := by fun_prop
  simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds

/-- **`δ ≈ 2 r_s/b = 4 G M/(c² b)`**: `δ b/r_s → 2` as `x = r_s/r₀ → 0`, where
`r_s/b = x √(1 - x)`. -/
theorem tendsto_deflectionAngle_impactParameter :
    Tendsto (fun x => deflectionAngle x / (x * √(1 - x))) (𝓝[>] 0) (𝓝 2) := by
  have h := tendsto_deflectionAngle_div.div tendsto_sqrt_one_sub one_ne_zero
  rw [div_one] at h
  refine h.congr fun x => ?_
  rw [Pi.div_apply, div_div]

/-- The second order in the impact parameter: `(δ - 2 r_s/b) (b/r_s)² → 15π/16`. -/
theorem tendsto_deflectionAngle_impactParameter_second :
    Tendsto (fun x => (deflectionAngle x - 2 * (x * √(1 - x))) / (x * √(1 - x)) ^ 2) (𝓝[>] 0)
      (𝓝 (15 * π / 16)) := by
  have h1 : Tendsto (fun x : ℝ => (1 - √(1 - x)) / x) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have h : Tendsto (fun x : ℝ => (1 + √(1 - x))⁻¹) (𝓝[>] 0) (𝓝 (1 + 1)⁻¹) :=
      (tendsto_sqrt_one_sub.const_add 1).inv₀ (by norm_num)
    have e : (1 + 1 : ℝ)⁻¹ = 1 / 2 := by norm_num
    rw [e] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (zero_lt_one' ℝ))] with x (hx : 0 < x) (hx1 : x < 1)
    have hs := sq_sqrt (show 0 ≤ 1 - x by linarith)
    have h0 : 1 + √(1 - x) ≠ 0 := (add_pos_of_pos_of_nonneg one_pos (sqrt_nonneg _)).ne'
    have hx0 := hx.ne'
    field_simp
    linear_combination hs
  have h2 : Tendsto (fun x : ℝ => 1 - x) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous fun x : ℝ => 1 - x := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have h := (tendsto_deflectionAngle_second_order.add (h1.const_mul 2)).div h2 one_ne_zero
  have e : (15 * π / 16 - 1 + 2 * (1 / 2)) / 1 = 15 * π / 16 := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (zero_lt_one' ℝ))] with x (hx : 0 < x) (hx1 : x < 1)
  have h1x : 0 < 1 - x := by linarith
  have hx0 := hx.ne'
  have h1x0 := h1x.ne'
  rw [Pi.div_apply, mul_pow, sq_sqrt h1x.le]
  field_simp
  ring

/-! ### Comparison with Newtonian mechanics -/

/-- **The Newtonian deflection**: a particle that moves in the potential `-G M m/‖x‖`,
`G M = r_s c²/2`, with the speed `c` at infinity and the impact parameter `‖b‖`, is deflected by
`2 arctan(r_s/(2 ‖b‖))`. -/
theorem newtonian_deflection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m c rs : ℝ} (hm : 0 < m) (hc : 0 < c) (hrs : 0 < rs) {v b : E}
    (hv : ‖v‖ = c) (hb : b ≠ 0) (hvb : ⟪v, b⟫_ℝ = 0) {w : ℝ → E}
    (hw : IsStationary
      (PhysicsMath.ClassicalMechanics.Kepler.keplerLagrangian E m (m * c ^ 2 * rs / 2) hm) w)
    (hdata : HasIncomingData w v b) :
    ∃ v' : E, Tendsto (deriv w) atTop (𝓝 v')
      ∧ InnerProductGeometry.angle v v' = 2 * arctan (rs / (2 * ‖b‖)) := by
  have hk : m * c ^ 2 * rs / 2 ≠ 0 := by positivity
  have hv0 : v ≠ 0 := norm_pos_iff.1 (hv ▸ hc)
  refine ⟨_, tendsto_deriv_atTop_of_incoming hk hv0 hb hvb hw hdata, ?_⟩
  have hn : ‖‖v‖⁻¹ • v‖ = 1 := norm_smul_inv_norm hv0
  have hnb : ⟪‖v‖⁻¹ • v, b⟫_ℝ = 0 := by rw [real_inner_smul_left, hvb, mul_zero]
  have hc' : halfAxis m (m * c ^ 2 * rs / 2) v = rs / 2 := by
    rw [halfAxis, hv, abs_of_pos (by positivity)]
    have := hm.ne'
    have := hc.ne'
    field_simp
  have hv' : 0 < ‖v‖ := hv ▸ hc
  have e := InnerProductGeometry.angle_smul_left_of_pos v
    (‖v‖ • outDirection (‖v‖⁻¹ • v) (rs / 2) (potentialSign (m * c ^ 2 * rs / 2)) b)
    (inv_pos.2 hv')
  rw [hc', ← e, InnerProductGeometry.angle_smul_right_of_pos _ _ hv',
    angle_outDirection hn hnb (half_pos hrs) (potentialSign_sq _) hb, div_div]

/-- **Twice the Newtonian deflection**: the ratio of `δ(r_s/r₀)` to the Newtonian angle
`2 arctan(r_s/(2 b))` for the same impact parameter tends to `2`. -/
theorem tendsto_deflectionAngle_div_newton :
    Tendsto (fun x => deflectionAngle x / (2 * arctan (x * √(1 - x) / 2))) (𝓝[>] 0) (𝓝 2) := by
  have hu : Tendsto (fun x : ℝ => x * √(1 - x) / 2) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous fun x : ℝ => x * √(1 - x) / 2 := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (zero_lt_one' ℝ))] with x (hx : 0 < x) (hx1 : x < 1)
      exact (div_pos (mul_pos hx (sqrt_pos.2 (by linarith))) two_pos).ne'
  have ha : Tendsto (fun u : ℝ => u⁻¹ * arctan u) (𝓝[≠] 0) (𝓝 1) := by
    have h := (hasDerivAt_arctan 0).tendsto_slope_zero
    simpa using h
  have h := tendsto_deflectionAngle_impactParameter.div (ha.comp hu) one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [hu.eventually self_mem_nhdsWithin] with x hx
  have h1 : x * √(1 - x) ≠ 0 := fun h0 =>
    hx (mem_singleton_iff.2 (by rw [h0, zero_div]))
  have h2 := left_ne_zero_of_mul h1
  have h3 := right_ne_zero_of_mul h1
  rw [Pi.div_apply, Function.comp_apply, inv_div]
  field_simp

/-! ### The sun -/

/-- **Light at the edge of the sun** is deflected by `1.75''`: with `r_s = 2953.25 m` and the
closest approach `6.957·10⁸ m` the angle is between `1.75''` and `1.752''`. -/
theorem sun_deflection :
    1.75 ≤ arcseconds (deflectionAngle (2953.25 / 6.957e8))
      ∧ arcseconds (deflectionAngle (2953.25 / 6.957e8)) ≤ 1.752 := by
  set x : ℝ := 2953.25 / 6.957e8 with hx
  have hx0 : 0 ≤ x := by rw [hx]; norm_num
  have hx1 : x ≤ 1 / 3 := by rw [hx]; norm_num
  have h1 := two_mul_le_deflectionAngle hx0 (by linarith)
  have h2 := deflectionAngle_le_quadratic hx0 hx1
  have h3l : 1.75 * 3.141593 ≤ 2 * x * 648000 := by
    rw [hx]
    norm_num
  have h5 : (2 * x + 9 * 4 / 4 * x ^ 2) * 648000 ≤ 1.752 * 3.141592 := by
    rw [hx]
    norm_num
  clear_value x
  have hπ := pi_pos
  have hπ1 := pi_gt_d6
  have hπ2 := pi_lt_d6
  have e : ∀ a, arcseconds a = a * 648000 / π := fun a => by
    rw [arcseconds]
    ring
  rw [e, le_div_iff₀ hπ, div_le_iff₀ hπ]
  constructor
  · have h3 : 1.75 * π ≤ 2 * x * 648000 := le_trans (by linarith) h3l
    linarith
  · have h4 : 9 * π / 4 * x ^ 2 ≤ 9 * 4 / 4 * x ^ 2 := by
      have := pi_le_four
      gcongr
    have h6 : (1.752 : ℝ) * 3.141592 ≤ 1.752 * π := by linarith
    linarith

end PhysicsMath.Relativity.ClassicalTests
