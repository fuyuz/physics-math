module

public import PhysicsMath.Relativity.ClassicalTests.DeflectionAngle
public import PhysicsMath.Relativity.ClassicalTests.OrbitFromAngle
public import PhysicsMath.Relativity.ClassicalTests.Uniqueness

/-!
# The light ray with a given closest approach

For every `r₀ > 3 r_s/2` there is a null geodesic, defined for all parameter values, that comes
from infinity, has the closest approach `r₀` and goes back to infinity. In a parameter `t` with
`r = r₀/cos t`, `-π/2 < t < π/2`, the angle is `φ = ∫₀ᵗ da/√(1 - x (s + 1/(1+s)))` with
`x = r_s/r₀`, `s = cos a`. Its energy is `E = 1` and its angular momentum is the impact parameter
`b = r₀/√(1 - r_s/r₀)`.

## Physical assumptions
- Light moves on null geodesics (`General/Postulates.lean`).

## Main definitions
- `impactParameter rs r₀`
- `IsLightRay rs hrs r₀ y τ`: `y` is this ray, `τ λ` is the value of `t` at `λ`

## Main results
- `exists_isLightRay`
- `IsLightRay.tendsto_radius_atTop`, `IsLightRay.tendsto_radius_atBot`

## References
- R. M. Wald, *General Relativity*, §6.3
- C. Darwin, *The gravity field of a particle*, Proc. R. Soc. Lond. A 249, 180 (1959)
-/

@[expose] public section

open Real Set Filter intervalIntegral MeasureTheory
open PhysicsMath.Relativity.General PhysicsMath.Relativity.BlackHoles
open scoped Topology

namespace PhysicsMath.Relativity.ClassicalTests

variable {rs r₀ : ℝ} {hrs : 0 ≤ rs} {y : ℝ → Fin 4 → ℝ} {τ : ℝ → ℝ}

/-- The **impact parameter** `b = L/E = r₀/√(1 - r_s/r₀)` of the ray with the closest approach
`r₀`. -/
noncomputable def impactParameter (rs r₀ : ℝ) : ℝ := r₀ / √(1 - rs / r₀)

/-- The null geodesic `y` with the closest approach `r₀`, with `E = 1`, and the parameter `τ λ` of
its orbit, `r = r₀/cos (τ λ)`. The closest approach is at `λ = 0`, at the time `0` and the angle
`0`. -/
structure IsLightRay (rs : ℝ) (hrs : 0 ≤ rs) (r₀ : ℝ) (y : ℝ → Fin 4 → ℝ) (τ : ℝ → ℝ) :
    Prop where
  /-- A null geodesic in the equatorial plane for all parameter values. -/
  geodesic : IsEquatorialGeodesic rs hrs 0 y univ
  /-- The parameter of the orbit lies in `(-π/2, π/2)`. -/
  mem : ∀ l, τ l ∈ Ioo (-(π / 2)) (π / 2)
  /-- The radius. -/
  radius : ∀ l, y l 1 = r₀ / cos (τ l)
  /-- The angle. -/
  angle : ∀ l, y l 3 = rayAngle (rs / r₀) (τ l)
  /-- The coordinate time. -/
  time : ∀ l, y l 0 = ∫ a in (0 : ℝ)..τ l, r₀ * √(1 - rs / r₀) * rayWeight (rs / r₀) (cos a)
    / (cos a ^ 2 * (1 - rs / r₀ * cos a))
  /-- The radial velocity. -/
  radialVelocity : ∀ l, deriv y l 1
    = impactParameter rs r₀ * sin (τ l) * √(lightLapse (rs / r₀) (cos (τ l))) / r₀
  /-- The energy is `1`. -/
  energy : ∀ l, BlackHoles.energy rs y l = 1
  /-- The angular momentum is the impact parameter. -/
  angularMomentum : ∀ l, BlackHoles.angularMomentum y l = impactParameter rs r₀
  /-- The closest approach is at `λ = 0`. -/
  param_zero : τ 0 = 0
  /-- The parameter of the orbit increases. -/
  strictMono : StrictMono τ
  /-- The parameter of the orbit takes every value in `(-π/2, π/2)`. -/
  surj : ∀ t ∈ Ioo (-(π / 2)) (π / 2), ∃ l, τ l = t

/-- The data of a closest approach: `0 < r₀`, `0 ≤ x = r_s/r₀ < 2/3`. -/
theorem closestApproach_bounds (hrs : 0 ≤ rs) (h₀ : 3 * rs / 2 < r₀) :
    0 < r₀ ∧ 0 ≤ rs / r₀ ∧ rs / r₀ < 2 / 3 := by
  have hr : 0 < r₀ := by linarith
  refine ⟨hr, div_nonneg hrs hr.le, ?_⟩
  rw [div_lt_iff₀ hr]
  linarith

theorem impactParameter_pos (hrs : 0 ≤ rs) (h₀ : 3 * rs / 2 < r₀) : 0 < impactParameter rs r₀ := by
  obtain ⟨hr, -, hx⟩ := closestApproach_bounds hrs h₀
  exact div_pos hr (sqrt_pos.2 (by linarith))

/-- `b² = r₀³/(r₀ - r_s)`. -/
theorem sq_impactParameter (hrs : 0 ≤ rs) (h₀ : 3 * rs / 2 < r₀) :
    impactParameter rs r₀ ^ 2 = r₀ ^ 3 / (r₀ - rs) := by
  obtain ⟨hr, -, hx⟩ := closestApproach_bounds hrs h₀
  have h : r₀ - rs ≠ 0 := (show 0 < r₀ - rs by linarith).ne'
  rw [impactParameter, div_pow, sq_sqrt (by linarith), one_sub_div hr.ne']
  field_simp

private theorem cos_mem {t : ℝ} (ht : t ∈ Ioo (-(π / 2)) (π / 2)) :
    0 < cos t ∧ cos t ≤ 1 := ⟨cos_pos_of_mem_Ioo ht, cos_le_one t⟩

private theorem hasDerivAt_sqrt_lightLapse {x t : ℝ} (hx : 0 ≤ x) (hx' : x < 2 / 3)
    (ht : t ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt (fun t => √(lightLapse x (cos t)))
      (x * sin t * (1 - ((1 + cos t) ^ 2)⁻¹) / (2 * √(lightLapse x (cos t)))) t := by
  obtain ⟨hc, hc1⟩ := cos_mem ht
  have h1 : 1 + cos t ≠ 0 := by positivity
  have h : HasDerivAt (fun t => lightLapse x (cos t))
      (x * sin t * (1 - ((1 + cos t) ^ 2)⁻¹)) t := by
    refine ((((hasDerivAt_cos t).fun_add (((hasDerivAt_cos t).const_add 1).fun_inv h1)).const_mul
      x).const_sub 1).congr_deriv ?_
    field_simp
    ring
  exact h.sqrt (lightLapse_pos hx hx' hc.le hc1).ne'

/-- The affine parameter of the orbit takes every value. -/
private theorem exists_affine_eq {L : ℝ} (hL : 0 < L) (hrs : 0 ≤ rs) (h₀ : 3 * rs / 2 < r₀)
    (l : ℝ) : ∃ t ∈ Ioo (-(π / 2)) (π / 2),
      ∫ a in (0 : ℝ)..t, rayWeight (rs / r₀) (cos a) / (L * (cos a / r₀) ^ 2) = l := by
  obtain ⟨hr, hx, hx'⟩ := closestApproach_bounds hrs h₀
  set g : ℝ → ℝ := fun a => rayWeight (rs / r₀) (cos a) / (L * (cos a / r₀) ^ 2) with hg
  have hgc : ContinuousOn g (Ioo (-(π / 2)) (π / 2)) := by
    refine (continuousOn_rayWeight hx hx' continuousOn_cos fun a ha =>
      ⟨(cos_mem ha).1.le, (cos_mem ha).2⟩).div
      (by fun_prop : Continuous fun a => L * (cos a / r₀) ^ 2).continuousOn fun a ha => ?_
    exact mul_ne_zero hL.ne' (pow_ne_zero 2 (div_ne_zero (cos_mem ha).1.ne' hr.ne'))
  have hodd : ∀ t, ∫ a in (0 : ℝ)..(-t), g a = -∫ a in (0 : ℝ)..t, g a := fun t => by
    have h := integral_comp_neg (a := (0 : ℝ)) (b := t) g
    have he : (fun a => g (-a)) = g := by
      funext a
      simp only [hg, cos_neg]
    rw [he, neg_zero] at h
    rw [h, integral_symm]
  -- it is enough to treat `l ≥ 0`
  have key : ∀ l, 0 ≤ l → ∃ t ∈ Ico 0 (π / 2), ∫ a in (0 : ℝ)..t, g a = l := by
    intro l hl
    set t₁ := arctan (l * L / r₀ ^ 2) with ht₁
    have h0 : 0 ≤ t₁ := arctan_nonneg.2 (div_nonneg (mul_nonneg hl hL.le) (sq_nonneg _))
    have h1 : t₁ < π / 2 := arctan_lt_pi_div_two _
    have hsub : Icc 0 t₁ ⊆ Ioo (-(π / 2)) (π / 2) := fun a ha =>
      ⟨lt_of_lt_of_le (by linarith [pi_pos]) ha.1, lt_of_le_of_lt ha.2 h1⟩
    have hgi : IntervalIntegrable g volume 0 t₁ :=
      (hgc.mono (uIcc_of_le h0 ▸ hsub)).intervalIntegrable
    have hci : IntervalIntegrable (fun a => r₀ ^ 2 / L * (cos a ^ 2)⁻¹) volume 0 t₁ := by
      refine ContinuousOn.intervalIntegrable (continuousOn_const.mul
        ((continuousOn_cos.pow 2).inv₀ fun a ha => ?_))
      rw [uIcc_of_le h0] at ha
      exact pow_ne_zero 2 (cos_mem (hsub ha)).1.ne'
    have hle : ∫ a in (0 : ℝ)..t₁, r₀ ^ 2 / L * (cos a ^ 2)⁻¹ ≤ ∫ a in (0 : ℝ)..t₁, g a := by
      refine integral_mono_on h0 hci hgi fun a ha => ?_
      have hc := cos_mem (hsub ha)
      have hw := one_le_rayWeight hx hx' hc.1.le hc.2
      have e : g a = r₀ ^ 2 / L * (cos a ^ 2)⁻¹ * rayWeight (rs / r₀) (cos a) := by
        have := hc.1.ne'
        simp only [hg]
        field_simp
      rw [e]
      exact le_mul_of_one_le_right (mul_nonneg (div_nonneg (sq_nonneg _) hL.le)
        (inv_nonneg.2 (sq_nonneg _))) hw
    have htan : ∫ a in (0 : ℝ)..t₁, r₀ ^ 2 / L * (cos a ^ 2)⁻¹ = l := by
      have hd : ∀ a ∈ uIcc 0 t₁, HasDerivAt tan (cos a ^ 2)⁻¹ a := fun a ha => by
        rw [uIcc_of_le h0] at ha
        rw [← one_div]
        exact hasDerivAt_tan (cos_mem (hsub ha)).1.ne'
      have hi : IntervalIntegrable (fun a => (cos a ^ 2)⁻¹) volume 0 t₁ := by
        refine ContinuousOn.intervalIntegrable ((continuousOn_cos.pow 2).inv₀ fun a ha => ?_)
        rw [uIcc_of_le h0] at ha
        exact pow_ne_zero 2 (cos_mem (hsub ha)).1.ne'
      rw [intervalIntegral.integral_const_mul, integral_eq_sub_of_hasDerivAt hd hi, tan_zero,
        sub_zero, ht₁, tan_arctan]
      field_simp
    have hcont : ContinuousOn (fun t => ∫ a in (0 : ℝ)..t, g a) (Icc 0 t₁) := by
      have h := continuousOn_primitive_interval (μ := volume) (f := g) (a := 0) (b := t₁)
        ((hgc.mono (uIcc_of_le h0 ▸ hsub)).integrableOn_compact isCompact_uIcc)
      rwa [uIcc_of_le h0] at h
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc h0 hcont
      (show l ∈ Icc (∫ a in (0 : ℝ)..0, g a) (∫ a in (0 : ℝ)..t₁, g a) by
        rw [integral_same]
        exact ⟨hl, htan ▸ hle⟩)
    exact ⟨t, ⟨ht.1, lt_of_le_of_lt ht.2 h1⟩, he⟩
  rcases le_total 0 l with hl | hl
  · obtain ⟨t, ht, he⟩ := key l hl
    exact ⟨t, ⟨lt_of_lt_of_le (by linarith [pi_pos]) ht.1, ht.2⟩, he⟩
  · obtain ⟨t, ht, he⟩ := key (-l) (neg_nonneg.2 hl)
    refine ⟨-t, ⟨neg_lt_neg ht.2, lt_of_le_of_lt (neg_nonpos.2 ht.1) (by positivity)⟩, ?_⟩
    rw [hodd, he, neg_neg]

/-- **The light ray with the closest approach `r₀ > 3 r_s/2` exists**, for all parameter
values. -/
theorem exists_isLightRay (hrs : 0 ≤ rs) (h₀ : 3 * rs / 2 < r₀) :
    ∃ y τ, IsLightRay rs hrs r₀ y τ := by
  obtain ⟨hr, hx, hx'⟩ := closestApproach_bounds hrs h₀
  set x := rs / r₀ with hxdef
  set b := impactParameter rs r₀ with hb
  have hb0 : 0 < b := impactParameter_pos hrs h₀
  have hrs' : rs = x * r₀ := by rw [hxdef, div_mul_cancel₀ _ hr.ne']
  have hx1 : 0 < 1 - x := by linarith
  have hb2 : b ^ 2 = r₀ ^ 2 / (1 - x) := by
    rw [hb, impactParameter, div_pow, sq_sqrt hx1.le]
  set I := Ioo (-(π / 2)) (π / 2) with hI
  have h0I : (0 : ℝ) ∈ I := ⟨by linarith [pi_pos], by positivity⟩
  have hQ : ∀ t ∈ I, 0 < lightLapse x (cos t) := fun t ht =>
    lightLapse_pos hx hx' (cos_mem ht).1.le (cos_mem ht).2
  obtain ⟨y, τ, hgeo, hy, hτ, hτc, hτm⟩ := exists_isEquatorialGeodesic_of_angle
    (rs := rs) (η := 0) (E := 1) (L := b) hrs hb0 isOpen_Ioo isPreconnected_Ioo h0I
    (u := fun t => cos t / r₀)
    (v := fun t => -(sin t * √(lightLapse x (cos t))) / r₀)
    (w := fun t => rayWeight x (cos t))
    (fun t ht => div_pos (cos_mem ht).1 hr)
    (fun t ht => by
      have e : rs * (cos t / r₀) = x * cos t := by
        rw [hrs']
        field_simp
      rw [e]
      have := mul_le_of_le_one_right hx (cos_mem ht).2
      linarith)
    (fun t ht => inv_pos.2 (sqrt_pos.2 (hQ t ht)))
    (continuousOn_rayWeight hx hx' continuousOn_cos fun a ha =>
      ⟨(cos_mem ha).1.le, (cos_mem ha).2⟩)
    (fun t ht => by
      refine ((hasDerivAt_cos t).div_const r₀).congr_deriv ?_
      have := (sqrt_pos.2 (hQ t ht)).ne'
      rw [rayWeight]
      field_simp)
    (fun t ht => by
      refine ((((hasDerivAt_sin t).fun_mul (hasDerivAt_sqrt_lightLapse hx hx' ht)).neg).div_const
        r₀).congr_deriv ?_
      have hw := (sqrt_pos.2 (hQ t ht)).ne'
      have hw2 := sq_sqrt (hQ t ht).le
      have h1 : 1 + cos t ≠ 0 := by
        have := (cos_mem ht).1
        positivity
      have hsin : sin t ^ 2 = 1 - cos t ^ 2 := sin_sq t
      rw [rayWeight, hrs']
      set q := √(lightLapse x (cos t)) with hq
      have key : cos t * q ^ 2 + sin t ^ 2 * (x * (1 - ((1 + cos t) ^ 2)⁻¹) / 2)
          = cos t - 3 / 2 * x * cos t ^ 2 := by
        rw [hw2, hsin, lightLapse]
        field_simp
        ring
      have e : -(cos t * q + sin t * (x * sin t * (1 - ((1 + cos t) ^ 2)⁻¹) / (2 * q))) / r₀
          = -(cos t * q ^ 2 + sin t ^ 2 * (x * (1 - ((1 + cos t) ^ 2)⁻¹) / 2)) / (r₀ * q) := by
        field_simp
      rw [e, key]
      field_simp
      ring)
    (fun t ht => by
      have hw2 := sq_sqrt (hQ t ht).le
      have h1 : 1 + cos t ≠ 0 := by
        have := (cos_mem ht).1
        positivity
      have hsin : sin t ^ 2 = 1 - cos t ^ 2 := sin_sq t
      have h1x := hx1.ne'
      rw [neg_div, neg_sq, div_pow, mul_pow, hw2, hsin, hrs', hb2, lightLapse]
      field_simp
      ring)
    (fun l => exists_affine_eq hb0 hrs h₀ l)
  have hτ0 : τ 0 = 0 := by simpa using hτ 0 h0I
  refine ⟨y, τ, hgeo, fun l => (hy l).1, fun l => ?_, fun l => (hy l).2.2.1, fun l => ?_,
    fun l => ?_, fun l => (hy l).2.2.2.2.2.1, fun l => (hy l).2.2.2.2.2.2, hτ0, hτm,
    fun t ht => ⟨_, hτ t ht⟩⟩
  · rw [(hy l).2.1, inv_div]
  · rw [(hy l).2.2.2.1]
    refine integral_congr fun a _ => ?_
    have hbr : b = r₀ / √(1 - x) := rfl
    have hsq : √(1 - x) ≠ 0 := (sqrt_pos.2 hx1).ne'
    have e : rs * (cos a / r₀) = x * cos a := by
      rw [hrs']
      field_simp
    have := hr.ne'
    simp only [← hxdef, e, hbr]
    field_simp
  · rw [(hy l).2.2.2.2.1]
    ring

namespace IsLightRay

variable (h : IsLightRay rs hrs r₀ y τ)
include h

theorem radius_zero : y 0 1 = r₀ := by rw [h.radius, h.param_zero, cos_zero, div_one]

/-- The closest approach of a light ray is positive: it is a radius of the exterior region. -/
theorem closestApproach_pos : 0 < r₀ :=
  h.radius_zero ▸ h.geodesic.radius_pos (mem_univ 0)

/-- `r₀` is the smallest radius. -/
theorem le_radius (l : ℝ) : r₀ ≤ y l 1 := by
  rw [h.radius, le_div_iff₀ (cos_pos_of_mem_Ioo (h.mem l))]
  exact mul_le_of_le_one_right h.closestApproach_pos.le (cos_le_one _)

theorem tendsto_param_atTop : Tendsto τ atTop (𝓝 (π / 2)) := by
  refine tendsto_atTop_isLUB h.strictMono.monotone ?_
  have e : range τ = Ioo (-(π / 2)) (π / 2) :=
    Subset.antisymm (range_subset_iff.2 h.mem) fun t ht => h.surj t ht
  rw [e]
  exact isLUB_Ioo (by linarith [pi_pos])

theorem tendsto_param_atBot : Tendsto τ atBot (𝓝 (-(π / 2))) := by
  refine tendsto_atBot_isGLB h.strictMono.monotone ?_
  have e : range τ = Ioo (-(π / 2)) (π / 2) :=
    Subset.antisymm (range_subset_iff.2 h.mem) fun t ht => h.surj t ht
  rw [e]
  exact isGLB_Ioo (by linarith [pi_pos])

private theorem tendsto_radius {l : Filter ℝ} {c : ℝ} (hc : cos c = 0)
    (ht : Tendsto τ l (𝓝 c)) : Tendsto (fun a => y a 1) l atTop := by
  have h0 : Tendsto (fun a => cos (τ a)) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hc ▸ (continuous_cos.tendsto c).comp ht, ?_⟩
    exact Eventually.of_forall fun a => cos_pos_of_mem_Ioo (h.mem a)
  refine ((tendsto_inv_nhdsGT_zero.comp h0).const_mul_atTop h.closestApproach_pos).congr fun a => ?_
  rw [Function.comp_apply, h.radius, div_eq_mul_inv]

theorem tendsto_radius_atTop : Tendsto (fun l => y l 1) atTop atTop :=
  h.tendsto_radius cos_pi_div_two h.tendsto_param_atTop

theorem tendsto_radius_atBot : Tendsto (fun l => y l 1) atBot atTop :=
  h.tendsto_radius (by rw [cos_neg, cos_pi_div_two]) h.tendsto_param_atBot

private theorem tendsto_rayAngle (hr : 0 ≤ rs / r₀) (hx : rs / r₀ < 2 / 3) {l : Filter ℝ} {c : ℝ}
    (hc : c ∈ Icc (-(π / 2)) (π / 2)) (ht : Tendsto τ l (𝓝 c)) :
    Tendsto (fun a => y a 3) l (𝓝 (rayAngle (rs / r₀) c)) := by
  have hπ : (0 : ℝ) < π / 2 := by positivity
  have hcont : ContinuousOn (fun a => rayWeight (rs / r₀) (cos a)) (Icc (-(π / 2)) (π / 2)) :=
    continuousOn_rayWeight hr hx continuousOn_cos fun a ha =>
      ⟨cos_nonneg_of_mem_Icc ha, cos_le_one a⟩
  have hu : uIcc (-(π / 2)) (π / 2) = Icc (-(π / 2)) (π / 2) :=
    uIcc_of_le (by linarith)
  have hprim := continuousOn_primitive_interval' (μ := volume) (a := 0)
    (hu ▸ hcont).intervalIntegrable
    (show (0 : ℝ) ∈ uIcc (-(π / 2)) (π / 2) by rw [hu]; exact ⟨by linarith, hπ.le⟩)
  rw [hu] at hprim
  have htw : Tendsto τ l (𝓝[Icc (-(π / 2)) (π / 2)] c) :=
    tendsto_nhdsWithin_iff.2 ⟨ht, Eventually.of_forall fun a => Ioo_subset_Icc_self (h.mem a)⟩
  exact ((hprim c hc).tendsto.comp htw).congr fun a => (h.angle a).symm

/-- The direction from which the ray comes and the one into which it leaves. -/
theorem tendsto_angle (hx' : rs / r₀ < 2 / 3) :
    Tendsto (fun l => y l 3) atTop (𝓝 ((π + deflectionAngle (rs / r₀)) / 2)) ∧
      Tendsto (fun l => y l 3) atBot (𝓝 (-((π + deflectionAngle (rs / r₀)) / 2))) := by
  have hπ : (0 : ℝ) < π / 2 := by positivity
  have hx : 0 ≤ rs / r₀ := div_nonneg hrs h.closestApproach_pos.le
  have h1 := h.tendsto_rayAngle hx hx' ⟨by linarith, le_rfl⟩ h.tendsto_param_atTop
  have h2 := h.tendsto_rayAngle hx hx' ⟨le_rfl, by linarith⟩ h.tendsto_param_atBot
  have hodd : rayAngle (rs / r₀) (-(π / 2)) = -rayAngle (rs / r₀) (π / 2) := by
    have h := integral_comp_neg (a := (0 : ℝ)) (b := π / 2)
      (fun a => rayWeight (rs / r₀) (cos a))
    simp only [cos_neg, neg_zero] at h
    rw [rayAngle, rayAngle, h, integral_symm]
  rw [rayAngle_pi_div_two] at h1
  rw [hodd, rayAngle_pi_div_two] at h2
  exact ⟨h1, h2⟩

end IsLightRay

end PhysicsMath.Relativity.ClassicalTests
