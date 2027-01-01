module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import PhysicsMath.Mathematics.PrimitiveOnInterval
public import PhysicsMath.Relativity.ClassicalTests.OrbitFromAngle
public import PhysicsMath.Relativity.ClassicalTests.Uniqueness

/-!
# Bound orbits of bodies

For `0 < u₁ < u₂` with `u₁ + 2 u₂ < 1/r_s` there is a timelike geodesic for all proper times whose
radius oscillates between `1/u₂` and `1/u₁`. With `m = (u₁ + u₂)/2`, `d = (u₂ - u₁)/2` and a
parameter `t`, `1/r = m - d cos t` and `dφ/dt = 1/√(1 - r_s (3 m - d cos t))`. With the third root
`u₃ = 1/r_s - u₁ - u₂` of the cubic of the orbit, `L² = 1/(u₁u₂ + (u₁ + u₂) u₃)` and
`E² = 1 - r_s u₁u₂u₃ L²`. Conversely every timelike equatorial geodesic whose radius has a smallest
and a largest value, both attained and different, is one of these orbits.

## Physical assumptions
- Bodies move on timelike geodesics (`General/Postulates.lean`), with the proper time as
  parameter, `g(u, u) = 1`.

## Main definitions
- `boundAngularMomentum`, `boundEnergy`, `boundAngle`
- `IsBoundOrbit`

## Main results
- `exists_isBoundOrbit`
- `IsEquatorialGeodesic.exists_eqOn_boundOrbit`: every orbit with two turning radii is one of them

## References
- C. W. Misner, K. S. Thorne, J. A. Wheeler, *Gravitation* (Freeman, 1973)
- R. M. Wald, *General Relativity*, §6.3
-/

@[expose] public section

open Real Set Filter intervalIntegral MeasureTheory PhysicsMath.Mathematics
open PhysicsMath.Relativity.General PhysicsMath.Relativity.BlackHoles
open scoped Topology

namespace PhysicsMath.Relativity.ClassicalTests

variable {rs u₁ u₂ t : ℝ} {hrs : 0 ≤ rs} {y x : ℝ → Fin 4 → ℝ} {τ : ℝ → ℝ} {s : Set ℝ}

/-- The data of a bound orbit: `0 < r_s`, `0 < u₁ < u₂` and `u₁ + 2 u₂ < 1/r_s`, where `1/u₂` and
`1/u₁` are the smallest and the largest radius. -/
structure IsBoundData (rs u₁ u₂ : ℝ) : Prop where
  /-- The Schwarzschild radius is positive. -/
  rs_pos : 0 < rs
  /-- The largest radius is finite. -/
  pos : 0 < u₁
  /-- The two turning radii differ. -/
  lt : u₁ < u₂
  /-- The orbit stays away from the unstable circle. -/
  stable : rs * (u₁ + 2 * u₂) < 1

/-- `1/r` as a function of the parameter `t`: `m - d cos t`. -/
noncomputable def boundInverseRadius (u₁ u₂ t : ℝ) : ℝ :=
  (u₁ + u₂) / 2 - (u₂ - u₁) / 2 * cos t

/-- `1 - r_s (u₁ + u₂ + u) = r_s (u₃ - u)`. -/
noncomputable def boundLapse (rs u₁ u₂ t : ℝ) : ℝ :=
  1 - rs * (u₁ + u₂ + boundInverseRadius u₁ u₂ t)

/-- `dφ/dt = 1/√(1 - r_s (3 m - d cos t))`. -/
noncomputable def boundWeight (rs u₁ u₂ t : ℝ) : ℝ := (√(boundLapse rs u₁ u₂ t))⁻¹

/-- The angle between the largest radius and the parameter `t`. -/
noncomputable def boundAngle (rs u₁ u₂ t : ℝ) : ℝ := ∫ a in (0 : ℝ)..t, boundWeight rs u₁ u₂ a

/-- The third root `u₃ = 1/r_s - u₁ - u₂` of the cubic of the orbit. -/
noncomputable def thirdRoot (rs u₁ u₂ : ℝ) : ℝ := 1 / rs - u₁ - u₂

/-- The angular momentum, `L = 1/√(u₁u₂ + (u₁ + u₂) u₃)`. -/
noncomputable def boundAngularMomentum (rs u₁ u₂ : ℝ) : ℝ :=
  (√(u₁ * u₂ + (u₁ + u₂) * thirdRoot rs u₁ u₂))⁻¹

/-- The energy, `E = √(1 - r_s u₁ u₂ u₃ L²)`. -/
noncomputable def boundEnergy (rs u₁ u₂ : ℝ) : ℝ :=
  √(1 - rs * u₁ * u₂ * thirdRoot rs u₁ u₂ * boundAngularMomentum rs u₁ u₂ ^ 2)

theorem boundInverseRadius_mem (h : u₁ ≤ u₂) (t : ℝ) :
    boundInverseRadius u₁ u₂ t ∈ Icc u₁ u₂ := by
  have h1 := neg_one_le_cos t
  have h2 := cos_le_one t
  have hd : 0 ≤ (u₂ - u₁) / 2 := by linarith
  have h3 := mul_le_mul_of_nonneg_left h1 hd
  have h4 := mul_le_mul_of_nonneg_left h2 hd
  constructor <;> (unfold boundInverseRadius; linarith)

private theorem mul_thirdRoot (hrs : rs ≠ 0) (u₁ u₂ : ℝ) :
    rs * thirdRoot rs u₁ u₂ = 1 - rs * (u₁ + u₂) := by
  rw [thirdRoot]
  field_simp
  ring

private theorem boundInverseRadius_zero (u₁ u₂ : ℝ) : boundInverseRadius u₁ u₂ 0 = u₁ := by
  rw [boundInverseRadius, cos_zero]
  ring

private theorem hasDerivAt_boundInverseRadius (u₁ u₂ t : ℝ) :
    HasDerivAt (boundInverseRadius u₁ u₂) ((u₂ - u₁) / 2 * sin t) t := by
  refine (((hasDerivAt_cos t).const_mul ((u₂ - u₁) / 2)).const_sub
    ((u₁ + u₂) / 2)).congr_deriv ?_
  ring

namespace IsBoundData

variable (h : IsBoundData rs u₁ u₂)
include h

theorem inverseRadius_pos (t : ℝ) : 0 < boundInverseRadius u₁ u₂ t :=
  h.pos.trans_le (boundInverseRadius_mem h.lt.le t).1

theorem boundLapse_pos (t : ℝ) : 0 < boundLapse rs u₁ u₂ t := by
  have h1 := mul_le_mul_of_nonneg_left (boundInverseRadius_mem h.lt.le t).2 h.rs_pos.le
  have h2 := h.stable
  unfold boundLapse
  nlinarith

theorem boundLapse_le_one (t : ℝ) : boundLapse rs u₁ u₂ t ≤ 1 := by
  have h1 := h.inverseRadius_pos t
  have h2 := h.pos
  have h3 := h.lt
  have : 0 ≤ rs * (u₁ + u₂ + boundInverseRadius u₁ u₂ t) :=
    mul_nonneg h.rs_pos.le (by linarith)
  unfold boundLapse
  linarith

theorem one_le_boundWeight (t : ℝ) : 1 ≤ boundWeight rs u₁ u₂ t :=
  (one_le_inv₀ (sqrt_pos.2 (h.boundLapse_pos t))).2 (sqrt_le_one.2 (h.boundLapse_le_one t))

theorem continuous_boundWeight : Continuous (boundWeight rs u₁ u₂) := by
  refine Continuous.inv₀ (Continuous.sqrt ?_) fun t => (sqrt_pos.2 (h.boundLapse_pos t)).ne'
  unfold boundLapse boundInverseRadius
  fun_prop

theorem rs_mul_inverseRadius_lt (t : ℝ) : rs * boundInverseRadius u₁ u₂ t < 1 := by
  have h1 := h.boundLapse_pos t
  have h2 : 0 ≤ rs * (u₁ + u₂) :=
    mul_nonneg h.rs_pos.le (by linarith [h.pos, h.lt])
  unfold boundLapse at h1
  nlinarith

theorem thirdRoot_gt : u₂ < thirdRoot rs u₁ u₂ := by
  have h1 := h.stable
  have h2 : u₁ + 2 * u₂ < 1 / rs := by
    rw [lt_div_iff₀ h.rs_pos, mul_comm]
    exact h1
  unfold thirdRoot
  linarith

private theorem sum_pos : 0 < u₁ * u₂ + (u₁ + u₂) * thirdRoot rs u₁ u₂ := by
  have h1 := h.pos
  have h2 : 0 < u₂ := h.pos.trans h.lt
  have h3 : 0 < thirdRoot rs u₁ u₂ := h2.trans h.thirdRoot_gt
  positivity

theorem angularMomentum_pos : 0 < boundAngularMomentum rs u₁ u₂ :=
  inv_pos.2 (sqrt_pos.2 h.sum_pos)

theorem inv_sq_angularMomentum : (boundAngularMomentum rs u₁ u₂ ^ 2)⁻¹
    = u₁ * u₂ + (u₁ + u₂) * thirdRoot rs u₁ u₂ := by
  rw [boundAngularMomentum, inv_pow, inv_inv, sq_sqrt h.sum_pos.le]

theorem sq_energy : boundEnergy rs u₁ u₂ ^ 2
    = 1 - rs * u₁ * u₂ * thirdRoot rs u₁ u₂ * boundAngularMomentum rs u₁ u₂ ^ 2 := by
  refine sq_sqrt ?_
  have hL := h.angularMomentum_pos
  have h2 : 0 < u₂ := h.pos.trans h.lt
  have h3 : 0 < thirdRoot rs u₁ u₂ := h2.trans h.thirdRoot_gt
  have hsum := h.inv_sq_angularMomentum
  have hrs3 := mul_thirdRoot h.rs_pos.ne' u₁ u₂
  have h4 : rs * thirdRoot rs u₁ u₂ ≤ 1 := by
    rw [hrs3]
    have : 0 ≤ rs * (u₁ + u₂) := mul_nonneg h.rs_pos.le (by linarith [h.pos])
    linarith
  have h5 : rs * u₁ * u₂ * thirdRoot rs u₁ u₂ ≤ (boundAngularMomentum rs u₁ u₂ ^ 2)⁻¹ := by
    rw [hsum]
    have h6 := mul_le_of_le_one_right (mul_nonneg h.pos.le h2.le) h4
    have h7 : 0 ≤ (u₁ + u₂) * thirdRoot rs u₁ u₂ :=
      mul_nonneg (by linarith [h.pos]) h3.le
    nlinarith
  have h8 := mul_le_mul_of_nonneg_right h5 (sq_nonneg (boundAngularMomentum rs u₁ u₂))
  rw [inv_mul_cancel₀ (pow_ne_zero 2 hL.ne')] at h8
  linarith

private theorem rs_div_sq_angularMomentum :
    rs / boundAngularMomentum rs u₁ u₂ ^ 2
      = rs * u₁ * u₂ + (u₁ + u₂) * (1 - rs * (u₁ + u₂)) := by
  rw [div_eq_mul_inv, h.inv_sq_angularMomentum, ← mul_thirdRoot h.rs_pos.ne' u₁ u₂]
  ring

/-- The equation of the orbit: the derivative of `v = du/dφ`. -/
private theorem hasDerivAt_boundVelocity (t : ℝ) :
    HasDerivAt (fun t => (u₂ - u₁) / 2 * sin t * √(boundLapse rs u₁ u₂ t))
      ((1 * rs / (2 * boundAngularMomentum rs u₁ u₂ ^ 2)
        + 3 / 2 * rs * boundInverseRadius u₁ u₂ t ^ 2 - boundInverseRadius u₁ u₂ t)
        * boundWeight rs u₁ u₂ t) t := by
  have hQ := h.boundLapse_pos t
  have hq : HasDerivAt (fun t => boundLapse rs u₁ u₂ t)
      (-(rs * ((u₂ - u₁) / 2 * sin t))) t :=
    (((hasDerivAt_boundInverseRadius u₁ u₂ t).const_add (u₁ + u₂)).const_mul rs).const_sub 1
  refine (((hasDerivAt_sin t).const_mul ((u₂ - u₁) / 2)).fun_mul
    (hq.sqrt hQ.ne')).congr_deriv ?_
  have hs := (sqrt_pos.2 hQ).ne'
  have hs2 := sq_sqrt hQ.le
  rw [boundWeight]
  set q := √(boundLapse rs u₁ u₂ t)
  have key : (u₂ - u₁) / 2 * cos t * q ^ 2 - rs * ((u₂ - u₁) / 2) ^ 2 * sin t ^ 2 / 2
      = 1 * rs / (2 * boundAngularMomentum rs u₁ u₂ ^ 2)
        + 3 / 2 * rs * boundInverseRadius u₁ u₂ t ^ 2 - boundInverseRadius u₁ u₂ t := by
    have e : 1 * rs / (2 * boundAngularMomentum rs u₁ u₂ ^ 2)
        = (rs / boundAngularMomentum rs u₁ u₂ ^ 2) / 2 := by ring
    rw [e, h.rs_div_sq_angularMomentum, hs2, sin_sq]
    unfold boundLapse boundInverseRadius
    ring
  rw [← key]
  field_simp
  ring

/-- The first integral of the equation of the orbit. -/
private theorem sq_boundVelocity (t : ℝ) :
    ((u₂ - u₁) / 2 * sin t * √(boundLapse rs u₁ u₂ t)) ^ 2
      = boundEnergy rs u₁ u₂ ^ 2 / boundAngularMomentum rs u₁ u₂ ^ 2
        - (1 - rs * boundInverseRadius u₁ u₂ t)
          * (1 / boundAngularMomentum rs u₁ u₂ ^ 2 + boundInverseRadius u₁ u₂ t ^ 2) := by
  set L := boundAngularMomentum rs u₁ u₂ with hLdef
  set u := boundInverseRadius u₁ u₂ t with hu
  have hL := h.angularMomentum_pos.ne'
  rw [← hLdef] at hL
  have hE : boundEnergy rs u₁ u₂ ^ 2 / L ^ 2
      = (L ^ 2)⁻¹ - rs * u₁ * u₂ * thirdRoot rs u₁ u₂ := by
    rw [h.sq_energy, ← hLdef]
    field_simp
  have hr3 : rs * u₁ * u₂ * thirdRoot rs u₁ u₂ = u₁ * u₂ * (1 - rs * (u₁ + u₂)) := by
    rw [← mul_thirdRoot h.rs_pos.ne' u₁ u₂]
    ring
  have e : (1 - rs * u) * (1 / L ^ 2 + u ^ 2)
      = (L ^ 2)⁻¹ - rs / L ^ 2 * u + u ^ 2 - rs * u ^ 3 := by ring
  rw [hE, e, h.rs_div_sq_angularMomentum, hr3, h.inv_sq_angularMomentum, mul_pow, mul_pow,
    sq_sqrt (h.boundLapse_pos t).le, sin_sq, hu, thirdRoot]
  unfold boundLapse boundInverseRadius
  have := h.rs_pos.ne'
  field_simp
  ring

end IsBoundData

/-- The geodesic `y` of the bound orbit between `1/u₂` and `1/u₁`, with the parameter `τ λ` of its
orbit. At `λ = 0` it is at the largest radius, at the time `0` and the angle `0`. -/
structure IsBoundOrbit (rs : ℝ) (hrs : 0 ≤ rs) (u₁ u₂ : ℝ) (y : ℝ → Fin 4 → ℝ) (τ : ℝ → ℝ) :
    Prop where
  /-- A timelike geodesic in the equatorial plane for all proper times. -/
  geodesic : IsEquatorialGeodesic rs hrs 1 y univ
  /-- The radius. -/
  radius : ∀ l, y l 1 = (boundInverseRadius u₁ u₂ (τ l))⁻¹
  /-- The angle. -/
  angle : ∀ l, y l 3 = boundAngle rs u₁ u₂ (τ l)
  /-- The radial velocity. -/
  radialVelocity : ∀ l, deriv y l 1 = -(boundAngularMomentum rs u₁ u₂
    * ((u₂ - u₁) / 2 * sin (τ l) * √(boundLapse rs u₁ u₂ (τ l))))
  /-- The energy. -/
  energy : ∀ l, BlackHoles.energy rs y l = boundEnergy rs u₁ u₂
  /-- The angular momentum. -/
  angularMomentum : ∀ l, BlackHoles.angularMomentum y l = boundAngularMomentum rs u₁ u₂
  /-- The largest radius is at `λ = 0`. -/
  param_zero : τ 0 = 0
  /-- The parameter of the orbit increases. -/
  strictMono : StrictMono τ
  /-- The parameter of the orbit takes every value. -/
  surj : Function.Surjective τ
  /-- The radial motion is periodic in the proper time: after `Λ` the parameter has advanced by
  `2π`. -/
  periodic : ∃ Λ > 0, ∀ l, τ (l + Λ) = τ l + 2 * π

theorem boundInverseRadius_periodic (u₁ u₂ : ℝ) :
    Function.Periodic (boundInverseRadius u₁ u₂) (2 * π) := fun t => by
  simp only [boundInverseRadius, cos_add_two_pi]

theorem boundWeight_periodic (rs u₁ u₂ : ℝ) :
    Function.Periodic (boundWeight rs u₁ u₂) (2 * π) := fun t => by
  simp only [boundWeight, boundLapse, boundInverseRadius_periodic u₁ u₂ t]

/-- **The bound orbits exist**, for all proper times. -/
theorem exists_isBoundOrbit (h : IsBoundData rs u₁ u₂) (hrs : 0 ≤ rs) :
    ∃ y τ, IsBoundOrbit rs hrs u₁ u₂ y τ := by
  set L := boundAngularMomentum rs u₁ u₂ with hLdef
  set E := boundEnergy rs u₁ u₂ with hEdef
  set u := boundInverseRadius u₁ u₂ with hudef
  set w := boundWeight rs u₁ u₂ with hwdef
  have hL : 0 < L := h.angularMomentum_pos
  have hQ : ∀ t, 0 < boundLapse rs u₁ u₂ t := h.boundLapse_pos
  have hu0 : ∀ t, 0 < u t := h.inverseRadius_pos
  have hwc : Continuous w := h.continuous_boundWeight
  set g : ℝ → ℝ := fun a => w a / (L * u a ^ 2) with hg
  have hgc : Continuous g := by
    refine hwc.div (continuous_const.mul (Continuous.pow ?_ 2)) fun a =>
      mul_ne_zero hL.ne' (pow_ne_zero 2 (hu0 a).ne')
    rw [hudef]
    unfold boundInverseRadius
    fun_prop
  have hgi : ∀ a b, IntervalIntegrable g volume a b := fun a b => hgc.intervalIntegrable a b
  -- the affine parameter grows at least linearly
  have hu2 : 0 < u₂ := h.pos.trans h.lt
  set c := (L * u₂ ^ 2)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 (mul_pos hL (pow_pos hu2 2))
  have hcg : ∀ a, c ≤ g a := fun a => by
    have h1 : L * u a ^ 2 ≤ L * u₂ ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hu0 a).le (boundInverseRadius_mem h.lt.le a).2 2) hL.le
    have h2 : 0 < L * u a ^ 2 := mul_pos hL (pow_pos (hu0 a) 2)
    calc c ≤ (L * u a ^ 2)⁻¹ := inv_anti₀ h2 h1
      _ = 1 / (L * u a ^ 2) := inv_eq_one_div _
      _ ≤ w a / (L * u a ^ 2) := div_le_div_of_nonneg_right (h.one_le_boundWeight a) h2.le
  have hsurj : ∀ l : ℝ, ∃ t ∈ (univ : Set ℝ), ∫ a in (0 : ℝ)..t, g a = l := fun l =>
    let ⟨t, ht⟩ := surjective_integral_of_le hgc hc0 hcg 0 l
    ⟨t, mem_univ t, ht⟩
  obtain ⟨y, τ, hgeo, hy, hτ, hτc, hτm⟩ := exists_isEquatorialGeodesic_of_angle
    (rs := rs) (η := 1) (E := E) (L := L) hrs hL isOpen_univ isPreconnected_univ (mem_univ 0)
    (u := u) (v := fun t => (u₂ - u₁) / 2 * sin t * √(boundLapse rs u₁ u₂ t)) (w := w)
    (fun t _ => hu0 t) (fun t _ => h.rs_mul_inverseRadius_lt t)
    (fun t _ => inv_pos.2 (sqrt_pos.2 (hQ t))) hwc.continuousOn
    (fun t _ => by
      refine (hasDerivAt_boundInverseRadius u₁ u₂ t).congr_deriv ?_
      have := (sqrt_pos.2 (hQ t)).ne'
      rw [hwdef, boundWeight]
      field_simp)
    (fun t _ => h.hasDerivAt_boundVelocity t)
    (fun t _ => h.sq_boundVelocity t)
    hsurj
  have hτ0 : τ 0 = 0 := by simpa using hτ 0 (mem_univ _)
  have hτs : Function.Surjective τ := fun t => ⟨_, hτ t (mem_univ t)⟩
  have hinvτ : ∀ l, ∫ a in (0 : ℝ)..τ l, g a = l := fun l =>
    hτm.injective (hτ _ (mem_univ _))
  refine ⟨y, τ, hgeo, fun l => (hy l).2.1, fun l => (hy l).2.2.1,
    fun l => (hy l).2.2.2.2.1, fun l => (hy l).2.2.2.2.2.1, fun l => (hy l).2.2.2.2.2.2, hτ0, hτm,
    hτs, ?_⟩
  have hper : Function.Periodic g (2 * π) := fun a => by
    simp only [hg, hwdef, hudef, boundWeight_periodic rs u₁ u₂ a,
      boundInverseRadius_periodic u₁ u₂ a]
  refine ⟨∫ a in (0 : ℝ)..(2 * π), g a, ?_, fun l => ?_⟩
  · have h1 := mul_sub_le_integral hgc hcg (show (0 : ℝ) ≤ 2 * π by positivity)
    rw [sub_zero] at h1
    exact lt_of_lt_of_le (mul_pos hc0 (by positivity)) h1
  · have e : ∫ a in (0 : ℝ)..(τ l + 2 * π), g a
        = l + ∫ a in (0 : ℝ)..(2 * π), g a := by
      have h1 := Function.Periodic.intervalIntegral_add_eq_add hper 0 (τ l) hgi
      rw [zero_add] at h1
      rw [h1, hinvτ]
    rw [← e]
    exact hτ _ (mem_univ _)

/-- The cubic of the orbit: if `E² = (1 - r_s u)(1 + L²u²)` at two values `u₁ ≠ u₂`, then
the third root is `u₃`, and `L` and `E` are those of the bound orbit. -/
private theorem cubic_of_turning {E L : ℝ} (hrs : rs ≠ 0) (hL : L ≠ 0) (hu : u₁ ≠ u₂)
    (h1 : E ^ 2 = (1 - rs * u₁) * (1 + L ^ 2 * u₁ ^ 2))
    (h2 : E ^ 2 = (1 - rs * u₂) * (1 + L ^ 2 * u₂ ^ 2)) :
    (L ^ 2)⁻¹ = u₁ * u₂ + (u₁ + u₂) * thirdRoot rs u₁ u₂
      ∧ E ^ 2 = 1 - rs * u₁ * u₂ * thirdRoot rs u₁ u₂ * L ^ 2
      ∧ ∀ u, E ^ 2 - (1 - rs * u) * (1 + L ^ 2 * u ^ 2)
          = L ^ 2 * (rs * ((u - u₁) * (u - u₂) * (u - thirdRoot rs u₁ u₂))) := by
  have hrs3 := mul_thirdRoot hrs u₁ u₂
  have hdiff : rs * (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2) - (u₁ + u₂) + rs / L ^ 2 = 0 := by
    have h3 : (u₂ - u₁) * (rs * L ^ 2 * (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2) - L ^ 2 * (u₁ + u₂) + rs)
        = 0 := by linear_combination h2 - h1
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hu.symm)
    field_simp
    linear_combination h4
  have hinv : (L ^ 2)⁻¹ = u₁ * u₂ + (u₁ + u₂) * thirdRoot rs u₁ u₂ := by
    refine mul_left_cancel₀ hrs ?_
    rw [← div_eq_mul_inv]
    linear_combination hdiff - (u₁ + u₂) * hrs3
  have hinvL : L ^ 2 * (u₁ * u₂ + (u₁ + u₂) * thirdRoot rs u₁ u₂) = 1 := by
    rw [← hinv, mul_inv_cancel₀ (pow_ne_zero 2 hL)]
  have hEn : E ^ 2 = 1 - rs * u₁ * u₂ * thirdRoot rs u₁ u₂ * L ^ 2 := by
    linear_combination h1 + rs * u₁ * hinvL - L ^ 2 * u₁ ^ 2 * hrs3
  refine ⟨hinv, hEn, fun u => ?_⟩
  linear_combination hEn - rs * u * hinvL + L ^ 2 * u ^ 2 * hrs3

/-- A geodesic between two turning radii `1/u₁ > 1/u₂` that it attains, with the third root
`u₃` of the cubic of the radial equation: `u₂ < u₃`. -/
private theorem IsEquatorialGeodesic.lt_thirdRoot_of_extrema
    (h : IsEquatorialGeodesic rs hrs 1 x s) {la lb u₁ u₂ u₃ L : ℝ} (ha : la ∈ s) (hb : lb ∈ s)
    (hrs0 : 0 < rs) (hu1 : 0 < u₁) (hu12 : u₁ < u₂) (hu1def : u₁ = (x la 1)⁻¹)
    (hu2def : u₂ = (x lb 1)⁻¹) (hpb : deriv x lb 1 = 0) (hnc : ¬∀ l ∈ s, deriv x l 1 = 0)
    (hL : L = BlackHoles.angularMomentum x la) (hL0 : L ≠ 0)
    (hinv : (L ^ 2)⁻¹ = u₁ * u₂ + (u₁ + u₂) * u₃)
    (hrs3 : rs * u₃ = 1 - rs * (u₁ + u₂))
    (hcubic : ∀ l ∈ s, deriv x l 1 ^ 2
      = L ^ 2 * (rs * (((x l 1)⁻¹ - u₁) * ((x l 1)⁻¹ - u₂) * ((x l 1)⁻¹ - u₃)))) :
    u₂ < u₃ := by
  have hL2 : 0 < L ^ 2 := by positivity
  -- the third root is not below `u₂`
  have hu23 : u₂ ≤ u₃ := by
    by_contra hc
    obtain ⟨u, hu3, hu2⟩ := exists_between (max_lt hu12 (not_le.1 hc))
    have hu1' : u₁ < u := (le_max_left _ _).trans_lt hu3
    have hu3' : u₃ < u := (le_max_right _ _).trans_lt hu3
    have hu0 : 0 < u := hu1.trans hu1'
    have hmem : u⁻¹ ∈ uIcc (x la 1) (x lb 1) := by
      have h3 : x lb 1 ≤ u⁻¹ := by
        rw [← inv_inv (x lb 1), ← hu2def]
        exact inv_anti₀ hu0 hu2.le
      have h4 : u⁻¹ ≤ x la 1 := by
        rw [← inv_inv (x la 1), ← hu1def]
        exact inv_anti₀ hu1 hu1'.le
      exact Icc_subset_uIcc' ⟨h3, h4⟩
    have hsub : uIcc la lb ⊆ s := h.isPreconnected.ordConnected.uIcc_subset ha hb
    obtain ⟨l, hl, hle⟩ := intermediate_value_uIcc (f := fun l => x l 1)
      (fun l hl => (h.hasDerivAt_radius (hsub hl)).continuousAt.continuousWithinAt) hmem
    have h5 := hcubic l (hsub hl)
    rw [show x l 1 = u⁻¹ from hle, inv_inv] at h5
    have h6 : (u - u₁) * (u - u₂) * (u - u₃) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.2 hu1') (sub_neg.2 hu2))
        (sub_pos.2 hu3')
    have h7 := mul_neg_of_pos_of_neg hL2 (mul_neg_of_pos_of_neg hrs0 h6)
    exact absurd (sq_nonneg (deriv x l 1)) (not_le.2 (h5 ▸ h7))
  -- and it is not equal to `u₂`: then the smallest radius would be an unstable circle
  refine lt_of_le_of_ne hu23 fun heq => hnc fun l hl => ?_
  have hLb : BlackHoles.angularMomentum x lb = L := by
    rw [hL]
    exact h.angularMomentum_const hb ha
  have hacc : radialAcceleration rs 1 (BlackHoles.angularMomentum x lb) (x lb 1) = 0 := by
    have e : x lb 1 = u₂⁻¹ := by rw [hu2def, inv_inv]
    have hu20 : u₂ ≠ 0 := (hu1.trans hu12).ne'
    have hkey : u₂ - 3 / 2 * rs * u₂ ^ 2 - rs / 2 * (L ^ 2)⁻¹ = 0 := by
      rw [hinv, ← heq]
      have h3 : rs * u₂ = 1 - rs * (u₁ + u₂) := by
        have h4 := hrs3
        rwa [← heq] at h4
      linear_combination (-u₂) * h3
    have e2 : radialAcceleration rs 1 L u₂⁻¹
        = u₂ ^ 2 * L ^ 2 * (u₂ - 3 / 2 * rs * u₂ ^ 2 - rs / 2 * (L ^ 2)⁻¹) := by
      rw [radialAcceleration]
      field_simp
      ring
    rw [hLb, e, e2, hkey, mul_zero]
  have hconst := h.radius_const_of_equilibrium hb hpb hacc
  have heq' : (fun l => x l 1) =ᶠ[𝓝 l] fun _ => x lb 1 :=
    Filter.eventuallyEq_of_mem (h.isOpen.mem_nhds hl) hconst
  exact (h.hasDerivAt_radius hl).unique
    ((hasDerivAt_const l (x lb 1)).congr_of_eventuallyEq heq')

/-- **Every timelike orbit with two turning radii is one of the bound orbits**: let the radius of
an equatorial geodesic of a body have a largest value `r(λ_a)` and a smallest value `r(λ_b)`, which
differ. Then `u₁ = 1/r(λ_a)`, `u₂ = 1/r(λ_b)` are data of a bound orbit, and the geodesic is a copy
of it: with the parameter `±λ + c`, shifted in time and angle, and possibly reflected. -/
theorem IsEquatorialGeodesic.exists_eqOn_boundOrbit (h : IsEquatorialGeodesic rs hrs 1 x s)
    {la lb : ℝ} (ha : la ∈ s) (hb : lb ∈ s) (hmax : ∀ l ∈ s, x l 1 ≤ x la 1)
    (hmin : ∀ l ∈ s, x lb 1 ≤ x l 1) (hne : x lb 1 ≠ x la 1) :
    IsBoundData rs (x la 1)⁻¹ (x lb 1)⁻¹
      ∧ ∀ y τ, IsBoundOrbit rs hrs (x la 1)⁻¹ (x lb 1)⁻¹ y τ →
        ∃ k c t₀ σ φ₀ : ℝ, k ^ 2 = 1 ∧ σ ^ 2 = 1 ∧ EqOn x (copyCurve y k c t₀ σ φ₀) s := by
  set u₁ := (x la 1)⁻¹ with hu1def
  set u₂ := (x lb 1)⁻¹ with hu2def
  have hra : 0 < x la 1 := h.radius_pos ha
  have hrb : 0 < x lb 1 := h.radius_pos hb
  have hu1 : 0 < u₁ := inv_pos.2 hra
  have hu12 : u₁ < u₂ := inv_strictAnti₀ hrb (lt_of_le_of_ne (hmax lb hb) hne)
  have hpa : deriv x la 1 = 0 :=
    IsLocalMax.hasDerivAt_eq_zero (Filter.eventually_of_mem (h.isOpen.mem_nhds ha) hmax)
      (h.hasDerivAt_radius ha)
  have hpb : deriv x lb 1 = 0 :=
    IsLocalMin.hasDerivAt_eq_zero (Filter.eventually_of_mem (h.isOpen.mem_nhds hb) hmin)
      (h.hasDerivAt_radius hb)
  set E := BlackHoles.energy rs x la with hE
  set L := BlackHoles.angularMomentum x la with hL
  -- the radial equation in terms of `u = 1/r`
  have hrad : ∀ l ∈ s, deriv x l 1 ^ 2
      = E ^ 2 - (1 - rs * (x l 1)⁻¹) * (1 + L ^ 2 * (x l 1)⁻¹ ^ 2) := fun l hl => by
    have h1 := h.radial hl ha
    rw [← hE, ← hL] at h1
    rw [← h1, effectivePotential]
    ring
  have h1 : E ^ 2 = (1 - rs * u₁) * (1 + L ^ 2 * u₁ ^ 2) := by
    have h2 := hrad la ha
    rw [hpa, ← hu1def] at h2
    linear_combination -h2
  have h2 : E ^ 2 = (1 - rs * u₂) * (1 + L ^ 2 * u₂ ^ 2) := by
    have h3 := hrad lb hb
    rw [hpb, ← hu2def] at h3
    linear_combination -h3
  -- the radius is not constant
  have hnc : ¬ ∀ l ∈ s, deriv x l 1 = 0 := fun hc => by
    refine hne ?_
    refine h.isOpen.is_const_of_deriv_eq_zero h.isPreconnected
      (fun l hl => (h.hasDerivAt_radius hl).differentiableAt.differentiableWithinAt)
      (fun l hl => ?_) hb ha
    rw [(h.hasDerivAt_radius hl).deriv, hc l hl, Pi.zero_apply]
  have hrs0 : 0 < rs := by
    refine lt_of_le_of_ne hrs fun h0 => hnc fun l hl => ?_
    rw [← h0] at h1 h2
    have h3 : L ^ 2 * (u₂ ^ 2 - u₁ ^ 2) = 0 := by linear_combination h1 - h2
    have h4 : u₂ ^ 2 - u₁ ^ 2 ≠ 0 :=
      (sub_pos.2 (pow_lt_pow_left₀ hu12 hu1.le two_ne_zero)).ne'
    have h5 : L ^ 2 = 0 := (mul_eq_zero.1 h3).resolve_right h4
    have h6 := hrad l hl
    rw [← h0, h5] at h6
    rw [h5] at h1
    exact pow_eq_zero_iff two_ne_zero |>.1 (by rw [h6, h1]; ring)
  have hL0 : L ≠ 0 := fun h0 => by
    rw [h0] at h1 h2
    have : rs * u₁ = rs * u₂ := by linear_combination h1 - h2
    exact hu12.ne (mul_left_cancel₀ hrs0.ne' this)
  have hL2 : 0 < L ^ 2 := by positivity
  obtain ⟨hinv, hEn, hcub⟩ := cubic_of_turning hrs0.ne' hL0 hu12.ne h1 h2
  set u₃ := thirdRoot rs u₁ u₂ with hu3def
  have hrs3 : rs * u₃ = 1 - rs * (u₁ + u₂) := mul_thirdRoot hrs0.ne' u₁ u₂
  have hcubic : ∀ l ∈ s, deriv x l 1 ^ 2
      = L ^ 2 * (rs * (((x l 1)⁻¹ - u₁) * ((x l 1)⁻¹ - u₂) * ((x l 1)⁻¹ - u₃))) := fun l hl => by
    rw [hrad l hl, hcub]
  have hu23' : u₂ < u₃ :=
    h.lt_thirdRoot_of_extrema ha hb hrs0 hu1 hu12 hu1def hu2def hpb hnc hL hL0 hinv hrs3 hcubic
  have hdata : IsBoundData rs u₁ u₂ := by
    refine ⟨hrs0, hu1, hu12, ?_⟩
    have := mul_lt_mul_of_pos_left hu23' hrs0
    nlinarith
  refine ⟨hdata, fun y τ hy => ?_⟩
  have hLy : boundAngularMomentum rs u₁ u₂ ^ 2 = L ^ 2 := by
    have h3 := hdata.inv_sq_angularMomentum
    rw [← hu3def, ← hinv] at h3
    exact inv_injective h3
  have hEy : boundEnergy rs u₁ u₂ ^ 2 = E ^ 2 := by
    rw [hdata.sq_energy, hLy, hEn, hu3def]
  set k := E / boundEnergy rs u₁ u₂ with hk
  have hE0 : E ≠ 0 := by
    intro h0
    have h3 : 0 < (1 - rs * u₁) * (1 + L ^ 2 * u₁ ^ 2) := by
      have := hdata.rs_mul_inverseRadius_lt 0
      rw [boundInverseRadius_zero] at this
      exact mul_pos (sub_pos.2 this) (by positivity)
    rw [← h1, h0] at h3
    norm_num at h3
  have hEy0 : boundEnergy rs u₁ u₂ ≠ 0 := fun h0 => by
    rw [h0] at hEy
    exact hE0 (pow_eq_zero_iff two_ne_zero |>.1 (by rw [← hEy]; ring))
  have hk2 : k ^ 2 = 1 := by
    rw [hk, div_pow, hEy, div_self (pow_ne_zero 2 hE0)]
  have hk0 : k ≠ 0 := div_ne_zero hE0 hEy0
  set σ := L / (k * boundAngularMomentum rs u₁ u₂) with hσ
  have hLy0 : boundAngularMomentum rs u₁ u₂ ≠ 0 := hdata.angularMomentum_pos.ne'
  have hσ2 : σ ^ 2 = 1 := by
    rw [hσ, div_pow, mul_pow, hk2, one_mul, hLy, div_self hL2.ne']
  have hy1 : y 0 1 = x la 1 := by
    rw [hy.radius, hy.param_zero, boundInverseRadius_zero, hu1def, inv_inv]
  have hyp : deriv y 0 1 = 0 := by
    rw [hy.radialVelocity, hy.param_zero, sin_zero]
    ring
  have hcopy := h.eqOn_copy hy.geodesic (k := k) (σ := σ) (m := 0) hk0 hσ2 ha (mem_univ 0)
    hy1.symm (by rw [hpa, hyp, mul_zero])
    (by rw [hy.energy, hk, div_mul_cancel₀ _ hEy0, hE])
    (by
      rw [hy.angularMomentum, hσ, ← hL]
      field_simp)
  rw [preimage_univ, inter_univ] at hcopy
  exact ⟨k, _, _, σ, _, hk2, hσ2, hcopy⟩

end PhysicsMath.Relativity.ClassicalTests
