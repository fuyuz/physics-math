module

public import PhysicsMath.Relativity.BlackHoles.CircularOrbits
public import PhysicsMath.Relativity.BlackHoles.Ringdown.Potentials

/-!
# The ringing and the light that circles the black hole

Light can circle a Schwarzschild black hole at `r = 3 r_s/2`, with the angular velocity
`Ω = c · 2/(3√3 r_s)`, and neighbouring rays leave that circle at a rate `λ` that happens to equal
`Ω`. For large `l` the potential of a perturbation has its maximum near that circle, with
`V_max/l(l+1) → 4/(27 r_s²)`. The estimate of Schutz and Will for the frequencies,
`ω² = V_max - i(n + 1/2) √(-2 V''_max)`, then gives `ω/l → Ω` and `-Im ω → (n + 1/2) λ`: the real
part of a ringing frequency is the orbital frequency of light, and the damping is the rate of the
instability of the orbit.

Units with `c = 1`: `x⁰` is the time.

## Physical assumptions
Inputs: the geodesic equation of light; the potentials of Regge and Wheeler; and the estimate of
Schutz and Will (first order WKB), which is not derived here. The last three theorems are about
numbers satisfying that estimate, not about solutions of the wave equation.

## Main definitions
- `lightRingRate rs = 2/(3√3 r_s)`
- `IsSchutzWillEstimate V x₀ n ω`

## Main results
- `lapse_div_sq_le`, `lapse_div_sq_eq_iff`: `f/r²` has its only maximum at `3 r_s/2`
- `sq_angularVelocity_lightRing`, `sq_radialVelocity_of_critical`: the orbit and its neighbours
- `tendsto_maximum`, `tendsto_maximum_value`
- `tendsto_re_of_schutzWill`, `tendsto_im_of_schutzWill`

## Not covered
The accuracy of the estimate: that the equation has frequencies near these numbers. Existence of the
rays that leave the circle.

## References
- B. F. Schutz, C. M. Will, *Black hole normal modes: a semianalytic approach*,
  Astrophys. J. 291, L33 (1985)
- V. Cardoso, A. S. Miranda, E. Berti, H. Witek, V. T. Zanchin, *Geodesic stability, Lyapunov
  exponents and quasinormal modes*, Phys. Rev. D 79, 064016 (2009)
-/

@[expose] public section

open Filter Set Complex Matrix PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General
open scoped Topology Matrix

namespace PhysicsMath.Relativity.BlackHoles

variable {rs r : ℝ} {s n : ℕ}

/-- The angular velocity `2/(3√3 r_s)` of light on the circle `r = 3 r_s/2`. -/
noncomputable def lightRingRate (rs : ℝ) : ℝ := 2 / (3 * √3 * rs)

theorem lightRingRate_pos (hrs : 0 < rs) : 0 < lightRingRate rs :=
  div_pos two_pos (mul_pos (mul_pos three_pos (Real.sqrt_pos.2 three_pos)) hrs)

theorem sq_lightRingRate (rs : ℝ) : lightRingRate rs ^ 2 = 4 / (27 * rs ^ 2) := by
  rw [lightRingRate, div_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_three]
  ring

/-! ### The circle of light and its neighbours -/

private theorem four_div_sub (hrs : rs ≠ 0) (hr : r ≠ 0) :
    4 / (27 * rs ^ 2) - (1 - rs / r) / r ^ 2
      = (2 * r - 3 * rs) ^ 2 * (r + 3 * rs) / (27 * rs ^ 2 * r ^ 3) := by
  field_simp
  ring

/-- `(1 - r_s/r)/r² ≤ 4/(27 r_s²)`. -/
theorem lapse_div_sq_le (hrs : 0 < rs) (hr : 0 < r) :
    (1 - rs / r) / r ^ 2 ≤ 4 / (27 * rs ^ 2) := by
  rw [← sub_nonneg, four_div_sub hrs.ne' hr.ne']
  positivity

/-- Equality holds only at `r = 3 r_s/2`. -/
theorem lapse_div_sq_eq_iff (hrs : 0 < rs) (hr : 0 < r) :
    (1 - rs / r) / r ^ 2 = 4 / (27 * rs ^ 2) ↔ r = 3 * rs / 2 := by
  rw [eq_comm, ← sub_eq_zero, four_div_sub hrs.ne' hr.ne', div_eq_zero_iff,
    or_iff_left (by positivity), mul_eq_zero,
    or_iff_left (add_pos hr (mul_pos three_pos hrs)).ne', pow_eq_zero_iff two_ne_zero]
  constructor <;> intro h <;> linarith

/-- **The orbital frequency of light**: on a circular light orbit `(dφ/dx⁰)² = Ω²`. -/
theorem sq_angularVelocity_lightRing (hrs : 0 < rs) {R : ℝ} {x : ℝ → Fin 4 → ℝ} {S : Set ℝ}
    {l : ℝ} (h : IsCircularOrbit rs hrs.le R x S) (hl : l ∈ S) (hv : deriv x l ≠ 0)
    (hnull : deriv x l ⬝ᵥ ((schwarzschildMetric rs hrs.le).toFun (x l) *ᵥ deriv x l) = 0) :
    (deriv x l 3 / deriv x l 0) ^ 2 = lightRingRate rs ^ 2 := by
  have hR : R = 3 * rs / 2 :=
    (exists_circular_null_iff hrs).1 ⟨x, S, h, l, hl, hv, hnull⟩
  have k := h.kepler hl (h.deriv_time_ne_zero hl hv) 1
  rw [one_mul, one_pow, one_mul] at k
  rw [k, sq_lightRingRate, hR]
  have := hrs.ne'
  field_simp
  ring

/-- The rate `(1 - r_s/r) √((r + 3 r_s)/r³)` at which a ray with the critical impact parameter
approaches or leaves the circle, per unit distance from it. -/
noncomputable def escapeRate (rs r : ℝ) : ℝ := (1 - rs / r) * √((r + 3 * rs) / r ^ 3)

/-- **The instability of the orbit**: its rate at the circle equals the angular velocity. -/
theorem escapeRate_lightRing (hrs : 0 < rs) : escapeRate rs (3 * rs / 2) = lightRingRate rs := by
  have h0 := hrs.ne'
  have e1 : (3 * rs / 2 + 3 * rs) / (3 * rs / 2) ^ 3 = (2 / rs) ^ 2 / 3 := by
    field_simp
    ring
  have e2 : 1 - rs / (3 * rs / 2) = 1 / 3 := by
    field_simp
    ring
  rw [escapeRate, e1, e2, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (div_nonneg zero_le_two hrs.le),
    lightRingRate]
  field_simp

theorem continuousAt_escapeRate (rs : ℝ) (hr : 0 < r) : ContinuousAt (escapeRate rs) r := by
  have h1 := hr.ne'
  have h3 := pow_ne_zero 3 h1
  refine ContinuousAt.mul ?_ (ContinuousAt.sqrt ?_)
  · exact continuousAt_const.sub (continuousAt_const.div continuousAt_id h1)
  · exact (continuousAt_id.add continuousAt_const).div (continuousAt_id.pow 3) h3

/-- **A ray that neighbours the circle**: a light ray in the equatorial plane with the same ratio
of angular momentum to energy, `L² = (27 r_s²/4) E²`, obeys
`(dr/dx⁰)² = (λ(r) (r - 3r_s/2))²` with `λ(3 r_s/2) = Ω`. -/
theorem sq_radialVelocity_of_critical (hrs : 0 < rs) {x : ℝ → Fin 4 → ℝ} {S : Set ℝ} {l₀ l : ℝ}
    (hx : IsGeodesicOn (schwarzschildMetric rs hrs.le) x S) (hS : IsOpen S)
    (hS' : IsPreconnected S) (h₀ : l₀ ∈ S) (hθ : x l₀ 2 = Real.pi / 2) (hθ' : deriv x l₀ 2 = 0)
    (hnull : deriv x l₀ ⬝ᵥ ((schwarzschildMetric rs hrs.le).toFun (x l₀) *ᵥ deriv x l₀) = 0)
    (hE : energy rs x l₀ ≠ 0)
    (hb : angularMomentum x l₀ ^ 2 = 27 * rs ^ 2 / 4 * energy rs x l₀ ^ 2) (hl : l ∈ S) :
    (deriv x l 1 / deriv x l 0) ^ 2
      = (escapeRate rs (x l 1) * (x l 1 - 3 * rs / 2)) ^ 2 := by
  have hy := hx.mem_domain l hl
  have hrr : rs < x l 1 := hy.1
  have hr0 := hrs.trans hrr
  have hf : 0 < 1 - rs / x l 1 := sub_pos.2 ((div_lt_one hr0).2 hrr)
  have rad := radial_equation hx hS hS' h₀ hθ hθ' hnull hl
  have eE := energy_eq hx hS hS' h₀ hl
  have hdt : deriv x l 0 = energy rs x l₀ / (1 - rs / x l 1) := by
    rw [eE, energy]
    have := hf.ne'
    field_simp
  rw [effectivePotential, zero_add, hb] at rad
  have hsq : √((x l 1 + 3 * rs) / x l 1 ^ 3) ^ 2 = (x l 1 + 3 * rs) / x l 1 ^ 3 :=
    Real.sq_sqrt (div_nonneg (add_nonneg hr0.le (mul_nonneg zero_le_three hrs.le))
      (pow_nonneg hr0.le 3))
  have hr1 := hr0.ne'
  have id : (1 - rs / x l 1) * (27 * rs ^ 2 / 4 / x l 1 ^ 2)
      = 1 - (x l 1 + 3 * rs) / x l 1 ^ 3 * (x l 1 - 3 * rs / 2) ^ 2 := by
    field_simp
    ring
  have hv : deriv x l 1 ^ 2 = energy rs x l₀ ^ 2
      * ((x l 1 + 3 * rs) / x l 1 ^ 3 * (x l 1 - 3 * rs / 2) ^ 2) := by
    linear_combination rad - energy rs x l₀ ^ 2 * id
  rw [div_pow, hv, hdt, div_pow, escapeRate, mul_pow, mul_pow, hsq]
  have h1 := hf.ne'
  field_simp

/-! ### The maximum of the potential for large `l` -/

private theorem abs_potential_sub_le (hrs : 0 < rs) (hr : rs < r) (s l : ℕ) :
    |reggeWheelerPotential rs s l r - l * (l + 1) * ((1 - rs / r) / r ^ 2)|
      ≤ |1 - (s : ℝ) ^ 2| * (4 / (27 * rs ^ 2)) := by
  have hr0 := hrs.trans hr
  have hu : 0 ≤ rs / r := (div_pos hrs hr0).le
  have hu1 : rs / r ≤ 1 := ((div_lt_one hr0).2 hr).le
  have hF : 0 ≤ (1 - rs / r) / r ^ 2 := div_nonneg (sub_nonneg.2 hu1) (sq_nonneg _)
  have e : reggeWheelerPotential rs s l r - l * (l + 1) * ((1 - rs / r) / r ^ 2)
      = (1 - (s : ℝ) ^ 2) * (rs / r * ((1 - rs / r) / r ^ 2)) := by
    rw [reggeWheelerPotential]
    have := hr0.ne'
    field_simp
    ring
  rw [e, abs_mul, abs_of_nonneg (mul_nonneg hu hF)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact (mul_le_of_le_one_left hF hu1).trans (lapse_div_sq_le hrs hr0)

private theorem tendsto_natCast_mul_succ :
    Tendsto (fun l : ℕ => (l : ℝ) * (l + 1)) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

variable {r₀ : ℕ → ℝ}

/-- At a maximum `r₀` of the potential, `V` is at least its value at `3 r_s/2`, and at most
`(l(l+1) + |1 - s²|) · 4/(27 r_s²)`. -/
private theorem maximum_bounds (hrs : 0 < rs) {s l : ℕ} {r : ℝ} (hr : rs < r)
    (hmax : IsMaxOn (reggeWheelerPotential rs s l) (Ioi rs) r) :
    |reggeWheelerPotential rs s l r - l * (l + 1) * (4 / (27 * rs ^ 2))|
        ≤ |1 - (s : ℝ) ^ 2| * (4 / (27 * rs ^ 2))
      ∧ l * (l + 1) * (4 / (27 * rs ^ 2) - (1 - rs / r) / r ^ 2)
        ≤ 2 * (|1 - (s : ℝ) ^ 2| * (4 / (27 * rs ^ 2))) := by
  have h3 : rs < 3 * rs / 2 := by linarith
  have hm : reggeWheelerPotential rs s l (3 * rs / 2) ≤ reggeWheelerPotential rs s l r := hmax h3
  have hF := (lapse_div_sq_eq_iff hrs (hrs.trans h3)).2 rfl
  have a := abs_le.1 (abs_potential_sub_le hrs hr s l)
  have b := abs_le.1 (abs_potential_sub_le hrs h3 s l)
  rw [hF] at b
  have c := mul_le_mul_of_nonneg_left (lapse_div_sq_le hrs (hrs.trans hr))
    (show (0 : ℝ) ≤ l * (l + 1) by positivity)
  refine ⟨abs_le.2 ⟨by linarith [b.1], by linarith [a.2]⟩, ?_⟩
  rw [mul_sub]
  linarith [a.2, b.1]

/-- **The maximum tends to the circle of light** as `l → ∞`. -/
theorem tendsto_maximum (hrs : 0 < rs) (s : ℕ) (h₀ : ∀ᶠ l in atTop, rs < r₀ l)
    (hmax : ∀ᶠ l in atTop, IsMaxOn (reggeWheelerPotential rs s l) (Ioi rs) (r₀ l)) :
    Tendsto r₀ atTop (𝓝 (3 * rs / 2)) := by
  set B := |1 - (s : ℝ) ^ 2| * (4 / (27 * rs ^ 2)) with hB
  set u : ℕ → ℝ := fun l => rs / r₀ l with hu
  have bound : ∀ᶠ l : ℕ in atTop,
      (u l - 2 / 3) ^ 2 ≤ 3 * rs ^ 2 * (2 * B) / (l * (l + 1)) := by
    filter_upwards [h₀, hmax, eventually_gt_atTop 0] with l hr hm hl
    have hr0 := hrs.trans hr
    have hL : (0 : ℝ) < l * (l + 1) := by
      have : (0 : ℝ) < l := by exact_mod_cast hl
      positivity
    have h := (maximum_bounds hrs hr hm).2
    have e : 4 / (27 * rs ^ 2) - (1 - rs / r₀ l) / r₀ l ^ 2
        = (u l - 2 / 3) ^ 2 * (u l + 1 / 3) / rs ^ 2 := by
      have := hr0.ne'
      have := hrs.ne'
      rw [hu]
      field_simp
      ring
    have hu0 : 0 ≤ u l := (div_pos hrs hr0).le
    have h1 : (u l - 2 / 3) ^ 2 / (3 * rs ^ 2) ≤ (u l - 2 / 3) ^ 2 * (u l + 1 / 3) / rs ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos three_pos (pow_pos hrs 2)) (pow_pos hrs 2)]
      have := mul_nonneg (mul_nonneg (sq_nonneg (u l - 2 / 3)) (sq_nonneg rs)) hu0
      linarith
    rw [e, ← hB] at h
    have h2 := (mul_le_mul_of_nonneg_left h1 hL.le).trans h
    rw [le_div_iff₀ hL]
    rw [mul_div_assoc', div_le_iff₀ (mul_pos three_pos (pow_pos hrs 2))] at h2
    linear_combination h2
  have zero : Tendsto (fun l => (u l - 2 / 3) ^ 2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) bound
      (tendsto_const_nhds.div_atTop tendsto_natCast_mul_succ)
  have hlim : Tendsto u atTop (𝓝 (2 / 3)) := by
    have := zero.sqrt
    rw [Real.sqrt_zero] at this
    simp only [Real.sqrt_sq_eq_abs] at this
    exact tendsto_sub_nhds_zero_iff.1 ((tendsto_zero_iff_abs_tendsto_zero _).2 this)
  have h := (tendsto_const_nhds (x := rs)).div hlim (by norm_num)
  have e : rs / (2 / 3) = 3 * rs / 2 := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [h₀] with l hr
  rw [Pi.div_apply, hu, div_div_cancel₀ hrs.ne']

/-- **The height of the maximum**: `V_max/(l(l+1)) → 4/(27 r_s²) = Ω²`. -/
theorem tendsto_maximum_value (hrs : 0 < rs) (s : ℕ) (h₀ : ∀ᶠ l in atTop, rs < r₀ l)
    (hmax : ∀ᶠ l in atTop, IsMaxOn (reggeWheelerPotential rs s l) (Ioi rs) (r₀ l)) :
    Tendsto (fun l : ℕ => reggeWheelerPotential rs s l (r₀ l) / (l * (l + 1))) atTop
      (𝓝 (4 / (27 * rs ^ 2))) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds
    (x := |1 - (s : ℝ) ^ 2| * (4 / (27 * rs ^ 2)))).div_atTop tendsto_natCast_mul_succ)
  filter_upwards [h₀, hmax, eventually_gt_atTop 0] with l hr hm hl
  have hL : (0 : ℝ) < l * (l + 1) := by
    have : (0 : ℝ) < l := by exact_mod_cast hl
    positivity
  have e : reggeWheelerPotential rs s l (r₀ l) / (l * (l + 1)) - 4 / (27 * rs ^ 2)
      = (reggeWheelerPotential rs s l (r₀ l) - l * (l + 1) * (4 / (27 * rs ^ 2)))
        / (l * (l + 1)) := by
    rw [sub_div, mul_div_cancel_left₀ _ hL.ne']
  rw [e, Real.norm_eq_abs, abs_div, abs_of_pos hL]
  exact div_le_div_of_nonneg_right (maximum_bounds hrs hr hm).1 hL.le

/-! ### The estimate of Schutz and Will -/

/-- `ω² = V(x₀) - i(n + 1/2) √(-2 V''(x₀))`, the estimate of Schutz and Will for the `n`-th
frequency of a potential with its maximum at `x₀`; `Re ω > 0` selects one of the two roots. -/
structure IsSchutzWillEstimate (V : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) (ω : ℂ) : Prop where
  re_pos : 0 < ω.re
  sq_eq : ω ^ 2 = V x₀ - I * (n + 1 / 2) * √(-2 * deriv (deriv V) x₀)

/-- The second derivative with respect to the tortoise coordinate at a maximum. -/
private theorem deriv_deriv_ringPotential (hrs : 0 < rs) {s l : ℕ} {x₀ : ℝ}
    (hmax : IsMaxOn (ringPotential rs s l) univ x₀) :
    deriv (deriv (ringPotential rs s l)) x₀
      = -((1 - rs / tortoiseRadius rs x₀) ^ 2
        * (4 * (l * (l + 1)) * tortoiseRadius rs x₀
          + 3 * (1 - (s : ℝ) ^ 2 - l * (l + 1)) * rs) / tortoiseRadius rs x₀ ^ 5) := by
  set N : ℝ → ℝ := fun r => 2 * (l * (l + 1)) * r ^ 2
    + 3 * (1 - (s : ℝ) ^ 2 - l * (l + 1)) * rs * r - 4 * (1 - (s : ℝ) ^ 2) * rs ^ 2 with hN
  have hρ := hasDerivAt_tortoiseRadius hrs
  have h0 := fun x => (tortoiseRadius_pos hrs x).ne'
  have d1 : ∀ x, HasDerivAt (ringPotential rs s l)
      (-N (tortoiseRadius rs x) / tortoiseRadius rs x ^ 5
        * (1 - rs / tortoiseRadius rs x)) x := fun x =>
    (hasDerivAt_reggeWheelerPotential rs s l (h0 x)).comp x (hρ x)
  have hf : ∀ x, 0 < 1 - rs / tortoiseRadius rs x := fun x =>
    sub_pos.2 ((div_lt_one (tortoiseRadius_pos hrs x)).2 (lt_tortoiseRadius hrs x))
  have hN0 : N (tortoiseRadius rs x₀) = 0 := by
    have h := (hmax.isLocalMax univ_mem).hasDerivAt_eq_zero (d1 x₀)
    have h1 := (mul_eq_zero.1 h).resolve_right (hf x₀).ne'
    rwa [div_eq_zero_iff, or_iff_left (pow_ne_zero 5 (h0 x₀)), neg_eq_zero] at h1
  have e : deriv (ringPotential rs s l) = fun x => -N (tortoiseRadius rs x)
      / tortoiseRadius rs x ^ 5 * (1 - rs / tortoiseRadius rs x) :=
    funext fun x => (d1 x).deriv
  have dN : HasDerivAt N (4 * (l * (l + 1)) * tortoiseRadius rs x₀
      + 3 * (1 - (s : ℝ) ^ 2 - l * (l + 1)) * rs) (tortoiseRadius rs x₀) := by
    refine (((hasDerivAt_pow 2 _).const_mul (2 * ((l : ℝ) * (l + 1)))).add
      ((hasDerivAt_id' _).const_mul (3 * (1 - (s : ℝ) ^ 2 - l * (l + 1)) * rs))
      |>.sub_const (4 * (1 - (s : ℝ) ^ 2) * rs ^ 2)).congr_deriv ?_
    push_cast
    ring
  have dq := (dN.comp x₀ (hρ x₀)).fun_neg.fun_div ((hρ x₀).fun_pow 5) (pow_ne_zero 5 (h0 x₀))
  have df := ((hasDerivAt_const x₀ rs).fun_div (hρ x₀) (h0 x₀)).const_sub 1
  rw [e]
  refine ((dq.fun_mul df).congr_deriv ?_).deriv
  simp only [Function.comp_apply, hN0]
  have := h0 x₀
  field_simp
  ring

private theorem isMaxOn_radius (hrs : 0 < rs) {s l : ℕ} {x₀ : ℝ}
    (hmax : IsMaxOn (ringPotential rs s l) univ x₀) :
    IsMaxOn (reggeWheelerPotential rs s l) (Ioi rs) (tortoiseRadius rs x₀) := by
  intro r hr
  have h := hmax (mem_univ (tortoise rs r))
  change ringPotential rs s l (tortoise rs r) ≤ ringPotential rs s l x₀ at h
  rwa [ringPotential_tortoise hrs hr] at h

variable {x₀ : ℕ → ℝ} {ω : ℕ → ℂ}

/-- `√(-2V''_max)/l → 8/(27 r_s²)`. -/
private theorem tendsto_curvature (hrs : 0 < rs) (s : ℕ)
    (hmax : ∀ᶠ l in atTop, IsMaxOn (ringPotential rs s l) univ (x₀ l)) :
    Tendsto (fun l : ℕ => √(-2 * deriv (deriv (ringPotential rs s l)) (x₀ l)) / l) atTop
      (𝓝 (8 / (27 * rs ^ 2))) := by
  set ρ : ℕ → ℝ := fun l => tortoiseRadius rs (x₀ l) with hρdef
  have hρ : Tendsto ρ atTop (𝓝 (3 * rs / 2)) :=
    tendsto_maximum hrs s (Eventually.of_forall fun l => lt_tortoiseRadius hrs _)
      (hmax.mono fun l h => isMaxOn_radius hrs h)
  have h0 : (3 * rs / 2 : ℝ) ≠ 0 := by
    have := hrs.ne'
    positivity
  have inv : Tendsto (fun l : ℕ => (1 : ℝ) / l) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have f := (tendsto_const_nhds (x := rs)).div hρ h0
  have lim := (((f.const_sub 1).pow 2).mul
    ((((inv.const_add 1).const_mul 4).mul hρ).add
      ((((inv.pow 2).const_mul (1 - (s : ℝ) ^ 2)).sub (inv.const_add 1)).const_mul 3 |>.mul_const
        rs))).div (hρ.pow 5) (pow_ne_zero 5 h0) |>.const_mul 2 |>.sqrt
  have val : √(2 * ((1 - rs / (3 * rs / 2)) ^ 2 * (4 * (1 + 0) * (3 * rs / 2)
      + 3 * ((1 - (s : ℝ) ^ 2) * 0 ^ 2 - (1 + 0)) * rs) / (3 * rs / 2) ^ 5))
      = 8 / (27 * rs ^ 2) := by
    rw [show (8 / (27 * rs ^ 2) : ℝ) = √((8 / (27 * rs ^ 2)) ^ 2) from
      (Real.sqrt_sq (div_nonneg (by norm_num) (by positivity))).symm]
    congr 1
    have := hrs.ne'
    field_simp
    ring
  rw [val] at lim
  refine lim.congr' ?_
  filter_upwards [hmax, eventually_gt_atTop 0] with l hm hl
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hr := (tortoiseRadius_pos hrs (x₀ l)).ne'
  rw [eq_div_iff hl0.ne', deriv_deriv_ringPotential hrs hm]
  conv_lhs => arg 2; rw [← Real.sqrt_sq hl0.le]
  rw [← Real.sqrt_mul' _ (sq_nonneg _)]
  congr 1
  simp only [Pi.div_apply, hρdef]
  have := hl0.ne'
  field_simp

/-- **The real part is the orbital frequency of light**: `Re ω/l → Ω`. -/
theorem tendsto_re_of_schutzWill (hrs : 0 < rs) (s n : ℕ)
    (hmax : ∀ᶠ l in atTop, IsMaxOn (ringPotential rs s l) univ (x₀ l))
    (hω : ∀ᶠ l in atTop, IsSchutzWillEstimate (ringPotential rs s l) (x₀ l) n (ω l)) :
    Tendsto (fun l : ℕ => ω l / l) atTop (𝓝 (lightRingRate rs)) := by
  have inv : Tendsto (fun l : ℕ => (1 : ℝ) / l) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have height := tendsto_maximum_value hrs s (r₀ := fun l => tortoiseRadius rs (x₀ l))
    (Eventually.of_forall fun l => lt_tortoiseRadius hrs _)
    (hmax.mono fun l h => isMaxOn_radius hrs h)
  -- the square
  have sq : Tendsto (fun l : ℕ => (ω l / l) ^ 2) atTop (𝓝 ((lightRingRate rs : ℂ) ^ 2)) := by
    have a := (continuous_ofReal.tendsto _).comp (height.mul (inv.const_add 1))
    have b := (continuous_ofReal.tendsto _).comp
      ((tendsto_curvature hrs s hmax).mul inv)
    have h := a.sub (b.const_mul (I * (n + 1 / 2)))
    have e : ((4 / (27 * rs ^ 2) * (1 + 0) : ℝ) : ℂ)
        - I * (n + 1 / 2) * ((8 / (27 * rs ^ 2) * 0 : ℝ) : ℂ) = (lightRingRate rs : ℂ) ^ 2 := by
      rw [mul_zero, ofReal_zero, mul_zero, sub_zero, add_zero, mul_one, ← ofReal_pow,
        sq_lightRingRate]
    rw [e] at h
    refine h.congr' ?_
    filter_upwards [hω, eventually_gt_atTop 0] with l hl h0
    have hl0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
    have hl1 : (l : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero l
    simp only [Function.comp_apply]
    rw [div_pow, hl.sq_eq, ringPotential]
    push_cast
    field_simp
  -- the root with positive real part
  have hΩ := lightRingRate_pos hrs
  have sum : Tendsto (fun l : ℕ => ω l / l + lightRingRate rs - (lightRingRate rs : ℂ) * 2)
      atTop (𝓝 0 ) → Tendsto (fun l : ℕ => ω l / l) atTop (𝓝 (lightRingRate rs)) := by
    intro h
    rw [← tendsto_sub_nhds_zero_iff]
    exact h.congr fun l => by ring
  rw [← tendsto_sub_nhds_zero_iff]
  have diff := sq.sub_const ((lightRingRate rs : ℂ) ^ 2)
  rw [sub_self] at diff
  refine squeeze_zero_norm' ?_ (by
    simpa using (tendsto_zero_iff_norm_tendsto_zero.1 diff).div_const (lightRingRate rs))
  filter_upwards [hω, eventually_gt_atTop 0] with l hl h0
  have hl0 : (0 : ℝ) < l := by exact_mod_cast h0
  have hre : lightRingRate rs ≤ ‖ω l / l + lightRingRate rs‖ := by
    refine le_trans ?_ (re_le_norm _)
    rw [add_re, ofReal_re, ← ofReal_natCast, div_ofReal_re]
    exact le_add_of_nonneg_left (div_pos hl.re_pos hl0).le
  rw [le_div_iff₀ hΩ, sq_sub_sq, norm_mul, mul_comm ‖ω l / l + _‖]
  exact mul_le_mul_of_nonneg_left hre (norm_nonneg _)

/-- **The damping is the instability of the orbit**: `Im ω → -(n + 1/2) λ`, `λ = Ω`. -/
theorem tendsto_im_of_schutzWill (hrs : 0 < rs) (s n : ℕ)
    (hmax : ∀ᶠ l in atTop, IsMaxOn (ringPotential rs s l) univ (x₀ l))
    (hω : ∀ᶠ l in atTop, IsSchutzWillEstimate (ringPotential rs s l) (x₀ l) n (ω l)) :
    Tendsto (fun l => (ω l).im) atTop (𝓝 (-((n + 1 / 2) * lightRingRate rs))) := by
  have hΩ := lightRingRate_pos hrs
  have re : Tendsto (fun l : ℕ => (ω l).re / l) atTop (𝓝 (lightRingRate rs)) := by
    have h := (continuous_re.tendsto _).comp (tendsto_re_of_schutzWill hrs s n hmax hω)
    rw [ofReal_re] at h
    refine h.congr fun l => ?_
    rw [Function.comp_apply, ← ofReal_natCast, div_ofReal_re]
  have h := (((tendsto_curvature hrs s hmax).const_mul ((n : ℝ) + 1 / 2)).div
    (re.const_mul 2) (mul_ne_zero two_ne_zero hΩ.ne')).neg
  have e : -((n + 1 / 2) * (8 / (27 * rs ^ 2)) / (2 * lightRingRate rs))
      = -((n + 1 / 2) * lightRingRate rs) := by
    have e1 : (8 / (27 * rs ^ 2) : ℝ) = 2 * lightRingRate rs ^ 2 := by
      rw [sq_lightRingRate]
      ring
    have := hΩ.ne'
    rw [e1]
    field_simp
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [hω, eventually_gt_atTop 0] with l hl h0
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have hre := hl.re_pos.ne'
  have him := congrArg Complex.im hl.sq_eq
  have n1 : ((n : ℂ) + 1 / 2) = ((n + 1 / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [sq, n1] at him
  simp only [mul_im, sub_im, ofReal_im, ofReal_re, I_re, I_im, mul_re, mul_zero, zero_mul,
    one_mul, zero_add, sub_zero, zero_sub] at him
  simp only [Pi.div_apply, neg_mul] at him ⊢
  field_simp
  linear_combination (-2 : ℝ) * him

end PhysicsMath.Relativity.BlackHoles
