module

public import PhysicsMath.Relativity.BlackHoles.Geodesics

/-!
# Circular orbits around a Schwarzschild black hole

Geodesics with constant `r` in the equatorial plane.

## Physical assumptions
- Free fall follows geodesics; bodies are timelike and light is null (see `Geodesics.lean`).

## Main results
- `exists_circular_timelike_iff`: bodies can circle exactly at `r > 3 r_s/2`
- `kepler`: `(dφ/dtime)² = c² r_s/(2 r³)` in coordinate time
- `exists_circular_null_iff`: light can circle exactly at `r = 3 r_s/2`
- `secondDeriv_effectivePotential_pos_iff`, `secondDeriv_effectivePotential_isco`: a circular orbit
  of a body is stable exactly for `r > 3 r_s`, and marginal at `r = 3 r_s`
- `exists_stable_circular_iff`: a stable circular orbit exists exactly for `r > 3 r_s`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §102
- R. M. Wald, *General Relativity*, §6.3
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter Set PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.BlackHoles

variable {rs R c : ℝ} {hrs : 0 ≤ rs} {x : ℝ → Fin 4 → ℝ} {s : Set ℝ} {l : ℝ}

/-- The geodesic `x` moves on the **circle** `r = R` in the equatorial plane for `λ ∈ s`. -/
structure IsCircularOrbit (rs : ℝ) (hrs : 0 ≤ rs) (R : ℝ) (x : ℝ → Fin 4 → ℝ) (s : Set ℝ) :
    Prop where
  isOpen : IsOpen s
  geodesic : IsGeodesicOn (schwarzschildMetric rs hrs) x s
  radius : ∀ l ∈ s, x l 1 = R
  equatorial : ∀ l ∈ s, x l 2 = Real.pi / 2

namespace IsCircularOrbit

theorem lt_radius (h : IsCircularOrbit rs hrs R x s) (hl : l ∈ s) : rs < R :=
  h.radius l hl ▸ (h.geodesic.mem_domain l hl).1

theorem radius_pos (h : IsCircularOrbit rs hrs R x s) (hl : l ∈ s) : 0 < R :=
  lt_of_le_of_lt hrs (h.lt_radius hl)

private theorem velocity_eq_zero (h : IsCircularOrbit rs hrs R x s) (hl : l ∈ s) {a : Fin 4}
    {q : ℝ} (hq : ∀ l ∈ s, x l a = q) : deriv x l a = 0 := by
  have heq : (fun l => x l a) =ᶠ[𝓝 l] fun _ => q :=
    Filter.eventuallyEq_of_mem (h.isOpen.mem_nhds hl) hq
  exact (hasDerivAt_coordinate h.geodesic hl a).unique
    ((hasDerivAt_const l q).congr_of_eventuallyEq heq)

theorem deriv_radius (h : IsCircularOrbit rs hrs R x s) (hl : l ∈ s) : deriv x l 1 = 0 :=
  h.velocity_eq_zero hl h.radius

theorem deriv_polar (h : IsCircularOrbit rs hrs R x s) (hl : l ∈ s) : deriv x l 2 = 0 :=
  h.velocity_eq_zero hl h.equatorial

/-- The radial component of the geodesic equation on a circle:
`φ'² = r_s t'²/(2 R³)`. -/
theorem sq_deriv_angle (h : IsCircularOrbit rs hrs R x s) (hl : l ∈ s) :
    deriv x l 3 ^ 2 = rs / (2 * R ^ 3) * deriv x l 0 ^ 2 := by
  have hR := (h.radius_pos hl).ne'
  have hRr : R - rs ≠ 0 := (sub_pos.2 (h.lt_radius hl)).ne'
  have heq : (fun l => deriv x l 1) =ᶠ[𝓝 l] fun _ => (0 : ℝ) :=
    Filter.eventuallyEq_of_mem (h.isOpen.mem_nhds hl) fun t ht => h.deriv_radius ht
  have h0 := (hasDerivAt_velocity h.geodesic hl 1).unique
    ((hasDerivAt_const l (0 : ℝ)).congr_of_eventuallyEq heq)
  rw [geodesicTerm_schwarzschildMetric hrs (h.geodesic.mem_domain l hl), neg_eq_zero] at h0
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, h.radius l hl, h.equatorial l hl,
    h.deriv_radius hl, h.deriv_polar hl, Real.sin_pi_div_two] at h0
  refine mul_left_cancel₀ hRr ?_
  have e : (R - rs) * (rs / (2 * R ^ 3) * deriv x l 0 ^ 2)
      = rs * (R - rs) / (2 * R ^ 3) * deriv x l 0 ^ 2 := by ring
  rw [e]
  linear_combination -h0

/-- The normalization on a circle: `g_μν u^μ u^ν = (1 - 3 r_s/(2 R)) t'²`. -/
theorem metric_velocity (h : IsCircularOrbit rs hrs R x s) (hl : l ∈ s) :
    deriv x l ⬝ᵥ ((schwarzschildMetric rs hrs).toFun (x l) *ᵥ deriv x l)
      = (1 - 3 * rs / (2 * R)) * deriv x l 0 ^ 2 := by
  have hR := (h.radius_pos hl).ne'
  have hRr : R - rs ≠ 0 := (sub_pos.2 (h.lt_radius hl)).ne'
  rw [metric_schwarzschildMetric, h.radius l hl, h.equatorial l hl, h.deriv_radius hl,
    h.deriv_polar hl, Real.sin_pi_div_two, one_pow, one_mul, zero_pow two_ne_zero, zero_add,
    h.sq_deriv_angle hl]
  field_simp
  ring

/-- A body can only circle at `R > 3 r_s/2`. -/
theorem lt_radius_of_timelike (h : IsCircularOrbit rs hrs R x s) (hl : l ∈ s)
    (hu : deriv x l ⬝ᵥ ((schwarzschildMetric rs hrs).toFun (x l) *ᵥ deriv x l) = 1) :
    3 * rs / 2 < R := by
  have hR := h.radius_pos hl
  rw [h.metric_velocity hl] at hu
  have h1 : 0 < 1 - 3 * rs / (2 * R) := by
    by_contra hc
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (sq_nonneg (deriv x l 0))]
  rw [sub_pos, div_lt_one (by positivity)] at h1
  linarith

/-- The coordinate time runs on a timelike or nontrivial circular orbit. -/
theorem deriv_time_ne_zero (h : IsCircularOrbit rs hrs R x s) (hl : l ∈ s)
    (hu : deriv x l ≠ 0) : deriv x l 0 ≠ 0 := by
  intro h0
  have h3 : deriv x l 3 = 0 := by
    have := h.sq_deriv_angle hl
    rw [h0, zero_pow two_ne_zero, mul_zero] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  apply hu
  ext a
  fin_cases a
  exacts [h0, h.deriv_radius hl, h.deriv_polar hl, h3]

/-- **Kepler's third law**: the angular velocity in coordinate time, `dφ/dtime = c φ'/t'` because
`x⁰ = c · time`, satisfies `(dφ/dtime)² = c² r_s/(2 R³)`, as in Newtonian gravity with
`r_s = 2 G M/c²`. -/
theorem kepler (h : IsCircularOrbit rs hrs R x s) (hl : l ∈ s) (ht : deriv x l 0 ≠ 0) (c : ℝ) :
    (c * (deriv x l 3 / deriv x l 0)) ^ 2 = c ^ 2 * rs / (2 * R ^ 3) := by
  rw [mul_pow, div_pow, h.sq_deriv_angle hl, mul_div_assoc, mul_div_assoc,
    div_self (pow_ne_zero 2 ht), mul_one]

/-- The angular momentum of a circular orbit of a body: `L² = r_s R²/(2 R - 3 r_s)`. -/
theorem sq_angularMomentum (h : IsCircularOrbit rs hrs R x s) (hl : l ∈ s)
    (hu : deriv x l ⬝ᵥ ((schwarzschildMetric rs hrs).toFun (x l) *ᵥ deriv x l) = 1) :
    angularMomentum x l ^ 2 = rs * R ^ 2 / (2 * R - 3 * rs) := by
  have hR := (h.radius_pos hl).ne'
  have h3 := h.lt_radius_of_timelike hl hu
  have hd : 2 * R - 3 * rs ≠ 0 := by
    have : 0 < 2 * R - 3 * rs := by linarith
    exact this.ne'
  have ht : deriv x l 0 ^ 2 = 2 * R / (2 * R - 3 * rs) := by
    rw [h.metric_velocity hl] at hu
    rw [eq_div_iff hd]
    field_simp at hu
    linear_combination hu
  rw [angularMomentum, h.radius l hl, h.equatorial l hl, Real.sin_pi_div_two, one_pow, mul_one,
    mul_pow, h.sq_deriv_angle hl, ht]
  field_simp

end IsCircularOrbit

/-! ### Existence -/

/-- The worldline `t = T λ`, `r = R`, `θ = π/2`, `φ = Φ λ`. -/
noncomputable def circle (R T Φ : ℝ) (l : ℝ) : Fin 4 → ℝ := ![T * l, R, Real.pi / 2, Φ * l]

theorem hasDerivAt_circle (R T Φ l : ℝ) : HasDerivAt (circle R T Φ) ![T, 0, 0, Φ] l := by
  refine hasDerivAt_pi.2 fun a => ?_
  fin_cases a
  · simpa [circle] using (hasDerivAt_id l).const_mul T
  · exact hasDerivAt_const l R
  · exact hasDerivAt_const l (Real.pi / 2)
  · simpa [circle] using (hasDerivAt_id l).const_mul Φ

/-- The circle is a geodesic, defined for every `λ`, if `Φ² = r_s T²/(2 R³)`. -/
theorem isGeodesic_circle (hrs : 0 ≤ rs) (hR : rs < R) {T Φ : ℝ}
    (h : Φ ^ 2 = rs / (2 * R ^ 3) * T ^ 2) :
    IsGeodesic (schwarzschildMetric rs hrs) (circle R T Φ) := by
  rw [isGeodesic_iff_isGeodesicOn_univ]
  have hmem : ∀ l, circle R T Φ l ∈ schwarzschildDomain rs := fun l =>
    ⟨hR, div_pos Real.pi_pos two_pos, half_lt_self Real.pi_pos⟩
  have hd : deriv (circle R T Φ) = fun _ => ![T, 0, 0, Φ] :=
    funext fun l => (hasDerivAt_circle R T Φ l).deriv
  refine ⟨fun l _ => hmem l, fun l _ => (hasDerivAt_circle R T Φ l).differentiableAt,
    fun l _ => ?_⟩
  have h0 : geodesicTerm (schwarzschildMetric rs hrs) (circle R T Φ l) ![T, 0, 0, Φ] = 0 := by
    have hR0 : R ≠ 0 := (lt_of_le_of_lt hrs hR).ne'
    have h1 : circle R T Φ l 1 = R := by simp [circle]
    have h2 : circle R T Φ l 2 = Real.pi / 2 := by simp [circle]
    rw [geodesicTerm_schwarzschildMetric hrs (hmem l)]
    ext a
    fin_cases a <;> simp [h1, h2]
    rw [h]
    ring
  rw [hd, h0, neg_zero]
  exact hasDerivAt_const l _

private theorem isCircularOrbit_circle (hrs : 0 ≤ rs) (hR : rs < R) {T Φ : ℝ}
    (h : Φ ^ 2 = rs / (2 * R ^ 3) * T ^ 2) :
    IsCircularOrbit rs hrs R (circle R T Φ) univ :=
  ⟨isOpen_univ, (isGeodesic_circle hrs hR h).isGeodesicOn _, fun _ _ => rfl, fun _ _ => rfl⟩

/-- For `R > 3 r_s/2` there is a circular orbit of a body, defined for all proper times. -/
theorem exists_circular_timelike (hrs : 0 ≤ rs) (hR : 3 * rs / 2 < R) :
    ∃ x : ℝ → Fin 4 → ℝ, IsGeodesic (schwarzschildMetric rs hrs) x ∧
      IsCircularOrbit rs hrs R x univ ∧
      ∀ l, deriv x l ⬝ᵥ ((schwarzschildMetric rs hrs).toFun (x l) *ᵥ deriv x l) = 1 := by
  have hR0 : rs < R := by linarith
  have hRpos : 0 < R := lt_of_le_of_lt hrs hR0
  have hf : 0 < 1 - 3 * rs / (2 * R) := by
    rw [sub_pos, div_lt_one (by positivity)]
    linarith
  set T := Real.sqrt (1 - 3 * rs / (2 * R))⁻¹ with hT
  set Φ := Real.sqrt (rs / (2 * R ^ 3)) * T with hΦ
  have h : Φ ^ 2 = rs / (2 * R ^ 3) * T ^ 2 := by
    rw [hΦ, mul_pow, Real.sq_sqrt (div_nonneg hrs (by positivity))]
  have horb := isCircularOrbit_circle hrs hR0 h
  refine ⟨circle R T Φ, isGeodesic_circle hrs hR0 h, horb, fun l => ?_⟩
  have h0 : deriv (circle R T Φ) l 0 = T := by
    rw [(hasDerivAt_circle R T Φ l).deriv]
    rfl
  rw [horb.metric_velocity (mem_univ l), h0, hT, Real.sq_sqrt (inv_nonneg.2 hf.le),
    mul_inv_cancel₀ hf.ne']

/-- **Bodies can move on circles exactly at `r > 3 r_s/2`**: there is a timelike circular geodesic
of radius `R` if and only if `3 r_s/2 < R`. -/
theorem exists_circular_timelike_iff (hrs : 0 ≤ rs) :
    (∃ x s, IsCircularOrbit rs hrs R x s ∧ ∃ l ∈ s,
        deriv x l ⬝ᵥ ((schwarzschildMetric rs hrs).toFun (x l) *ᵥ deriv x l) = 1)
      ↔ 3 * rs / 2 < R := by
  refine ⟨fun ⟨x, s, h, l, hl, hu⟩ => h.lt_radius_of_timelike hl hu, fun hR => ?_⟩
  have hR0 : rs < R := by linarith
  obtain ⟨x, -, h, hu⟩ := exists_circular_timelike hrs hR
  exact ⟨x, univ, h, 0, mem_univ _, hu 0⟩

/-- **Light can move on a circle exactly at `r = 3 r_s/2`**, the photon sphere. -/
theorem exists_circular_null_iff (hpos : 0 < rs) :
    (∃ x s, IsCircularOrbit rs hpos.le R x s ∧ ∃ l ∈ s, deriv x l ≠ 0 ∧
        deriv x l ⬝ᵥ ((schwarzschildMetric rs hpos.le).toFun (x l) *ᵥ deriv x l) = 0)
      ↔ R = 3 * rs / 2 := by
  constructor
  · rintro ⟨x, s, h, l, hl, hu, hn⟩
    have hR := (h.radius_pos hl).ne'
    rw [h.metric_velocity hl] at hn
    have h1 := (mul_eq_zero.1 hn).resolve_right (pow_ne_zero 2 (h.deriv_time_ne_zero hl hu))
    rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq (mul_ne_zero two_ne_zero hR)] at h1
    linarith
  · intro hR
    have hR0 : rs < R := by linarith
    have hRpos : 0 < R := by linarith
    set Φ := Real.sqrt (rs / (2 * R ^ 3)) with hΦ
    have h : Φ ^ 2 = rs / (2 * R ^ 3) * 1 ^ 2 := by
      rw [hΦ, Real.sq_sqrt (div_nonneg hpos.le (by positivity)), one_pow, mul_one]
    have horb := isCircularOrbit_circle hpos.le hR0 h
    have h0 : deriv (circle R 1 Φ) 0 0 = 1 := by
      rw [(hasDerivAt_circle R 1 Φ 0).deriv]
      rfl
    refine ⟨circle R 1 Φ, univ, horb, 0, mem_univ _, fun hc => ?_, ?_⟩
    · rw [hc] at h0
      exact zero_ne_one h0
    · have : 1 - 3 * rs / (2 * R) = 0 := by
        rw [hR]
        field_simp
        ring
      rw [horb.metric_velocity (mem_univ _), this, zero_mul]

/-! ### Stability -/

/-- `V'(r) = η r_s/r² - 2 L²/r³ + 3 r_s L²/r⁴`. -/
theorem hasDerivAt_effectivePotential (rs η L : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (effectivePotential rs η L)
      (η * rs / r ^ 2 - 2 * L ^ 2 / r ^ 3 + 3 * rs * L ^ 2 / r ^ 4) r := by
  have h := (hasDerivAt_lapse rs hr).fun_mul
    (((hasDerivAt_const r (L ^ 2)).fun_div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr)).const_add η)
  refine h.congr_deriv ?_
  push_cast
  field_simp
  ring

/-- `V''(r) = -2 η r_s/r³ + 6 L²/r⁴ - 12 r_s L²/r⁵`. -/
theorem deriv_deriv_effectivePotential (rs η L : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (effectivePotential rs η L)) r
      = -2 * η * rs / r ^ 3 + 6 * L ^ 2 / r ^ 4 - 12 * rs * L ^ 2 / r ^ 5 := by
  have heq : deriv (effectivePotential rs η L)
      =ᶠ[𝓝 r] fun r => η * rs / r ^ 2 - 2 * L ^ 2 / r ^ 3 + 3 * rs * L ^ 2 / r ^ 4 :=
    Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hr) fun t ht =>
      (hasDerivAt_effectivePotential rs η L ht).deriv
  have hdiv : ∀ (q : ℝ) (n : ℕ), HasDerivAt (fun r : ℝ => q / r ^ n)
      ((0 * r ^ n - q * (n * r ^ (n - 1))) / (r ^ n) ^ 2) r := fun q n =>
    (hasDerivAt_const r q).fun_div (hasDerivAt_pow n r) (pow_ne_zero n hr)
  have h := ((hdiv (η * rs) 2).fun_sub (hdiv (2 * L ^ 2) 3)).fun_add (hdiv (3 * rs * L ^ 2) 4)
  rw [heq.deriv_eq, h.deriv]
  push_cast
  field_simp
  ring

/-- At a circular orbit, where `V' = 0`, `V'' = 2 L² (R - 3 r_s)/R⁵`. -/
theorem deriv_deriv_effectivePotential_of_deriv_eq_zero {L : ℝ} (hR : R ≠ 0)
    (h : deriv (effectivePotential rs 1 L) R = 0) :
    deriv (deriv (effectivePotential rs 1 L)) R = 2 * L ^ 2 * (R - 3 * rs) / R ^ 5 := by
  rw [(hasDerivAt_effectivePotential rs 1 L hR).deriv] at h
  have h' : rs * R ^ 2 = L ^ 2 * (2 * R - 3 * rs) := by
    field_simp at h
    linear_combination h
  rw [deriv_deriv_effectivePotential rs 1 L hR]
  field_simp
  linear_combination (-2 : ℝ) * h'

namespace IsCircularOrbit

/-- A circular orbit of a body sits at a stationary point of the effective potential, with
`V(R) = E²`. -/
theorem deriv_effectivePotential_eq_zero (h : IsCircularOrbit rs hrs R x s) (hl : l ∈ s)
    (hu : deriv x l ⬝ᵥ ((schwarzschildMetric rs hrs).toFun (x l) *ᵥ deriv x l) = 1) :
    deriv (effectivePotential rs 1 (angularMomentum x l)) R = 0 := by
  have hR := (h.radius_pos hl).ne'
  have h3 := h.lt_radius_of_timelike hl hu
  have hd : 2 * R - 3 * rs ≠ 0 := by
    have : 0 < 2 * R - 3 * rs := by linarith
    exact this.ne'
  rw [(hasDerivAt_effectivePotential rs 1 _ hR).deriv, h.sq_angularMomentum hl hu]
  have hd' : R * 2 - rs * 3 ≠ 0 := by rwa [mul_comm R, mul_comm rs]
  field_simp
  ring

/-- **Stability**: for a circular orbit of a body around a black hole with `r_s > 0`, the effective
potential has `V''(R) > 0` if and only if `R > 3 r_s`. -/
theorem secondDeriv_effectivePotential_pos_iff (h : IsCircularOrbit rs hrs R x s) (hpos : 0 < rs)
    (hl : l ∈ s)
    (hu : deriv x l ⬝ᵥ ((schwarzschildMetric rs hrs).toFun (x l) *ᵥ deriv x l) = 1) :
    0 < deriv (deriv (effectivePotential rs 1 (angularMomentum x l))) R ↔ 3 * rs < R := by
  have hR := h.radius_pos hl
  have h3 := h.lt_radius_of_timelike hl hu
  have hL : 0 < angularMomentum x l ^ 2 := by
    rw [h.sq_angularMomentum hl hu]
    exact div_pos (mul_pos hpos (pow_pos hR 2)) (by linarith)
  rw [deriv_deriv_effectivePotential_of_deriv_eq_zero hR.ne'
      (h.deriv_effectivePotential_eq_zero hl hu),
    div_pos_iff_of_pos_right (pow_pos hR 5), mul_pos_iff_of_pos_left (mul_pos two_pos hL), sub_pos]

/-- **The innermost stable circular orbit** `R = 3 r_s` is marginal: `V''(3 r_s) = 0`. -/
theorem secondDeriv_effectivePotential_isco (h : IsCircularOrbit rs hrs (3 * rs) x s)
    (hl : l ∈ s)
    (hu : deriv x l ⬝ᵥ ((schwarzschildMetric rs hrs).toFun (x l) *ᵥ deriv x l) = 1) :
    deriv (deriv (effectivePotential rs 1 (angularMomentum x l))) (3 * rs) = 0 := by
  rw [deriv_deriv_effectivePotential_of_deriv_eq_zero (h.radius_pos hl).ne'
    (h.deriv_effectivePotential_eq_zero hl hu), sub_self, mul_zero, zero_div]

end IsCircularOrbit

/-- **Stable circular orbits of bodies exist exactly for `r > 3 r_s`.** -/
theorem exists_stable_circular_iff (hpos : 0 < rs) :
    (∃ x s, IsCircularOrbit rs hpos.le R x s ∧ ∃ l ∈ s,
        deriv x l ⬝ᵥ ((schwarzschildMetric rs hpos.le).toFun (x l) *ᵥ deriv x l) = 1 ∧
        0 < deriv (deriv (effectivePotential rs 1 (angularMomentum x l))) R)
      ↔ 3 * rs < R := by
  constructor
  · rintro ⟨x, s, h, l, hl, hu, hV⟩
    exact (h.secondDeriv_effectivePotential_pos_iff hpos hl hu).1 hV
  · intro hR
    obtain ⟨x, -, h, hu⟩ := exists_circular_timelike hpos.le (R := R) (by linarith)
    exact ⟨x, univ, h, 0, mem_univ _, hu 0,
      (h.secondDeriv_effectivePotential_pos_iff hpos (mem_univ _) (hu 0)).2 hR⟩

end PhysicsMath.Relativity.BlackHoles
