module

public import PhysicsMath.Relativity.ClassicalTests.LightRay

/-!
# Every ray that stays outside the photon sphere is the ray with a closest approach

A light ray whose impact parameter `b = |L/E|` is that of the closest approach `r₀ > 3 r_s/2` and
that passes a radius `r > 3 r_s/2` is a copy of the ray of `LightRay.lean`: shifted in time and
angle, possibly reflected, with the parameter `λ ↦ E λ + c`.

## Physical assumptions
- Light moves on null geodesics (`General/Postulates.lean`).

## Main results
- `lapse_div_sq_lt`: `(1 - r_s/r)/r²` decreases for `r ≥ 3 r_s/2`
- `IsEquatorialGeodesic.energy_ne_zero`
- `IsEquatorialGeodesic.exists_eqOn_lightRay`

## References
- R. M. Wald, *General Relativity*, §6.3
-/

@[expose] public section

open Real Set Filter
open PhysicsMath.Relativity.General PhysicsMath.Relativity.BlackHoles
open scoped Topology

namespace PhysicsMath.Relativity.ClassicalTests

variable {rs r₀ l₀ l₁ : ℝ} {hrs : 0 ≤ rs} {x y : ℝ → Fin 4 → ℝ} {τ : ℝ → ℝ} {s : Set ℝ}

/-- `(1 - r_s/r)/r²`, the height of the effective potential of light, decreases strictly for
`r ≥ 3 r_s/2`. -/
theorem lapse_div_sq_lt {a c : ℝ} (ha0 : 0 < a) (ha : 3 * rs / 2 ≤ a)
    (hac : a < c) : (1 - rs / c) / c ^ 2 < (1 - rs / a) / a ^ 2 := by
  have hc0 : 0 < c := ha0.trans hac
  have e : (1 - rs / a) / a ^ 2 - (1 - rs / c) / c ^ 2
      = (c - a) * (a * c * (c + a) - rs * (c ^ 2 + a * c + a ^ 2)) / (a ^ 3 * c ^ 3) := by
    field_simp
    ring
  have h1 : 0 < a * c * (c + a) - rs * (c ^ 2 + a * c + a ^ 2) := by
    have h2 : rs * (c ^ 2 + a * c + a ^ 2) ≤ 2 * a / 3 * (c ^ 2 + a * c + a ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h3 : 0 < a * ((c - a) * (c + 2 * a)) :=
      mul_pos ha0 (mul_pos (sub_pos.2 hac) (by linarith))
    nlinarith
  have : 0 < (1 - rs / a) / a ^ 2 - (1 - rs / c) / c ^ 2 := by
    rw [e]
    exact div_pos (mul_pos (sub_pos.2 hac) h1) (by positivity)
  linarith

namespace IsEquatorialGeodesic

variable (h : IsEquatorialGeodesic rs hrs 0 x s)
include h

/-- The radial equation of light, `r'² = E² - L² (1 - r_s/r)/r²`. -/
theorem radial_light {l : ℝ} (hl : l ∈ s) (h₀ : l₀ ∈ s) :
    deriv x l 1 ^ 2 = energy rs x l₀ ^ 2
      - angularMomentum x l₀ ^ 2 * ((1 - rs / x l 1) / x l 1 ^ 2) := by
  have hr := h.radial hl h₀
  simp only [effectivePotential, zero_add] at hr
  rw [← hr]
  ring

/-- A light ray that moves in angle or in radius has `E ≠ 0`. -/
theorem energy_ne_zero (h₀ : l₀ ∈ s)
    (hne : angularMomentum x l₀ ≠ 0 ∨ ∃ l ∈ s, deriv x l 1 ≠ 0) : energy rs x l₀ ≠ 0 := by
  intro hE
  have key : ∀ l ∈ s, deriv x l 1 = 0 ∧ angularMomentum x l₀ = 0 := fun l hl => by
    have h1 := h.radial_light hl h₀
    rw [hE] at h1
    have h2 : 0 < (1 - rs / x l 1) / x l 1 ^ 2 :=
      div_pos (h.lapse_pos hl) (pow_pos (h.radius_pos hl) 2)
    have h3 : 0 ≤ angularMomentum x l₀ ^ 2 * ((1 - rs / x l 1) / x l 1 ^ 2) :=
      mul_nonneg (sq_nonneg _) h2.le
    have h4 := sq_nonneg (deriv x l 1)
    have h5 : deriv x l 1 ^ 2 = 0 := le_antisymm (by linarith) h4
    have h6 : angularMomentum x l₀ ^ 2 * ((1 - rs / x l 1) / x l 1 ^ 2) = 0 := by linarith
    exact ⟨pow_eq_zero_iff two_ne_zero |>.1 h5,
      pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h6).resolve_right h2.ne')⟩
  rcases hne with hL | ⟨l, hl, hr⟩
  · exact hL (key l₀ h₀).2
  · exact hr (key l hl).1

/-- **A ray with the impact parameter of the closest approach `r₀` that passes a radius
`r > 3 r_s/2` is a copy of the ray with this closest approach.** -/
theorem exists_eqOn_lightRay (hy : IsLightRay rs hrs r₀ y τ) (h₀ : 3 * rs / 2 < r₀) (h₁ : l₁ ∈ s)
    (hR : 3 * rs / 2 < x l₁ 1) (hE : energy rs x l₁ ≠ 0)
    (hb : |angularMomentum x l₁| = impactParameter rs r₀ * |energy rs x l₁|) :
    ∃ c t₀ σ φ₀ : ℝ, σ ^ 2 = 1
      ∧ EqOn x (copyCurve y (energy rs x l₁) c t₀ σ φ₀) s := by
  obtain ⟨hr₀, hx0, hx'⟩ := closestApproach_bounds hrs h₀
  set E := energy rs x l₁ with hEdef
  set L := angularMomentum x l₁ with hLdef
  set R := x l₁ 1 with hRdef
  set b := impactParameter rs r₀ with hbdef
  have hb0 : 0 < b := impactParameter_pos hrs h₀
  have hR0 : 0 < R := h.radius_pos h₁
  have hbL : L ^ 2 = b ^ 2 * E ^ 2 := by
    rw [← sq_abs L, hb, mul_pow, sq_abs]
  have hf0 : 0 < 1 - rs / r₀ := by linarith
  have hbf : b ^ 2 * ((1 - rs / r₀) / r₀ ^ 2) = 1 := by
    rw [hbdef, impactParameter, div_pow, sq_sqrt hf0.le]
    have h1 := hr₀.ne'
    have h2 := hf0.ne'
    field_simp
    exact div_self (by linarith : (0 : ℝ) < r₀ - rs).ne'
  have hrad : deriv x l₁ 1 ^ 2 = E ^ 2 * (1 - b ^ 2 * ((1 - rs / R) / R ^ 2)) := by
    rw [h.radial_light h₁ h₁, ← hEdef, ← hLdef, ← hRdef, hbL]
    ring
  -- the ray does not come closer than `r₀`
  have hr₀R : r₀ ≤ R := by
    by_contra hc
    have h1 := lapse_div_sq_lt hR0 hR.le (not_le.1 hc)
    have h2 := mul_lt_mul_of_pos_left h1 (pow_pos hb0 2)
    rw [hbf] at h2
    have h3 : E ^ 2 * (1 - b ^ 2 * ((1 - rs / R) / R ^ 2)) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (by linarith)
    exact absurd (sq_nonneg (deriv x l₁ 1)) (not_le.2 (hrad ▸ h3))
  -- the point of the model with the same radius and radial velocity
  have hq : r₀ / R ≤ 1 := (div_le_one hR0).2 hr₀R
  have hq0 : 0 < r₀ / R := div_pos hr₀ hR0
  have hacos : arccos (r₀ / R) < π / 2 := arccos_lt_pi_div_two.2 hq0
  have hacos0 : 0 ≤ arccos (r₀ / R) := arccos_nonneg _
  obtain ⟨t, htI, hcos, hsin⟩ : ∃ t ∈ Ioo (-(π / 2)) (π / 2), cos t = r₀ / R
      ∧ 0 ≤ sin t * (deriv x l₁ 1 / E) := by
    have hπ : (0 : ℝ) < π := pi_pos
    have hs : 0 ≤ sin (arccos (r₀ / R)) :=
      sin_nonneg_of_nonneg_of_le_pi hacos0 (by linarith)
    have hc : cos (arccos (r₀ / R)) = r₀ / R := cos_arccos (by linarith) hq
    rcases le_total 0 (deriv x l₁ 1 / E) with hp | hp
    · exact ⟨_, ⟨by linarith, hacos⟩, hc, mul_nonneg hs hp⟩
    · refine ⟨-arccos (r₀ / R), ⟨by linarith, by linarith⟩, by rw [cos_neg, hc], ?_⟩
      rw [sin_neg]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 hs) hp
  obtain ⟨m, hm⟩ := hy.surj t htI
  have hym : y m 1 = R := by
    rw [hy.radius, hm, hcos, div_div_cancel₀ hr₀.ne']
  have hyrad := hy.geodesic.radial_light (mem_univ m) (mem_univ m)
  rw [hy.energy, hy.angularMomentum, hym, one_pow, ← hbdef] at hyrad
  have hp : deriv x l₁ 1 = E * deriv y m 1 := by
    have h1 : deriv y m 1 ^ 2 = (deriv x l₁ 1 / E) ^ 2 := by
      rw [hyrad, div_pow, hrad]
      field_simp
    have h2 : 0 ≤ deriv y m 1 * (deriv x l₁ 1 / E) := by
      rw [hy.radialVelocity, hm, ← hbdef]
      have e : b * sin t * √(lightLapse (rs / r₀) (cos t)) / r₀ * (deriv x l₁ 1 / E)
          = b * √(lightLapse (rs / r₀) (cos t)) / r₀ * (sin t * (deriv x l₁ 1 / E)) := by
        ring
      rw [e]
      exact mul_nonneg (div_nonneg (mul_nonneg hb0.le (sqrt_nonneg _)) hr₀.le) hsin
    have h3 : deriv y m 1 = deriv x l₁ 1 / E := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h3 | h3
      · exact h3
      · rw [h3, neg_mul, neg_nonneg] at h2
        have h4 : deriv x l₁ 1 / E = 0 :=
          mul_self_eq_zero.1 (le_antisymm h2 (mul_self_nonneg _))
        rw [h3, h4, neg_zero]
    rw [h3, mul_div_cancel₀ _ hE]
  have hσ : (L / (E * b)) ^ 2 = 1 := by
    rw [div_pow, hbL, mul_pow, mul_comm (E ^ 2),
      div_self (mul_ne_zero (pow_ne_zero 2 hb0.ne') (pow_ne_zero 2 hE))]
  have hcopy := h.eqOn_copy hy.geodesic (k := E) (σ := L / (E * b)) (m := m) hE hσ h₁
    (mem_univ m) hym.symm hp (by rw [hy.energy, mul_one])
    (by
      rw [hy.angularMomentum, ← hbdef, ← hLdef]
      have := hb0.ne'
      field_simp)
  rw [preimage_univ, inter_univ] at hcopy
  exact ⟨_, _, _, _, hσ, hcopy⟩

end IsEquatorialGeodesic

end PhysicsMath.Relativity.ClassicalTests
