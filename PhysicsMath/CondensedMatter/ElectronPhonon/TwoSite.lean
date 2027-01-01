module

public import PhysicsMath.CondensedMatter.ElectronPhonon.SmallPolaron

/-!
# Self-trapping on two sites, in the approximation of product states

Two sites with one mode each, the hopping `t > 0` and `Δ = g²/ω`. The energy of a product of an
electron state `u` with the best coherent state of the vibrations is

`F(u) = -2t u₁ u₂ - Δ (u₁⁴ + u₂⁴)`, `u₁² + u₂² = 1`.

Its minimum is `-t - Δ/2` for `t ≥ Δ`, at `u₁² = u₂²`, and `-Δ - t²/(2Δ)` for `t < Δ`, at states
with `2u₁u₂ = t/Δ`, for which `u₁² ≠ u₂²`: the electron is trapped on one of the sites.

This is a statement about an approximation (product states). The exact ground state of the finite
model has no broken symmetry.

## Physical input
The model of Holstein on two sites (`SmallPolaron.lean`). No new postulate.

## Main definitions
- `twoSiteFunctional t Δ u`

## Main results
- `smallPolaronEnergy_twoSite`: `F` is the energy of a product state
- `isLeast_twoSiteFunctional_of_le`, `eq_min_iff_of_le`: **no trapping for `t ≥ Δ`**
- `isLeast_twoSiteFunctional_of_lt`, `eq_min_iff_of_lt`, `sq_ne_sq_of_min`: **self-trapping for
  `t < Δ`**

## References
- T. Holstein, *Studies of polaron motion: Part I. The molecular-crystal model*, Ann. Phys. 8, 325
  (1959)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.ElectronPhonon

/-- The energy `-2t u₁u₂ - Δ (u₁⁴ + u₂⁴)` of the product states of the two-site model. -/
def twoSiteFunctional (t Δ : ℝ) (u : ℝ × ℝ) : ℝ := -2 * t * (u.1 * u.2) - Δ * (u.1 ^ 4 + u.2 ^ 4)

/-- The amplitudes on the two sites that are normalized. -/
def twoSiteStates : Set (ℝ × ℝ) := {u | u.1 ^ 2 + u.2 ^ 2 = 1}

/-- **The functional is the energy of a product state** of the model with one mode on each of two
sites and the hopping `t`. -/
theorem smallPolaronEnergy_twoSite (t g : ℝ) {ω : ℝ} (hω : ω ≠ 0) {u : ℝ × ℝ}
    (hu : u ∈ twoSiteStates) :
    smallPolaronEnergy (numberModes (Fin 2)) (fun _ => ω) (fun x y => if x = y then 0 else t)
        (oneModeCoupling g)
        (productState (fun _ => ω) (oneModeCoupling g) ![u.1, u.2])
      = twoSiteFunctional t (g ^ 2 / ω) u := by
  have h' : u.1 ^ 2 + u.2 ^ 2 = 1 := hu
  have h : ∑ x, ![u.1, u.2] x ^ 2 = 1 := by
    simpa [Fin.sum_univ_two] using h'
  rw [product_oneModePerSite hω g h, twoSiteFunctional]
  simp [Fin.sum_univ_two]
  ring

/-- In terms of `s = 2u₁u₂` the functional is `-ts - Δ + Δ s²/2`. -/
private theorem twoSiteFunctional_eq (t Δ : ℝ) {u : ℝ × ℝ} (hu : u ∈ twoSiteStates) :
    twoSiteFunctional t Δ u
      = -t * (2 * u.1 * u.2) - Δ + Δ * (2 * u.1 * u.2) ^ 2 / 2 := by
  have h : u.1 ^ 2 + u.2 ^ 2 = 1 := hu
  rw [twoSiteFunctional]
  linear_combination (-Δ * (u.1 ^ 2 + u.2 ^ 2 + 1)) * h

private theorem two_mul_le_one {u : ℝ × ℝ} (hu : u ∈ twoSiteStates) : 2 * u.1 * u.2 ≤ 1 := by
  have h : u.1 ^ 2 + u.2 ^ 2 = 1 := hu
  exact h ▸ two_mul_le_add_sq u.1 u.2

/-- Some normalized state has any value `s ∈ [-1, 1]` of `2u₁u₂`. -/
private theorem exists_state {s : ℝ} (hs : |s| ≤ 1) :
    ∃ u ∈ twoSiteStates, 2 * u.1 * u.2 = s := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  have ha : (0 : ℝ) ≤ (1 + s) / 2 := by linarith
  have hb : (0 : ℝ) ≤ (1 - s) / 2 := by linarith
  set a := √((1 + s) / 2) with ha'
  set b := √((1 - s) / 2) with hb'
  have ea : a ^ 2 = (1 + s) / 2 := Real.sq_sqrt ha
  have eb : b ^ 2 = (1 - s) / 2 := Real.sq_sqrt hb
  have hr : (√2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt zero_le_two, one_div]
  refine ⟨((a + b) * (√2)⁻¹, (a - b) * (√2)⁻¹), ?_, ?_⟩
  · change ((a + b) * (√2)⁻¹) ^ 2 + ((a - b) * (√2)⁻¹) ^ 2 = 1
    rw [mul_pow, mul_pow, hr]
    linear_combination ea + eb
  · have e : 2 * ((a + b) * (√2)⁻¹) * ((a - b) * (√2)⁻¹)
        = 2 * (a ^ 2 - b ^ 2) * (√2)⁻¹ ^ 2 := by ring
    change 2 * ((a + b) * (√2)⁻¹) * ((a - b) * (√2)⁻¹) = s
    rw [e, hr, ea, eb]
    ring

variable {t Δ : ℝ}

/-- The factor of the excess over the minimum for `t ≥ Δ` is positive. -/
private theorem sub_mul_pos (ht : 0 < t) (h : Δ ≤ t) {s : ℝ} (h1 : -1 ≤ s) (h2 : s < 1) :
    0 < t - Δ * (1 + s) / 2 := by
  rcases le_or_gt Δ 0 with hΔ | hΔ
  · have := mul_nonpos_of_nonpos_of_nonneg hΔ (show 0 ≤ 1 + s by linarith)
    linarith
  · have := mul_lt_mul_of_pos_left h2 hΔ
    linarith

/-- For `t ≥ Δ` the minimum is reached exactly at `2u₁u₂ = 1`. -/
theorem eq_min_iff_of_le (ht : 0 < t) (h : Δ ≤ t) {u : ℝ × ℝ} (hu : u ∈ twoSiteStates) :
    twoSiteFunctional t Δ u = -t - Δ / 2 ↔ 2 * u.1 * u.2 = 1 := by
  have h1 := two_mul_le_one hu
  have h0 : -1 ≤ 2 * u.1 * u.2 := by
    have h2 : u.1 ^ 2 + u.2 ^ 2 = 1 := hu
    nlinarith [sq_nonneg (u.1 + u.2)]
  rw [twoSiteFunctional_eq t Δ hu]
  set s := 2 * u.1 * u.2 with hs
  have e : -t * s - Δ + Δ * s ^ 2 / 2 - (-t - Δ / 2)
      = (1 - s) * (t - Δ * (1 + s) / 2) := by ring
  constructor
  · intro h2
    by_contra hne
    have h3 : s < 1 := lt_of_le_of_ne h1 hne
    have := mul_pos (sub_pos.2 h3) (sub_mul_pos ht h h0 h3)
    linarith
  · intro h2
    rw [h2] at e ⊢
    linarith

/-- **No trapping for `t ≥ Δ`**: the minimum is `-t - Δ/2`. -/
theorem isLeast_twoSiteFunctional_of_le (ht : 0 < t) (h : Δ ≤ t) :
    IsLeast (twoSiteFunctional t Δ '' twoSiteStates) (-t - Δ / 2) := by
  constructor
  · obtain ⟨u, hu, hs⟩ := exists_state (s := 1) (by simp)
    exact ⟨u, hu, (eq_min_iff_of_le ht h hu).2 hs⟩
  · rintro _ ⟨u, hu, rfl⟩
    rcases (two_mul_le_one hu).lt_or_eq with h1 | h1
    · have h0 : -1 ≤ 2 * u.1 * u.2 := by
        have h2 : u.1 ^ 2 + u.2 ^ 2 = 1 := hu
        nlinarith [sq_nonneg (u.1 + u.2)]
      rw [twoSiteFunctional_eq t Δ hu]
      set s := 2 * u.1 * u.2
      have e : -t * s - Δ + Δ * s ^ 2 / 2 - (-t - Δ / 2)
          = (1 - s) * (t - Δ * (1 + s) / 2) := by ring
      have := mul_pos (sub_pos.2 h1) (sub_mul_pos ht h h0 h1)
      linarith
    · exact ((eq_min_iff_of_le ht h hu).2 h1).ge

/-- In the case `t ≥ Δ` the minimizers have the same weight on both sites. -/
theorem sq_eq_sq_of_min (ht : 0 < t) (h : Δ ≤ t) {u : ℝ × ℝ}
    (hu : u ∈ twoSiteStates) (hm : twoSiteFunctional t Δ u = -t - Δ / 2) : u.1 ^ 2 = u.2 ^ 2 := by
  have h1 := (eq_min_iff_of_le ht h hu).1 hm
  have h2 : u.1 ^ 2 + u.2 ^ 2 = 1 := hu
  have h3 : (u.1 - u.2) ^ 2 = 0 := by linear_combination h2 - h1
  rw [sq_eq_zero_iff, sub_eq_zero] at h3
  rw [h3]

/-- For `t < Δ` the minimum is reached exactly at `2u₁u₂ = t/Δ`. -/
theorem eq_min_iff_of_lt (hΔ : Δ ≠ 0) {u : ℝ × ℝ} (hu : u ∈ twoSiteStates) :
    twoSiteFunctional t Δ u = -Δ - t ^ 2 / (2 * Δ) ↔ 2 * u.1 * u.2 = t / Δ := by
  rw [twoSiteFunctional_eq t Δ hu]
  set s := 2 * u.1 * u.2
  have e : -t * s - Δ + Δ * s ^ 2 / 2 - (-Δ - t ^ 2 / (2 * Δ)) = Δ / 2 * (s - t / Δ) ^ 2 := by
    field_simp
    ring
  rw [← sub_eq_zero, e, mul_eq_zero, or_iff_right (div_ne_zero hΔ two_ne_zero), sq_eq_zero_iff,
    sub_eq_zero]

/-- **Self-trapping for `|t| < Δ`**: the minimum is `-Δ - t²/(2Δ)`. -/
theorem isLeast_twoSiteFunctional_of_lt (h : |t| < Δ) :
    IsLeast (twoSiteFunctional t Δ '' twoSiteStates) (-Δ - t ^ 2 / (2 * Δ)) := by
  have hΔ : 0 < Δ := (abs_nonneg t).trans_lt h
  constructor
  · obtain ⟨u, hu, hs⟩ := exists_state (s := t / Δ) (by
      rw [abs_div, abs_of_pos hΔ, div_le_one hΔ]
      exact h.le)
    exact ⟨u, hu, (eq_min_iff_of_lt hΔ.ne' hu).2 hs⟩
  · rintro _ ⟨u, hu, rfl⟩
    rw [twoSiteFunctional_eq t Δ hu]
    set s := 2 * u.1 * u.2
    have e : -t * s - Δ + Δ * s ^ 2 / 2 - (-Δ - t ^ 2 / (2 * Δ)) = Δ / 2 * (s - t / Δ) ^ 2 := by
      have := hΔ.ne'
      field_simp
      ring
    have h2 := mul_nonneg (half_pos hΔ).le (sq_nonneg (s - t / Δ))
    linarith

/-- **The minimizers for `|t| < Δ` are not symmetric**: the weights of the two sites differ. -/
theorem sq_ne_sq_of_min (h : |t| < Δ) {u : ℝ × ℝ} (hu : u ∈ twoSiteStates)
    (hm : twoSiteFunctional t Δ u = -Δ - t ^ 2 / (2 * Δ)) : u.1 ^ 2 ≠ u.2 ^ 2 := by
  have hΔ : 0 < Δ := (abs_nonneg t).trans_lt h
  have h1 := (eq_min_iff_of_lt hΔ.ne' hu).1 hm
  have h2 : u.1 ^ 2 + u.2 ^ 2 = 1 := hu
  intro he
  have h3 : (2 * u.1 * u.2) ^ 2 = 1 := by
    have e1 : u.1 ^ 2 = 1 / 2 := by linarith
    have e2 : u.2 ^ 2 = 1 / 2 := by linarith
    rw [mul_pow, mul_pow, e1, e2]
    ring
  rw [h1] at h3
  have h4 : |t / Δ| < 1 := by
    rw [abs_div, abs_of_pos hΔ]
    exact (div_lt_one hΔ).2 h
  exact ((sq_lt_one_iff_abs_lt_one _).2 h4).ne h3

end PhysicsMath.CondensedMatter.ElectronPhonon
