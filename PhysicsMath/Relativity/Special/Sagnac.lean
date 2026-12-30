module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PhysicsMath.Relativity.Special.ProperTime

/-!
# The effect of Sagnac

Light is guided around a ring of the radius `R` that turns with the angular velocity `Ω`,
`|Ω R| < c`, and is sent from a point of the ring in both directions. The signal that goes with the
rotation returns to this point after `2πR/(c - ΩR)`, the other after `2πR/(c + ΩR)`. The
difference is `4πR²Ω/(c² - Ω²R²)`, and the clock on the ring shows this times
`√(1 - Ω²R²/c²)`.

## Physical assumptions
- The description of events in an inertial frame (`Postulates.lean`).

## Inputs
Light guided along the ring moves with the speed `c` along the circle, so that its worldline is null
(mirrors or a fibre; not derived). An ideal clock on an accelerated worldline shows the integral of
`√(dx · dx)/c` (the clock hypothesis).

## Main definitions
- `ringEvent c R ω t`: the event at the angle `ω t` of the ring at the time `t`
- `clockTime c x t₁ t₂`

## Main results
- `minkowski_deriv_ringEvent`: the worldlines of light are null
- `isLeast_return`: the first time at which the light meets the point of the ring again
- `sagnac_difference`, `sagnac_clockTime`

## References
- E. J. Post, *Sagnac Effect*, Rev. Mod. Phys. 39, 475 (1967)
-/

@[expose] public section

open Real Set intervalIntegral

namespace PhysicsMath.Relativity.Special

open PhysicsMath.SpaceTime.Minkowski

variable {c R Ω ω t : ℝ}

/-- The event `(ct, R cos ωt, R sin ωt, 0)`: the worldline of something that goes around the circle
of the radius `R` with the angular velocity `ω`. -/
noncomputable def ringEvent (c R ω t : ℝ) : FourVector :=
  ![c * t, R * cos (ω * t), R * sin (ω * t), 0]

theorem hasDerivAt_ringEvent (c R ω t : ℝ) :
    HasDerivAt (ringEvent c R ω) ![c, -(R * ω * sin (ω * t)), R * ω * cos (ω * t), 0] t := by
  refine hasDerivAt_pi.2 fun μ => ?_
  have h : HasDerivAt (fun t => ω * t) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  fin_cases μ
  · simpa [ringEvent] using (hasDerivAt_id t).const_mul c
  · refine (h.cos.const_mul R).congr_deriv ?_
    simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  · refine (h.sin.const_mul R).congr_deriv ?_
    simp only [Fin.reduceFinMk, Matrix.cons_val]
    ring
  · exact hasDerivAt_const t (0 : ℝ)

/-- `u · u = c² - R²ω²` for the velocity `u` of the motion around the circle. -/
theorem minkowski_deriv_ringEvent (c R ω t : ℝ) :
    minkowski (deriv (ringEvent c R ω) t) (deriv (ringEvent c R ω) t) = c ^ 2 - (R * ω) ^ 2 := by
  rw [(hasDerivAt_ringEvent c R ω t).deriv, minkowski_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination -(R * ω) ^ 2 * sin_sq_add_cos_sq (ω * t)

/-- The worldline of light that goes around the ring, `ω = ±c/R`, is null. -/
theorem minkowski_deriv_lightRing (hR : R ≠ 0) {σ : ℝ} (hσ : σ ^ 2 = 1) (t : ℝ) :
    minkowski (deriv (ringEvent c R (σ * c / R)) t) (deriv (ringEvent c R (σ * c / R)) t)
      = 0 := by
  have e : R * (σ * c / R) = σ * c := mul_div_cancel₀ _ hR
  rw [minkowski_deriv_ringEvent, e, mul_pow, hσ, one_mul, sub_self]

/-- Two motions around the ring meet at the time `t` exactly if the angles differ by a multiple of
`2π`. -/
theorem ringEvent_eq_iff (hR : R ≠ 0) (c ω₁ ω₂ t : ℝ) :
    ringEvent c R ω₁ t = ringEvent c R ω₂ t ↔ ∃ k : ℤ, (ω₁ - ω₂) * t = 2 * π * k := by
  have e : (ω₁ - ω₂) * t = ω₁ * t - ω₂ * t := sub_mul _ _ _
  rw [e, ← Angle.angle_eq_iff_two_pi_dvd_sub]
  constructor
  · intro h
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [ringEvent, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val] at h1 h2
    exact Angle.cos_sin_inj (mul_left_cancel₀ hR h1) (mul_left_cancel₀ hR h2)
  · intro h
    have h1 := congrArg Angle.cos h
    have h2 := congrArg Angle.sin h
    rw [Angle.cos_coe, Angle.cos_coe] at h1
    rw [Angle.sin_coe, Angle.sin_coe] at h2
    rw [ringEvent, ringEvent, h1, h2]

/-- **The return of the light**: the light sent at `t = 0` in the direction `σ = ±1` meets the
point of the ring from which it was sent for the first time at `t = 2πR/(c - σΩR)`. -/
theorem isLeast_return (hR : 0 < R) (hΩ : |Ω * R| < c) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    IsLeast {t | 0 < t ∧ ringEvent c R (σ * c / R) t = ringEvent c R Ω t}
      (2 * π * R / (c - σ * Ω * R)) := by
  have h1 := abs_lt.1 hΩ
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hd : 0 < c - σ * Ω * R := by
    rcases hσ with rfl | rfl <;> linarith [h1.1, h1.2]
  -- the angle between light and ring grows with the velocity `(c - σΩR)/R`
  have hrel : ∀ t, (σ * c / R - Ω) * t = σ * ((c - σ * Ω * R) / R * t) := fun t => by
    have e : σ * c / R - Ω = σ * ((c - σ * Ω * R) / R) := by
      have := hR.ne'
      field_simp
      linear_combination Ω * R * hσ2
    rw [e, mul_assoc]
  have hT : (c - σ * Ω * R) / R * (2 * π * R / (c - σ * Ω * R)) = 2 * π := by
    have := hR.ne'
    have := hd.ne'
    field_simp
  refine ⟨⟨div_pos (by positivity) hd, (ringEvent_eq_iff hR.ne' _ _ _ _).2 ?_⟩, ?_⟩
  · rcases hσ with h | h
    · exact ⟨1, by rw [hrel, hT, h, Int.cast_one, one_mul, mul_one]⟩
    · exact ⟨-1, by rw [hrel, hT, h]; push_cast; ring⟩
  · rintro t ⟨ht, heq⟩
    obtain ⟨k, hk⟩ := (ringEvent_eq_iff hR.ne' _ _ _ _).1 heq
    rw [hrel] at hk
    set a := (c - σ * Ω * R) / R * t with ha
    have ha0 : 0 < a := mul_pos (div_pos hd hR) ht
    have hak : a = 2 * π * (σ * k) := by linear_combination σ * hk - a * hσ2
    have hk1 : (1 : ℝ) ≤ σ * k := by
      have h0 : 0 < σ * k := pos_of_mul_pos_right (hak ▸ ha0) (by positivity)
      rcases hσ with h | h
      · rw [h, one_mul] at h0 ⊢
        have : (0 : ℤ) < k := by exact_mod_cast h0
        exact_mod_cast this
      · rw [h, neg_one_mul] at h0 ⊢
        have : (0 : ℤ) < -k := by exact_mod_cast h0
        exact_mod_cast this
    have h2 : 2 * π ≤ a := by
      rw [hak]
      exact le_mul_of_one_le_right (by positivity) hk1
    rw [div_le_iff₀ hd]
    have h3 := mul_le_mul_of_nonneg_right h2 hR.le
    have e : a * R = t * (c - σ * Ω * R) := by
      rw [ha]
      have := hR.ne'
      field_simp
    exact e ▸ h3

/-- **The difference of the times of return** is `4πR²Ω/(c² - Ω²R²)`. -/
theorem sagnac_difference (hΩ : |Ω * R| < c) :
    2 * π * R / (c - Ω * R) - 2 * π * R / (c + Ω * R)
      = 4 * π * R ^ 2 * Ω / (c ^ 2 - (Ω * R) ^ 2) := by
  have h1 := abs_lt.1 hΩ
  have h2 : c - Ω * R ≠ 0 := (sub_pos.2 h1.2).ne'
  have h3 : c + Ω * R ≠ 0 := (show 0 < c + Ω * R by linarith [h1.1]).ne'
  have e : c ^ 2 - (Ω * R) ^ 2 = (c - Ω * R) * (c + Ω * R) := by ring
  rw [div_sub_div _ _ h2 h3, e]
  ring

/-- The time that an ideal clock on the worldline `x` shows between the times `t₁` and `t₂` (the
clock hypothesis). -/
noncomputable def clockTime (c : ℝ) (x : ℝ → FourVector) (t₁ t₂ : ℝ) : ℝ :=
  ∫ t in t₁..t₂, √(minkowski (deriv x t) (deriv x t)) / c

/-- A clock on the ring shows `√(1 - Ω²R²/c²)` times the time of the inertial frame. -/
theorem clockTime_ringEvent (hc : 0 < c) (R Ω t₁ t₂ : ℝ) :
    clockTime c (ringEvent c R Ω) t₁ t₂ = (t₂ - t₁) * √(1 - (Ω * R) ^ 2 / c ^ 2) := by
  have h : √(c ^ 2 - (R * Ω) ^ 2) / c = √(1 - (Ω * R) ^ 2 / c ^ 2) := by
    have e : 1 - (Ω * R) ^ 2 / c ^ 2 = (c ^ 2 - (R * Ω) ^ 2) / c ^ 2 := by
      rw [mul_comm Ω]
      have := hc.ne'
      field_simp
    rw [e, sqrt_div' _ (sq_nonneg c), sqrt_sq hc.le]
  simp only [clockTime, minkowski_deriv_ringEvent, h]
  rw [integral_const, smul_eq_mul]

/-- **The Sagnac effect for the clock on the ring**: between the two returns it shows
`4πR²Ω/(c² - Ω²R²) · √(1 - Ω²R²/c²)`. -/
theorem sagnac_clockTime (hΩ : |Ω * R| < c) :
    clockTime c (ringEvent c R Ω) (2 * π * R / (c + Ω * R)) (2 * π * R / (c - Ω * R))
      = 4 * π * R ^ 2 * Ω / (c ^ 2 - (Ω * R) ^ 2) * √(1 - (Ω * R) ^ 2 / c ^ 2) := by
  rw [clockTime_ringEvent ((abs_nonneg _).trans_lt hΩ), sagnac_difference hΩ]

end PhysicsMath.Relativity.Special
