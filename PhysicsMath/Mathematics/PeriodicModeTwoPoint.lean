module

public import PhysicsMath.Mathematics.ClosedRiccatiMean
public import PhysicsMath.Mathematics.SchwarzPick
public import PhysicsMath.Mathematics.TurningMode

/-!
# An inequality for the exponent of a periodic solution of `u'' + s u' = λ m u`

Let `u` be a periodic solution of `u' = k v`, `v' = -s k v + λ M u` (`TurningMode.lean`) that turns
`W` times around the origin in one period. With `Θ = 2π|W|` and `A = |s| ∫ k`

  **`Θ (1 + (Θ/A)²) |s Im λ| ≤ |λ|² ∫ M`**.

If `k` and `M` are constant, this is an equality. For `s = 1` and `Im λ > 0` it is Julia's
inequality for the holomorphic map `H` of `ClosedRiccatiMean.lean` at the boundary point `0` and the
point `λ`. There the closed solution of the Riccati equation is `v/u`, and `H λ = (1/2 + iΘ/A)²`, as
if `k` and `M` were constant. Pure mathematics; no physical assumption is used.

## Main results
- `IsPeriodicMode.isClosedRiccati`: `v/u` is the closed solution of the Riccati equation
- `IsPeriodicMode.winding_mul_le`: **the inequality**

## References
- G. Julia, *Extension nouvelle d'un lemme de Schwarz*, Acta Math. **42**, 349 (1920)
-/

@[expose] public section

open Complex Function Set

namespace PhysicsMath.Mathematics.IsPeriodicMode

variable {ℓ s : ℝ} {k M : ℝ → ℝ} {lam : ℂ} {u v : ℝ → ℂ}

/-- The quotient `v/u` of an oscillating mode is a closed solution of the Riccati equation. -/
theorem isClosedRiccati (h : IsPeriodicMode ℓ 1 k M lam u v) (him : 0 < lam.im) :
    IsClosedRiccati ℓ k M lam fun x => v x / u x where
  im_pos x _ := by
    rw [div_im, ← sub_div]
    exact div_pos (by linarith [h.angular_pos him x]) (normSq_pos.2 (h.ne_zero_apply him x))
  hasDerivAt x _ := by
    have h0 := h.ne_zero_apply him x
    refine ((h.hasDerivAt_v x).div (h.hasDerivAt_u x) h0).congr_deriv ?_
    rw [ofReal_one]
    field_simp
    ring
  closed := by rw [h.periodic.eq, h.periodic_velocity.eq]

/-- The inequality for `s = 1` and `Im λ > 0`. -/
private theorem winding_mul_le_of_pos (h : IsPeriodicMode ℓ 1 k M lam u v) (him : 0 < lam.im) :
    2 * Real.pi * |(periodWinding ℓ u : ℝ)|
        * (1 + (2 * Real.pi * |(periodWinding ℓ u : ℝ)| / ∫ x in 0..ℓ, k x) ^ 2) * lam.im
      ≤ normSq lam * ∫ x in 0..ℓ, M x := by
  have hr := h.isClosedRiccati him
  have hA := h.integral_speed_pos
  have hint : ∫ x in 0..ℓ, (k x : ℂ) * (v x / u x) = periodWinding ℓ u * (2 * Real.pi * I) :=
    integral_logDeriv_eq ((continuous_ofReal.comp h.continuous_speed).mul
      (h.continuous_v.div h.continuous_u (h.ne_zero_apply him))) (fun x =>
        (h.hasDerivAt_u x).congr_deriv (by
          have := h.ne_zero_apply him x
          field_simp)) h.periodic (h.ne_zero_apply him)
  have hW := hr.integral_im_pos h.length_pos h.continuous_speed fun x _ => h.speed_pos x
  rw [hint] at hW
  have hW' : 0 < (periodWinding ℓ u : ℝ) := by
    have e : ((periodWinding ℓ u : ℂ) * (2 * Real.pi * I)).im
        = periodWinding ℓ u * (2 * Real.pi) := by simp
    rw [e] at hW
    exact pos_of_mul_pos_left hW Real.two_pi_pos.le
  obtain ⟨H, hd, hm, hval, h0, hc⟩ := exists_floquetMap h.length_pos h.continuous_speed
    h.continuous_weight (fun x _ => h.speed_pos x) fun x _ => h.weight_pos x
  have h1 := normSq_sub_mul_im_le_of_tendsto hd hm h0 hc him
  rw [hval lam _ him hr, hint] at h1
  rw [abs_of_pos hW']
  set A := ∫ x in 0..ℓ, k x with hAdef
  set m := ∫ x in 0..ℓ, M x
  set ω := 2 * Real.pi * (periodWinding ℓ u : ℝ) / A with hω
  have hω0 : 0 < ω := div_pos (mul_pos Real.two_pi_pos hW') hA
  have e1 : (1 / 2 + (periodWinding ℓ u : ℂ) * (2 * Real.pi * I) / (A : ℂ)) ^ 2
      = ⟨1 / 4 - ω ^ 2, ω⟩ := by
    have e2 : (periodWinding ℓ u : ℂ) * (2 * Real.pi * I) / (A : ℂ) = ω * I := by
      rw [hω]
      push_cast
      ring
    rw [e2, mk_eq_add_mul_I]
    push_cast
    linear_combination ω ^ 2 * I_sq
  have e3 : normSq ((⟨1 / 4 - ω ^ 2, ω⟩ : ℂ) - 1 / 4) = ω * (ω * (1 + ω ^ 2)) := by
    have e4 : (⟨1 / 4 - ω ^ 2, ω⟩ : ℂ) - 1 / 4 = ⟨-ω ^ 2, ω⟩ := by
      rw [mk_eq_add_mul_I, mk_eq_add_mul_I]
      push_cast
      ring
    rw [e4, normSq_mk]
    ring
  rw [e1, e3] at h1
  have h2 : ω * (1 + ω ^ 2) * lam.im ≤ m / A * normSq lam := by
    refine le_of_mul_le_mul_left ?_ hω0
    linarith
  have e5 : 2 * Real.pi * (periodWinding ℓ u : ℝ) = A * ω := by
    rw [hω]
    field_simp
  rw [e5]
  calc A * ω * (1 + ω ^ 2) * lam.im = A * (ω * (1 + ω ^ 2) * lam.im) := by ring
    _ ≤ A * (m / A * normSq lam) := mul_le_mul_of_nonneg_left h2 hA.le
    _ = normSq lam * m := by field_simp

/-- **The inequality for two points**: `Θ (1 + (Θ/A)²) |s Im λ| ≤ |λ|² ∫ M` for every periodic
solution, with the total angle `Θ = 2π|W|` and `A = |s| ∫ k`. -/
theorem winding_mul_le (h : IsPeriodicMode ℓ s k M lam u v) :
    2 * Real.pi * |(periodWinding ℓ u : ℝ)|
        * (1 + (2 * Real.pi * |(periodWinding ℓ u : ℝ)| / (|s| * ∫ x in 0..ℓ, k x)) ^ 2)
        * (|s| * |lam.im|)
      ≤ normSq lam * ∫ x in 0..ℓ, M x := by
  have hM : 0 ≤ ∫ x in 0..ℓ, M x :=
    intervalIntegral.integral_nonneg h.length_pos.le fun x _ => (h.weight_pos x).le
  by_cases him : lam.im = 0
  · rw [him, abs_zero, mul_zero, mul_zero]
    exact mul_nonneg (normSq_nonneg _) hM
  obtain ⟨hs, hz, -⟩ := h.exists_isTurningCurve him
  have h1 : ∀ {s : ℝ} {k M : ℝ → ℝ} {lam : ℂ} {u v : ℝ → ℂ}, IsPeriodicMode ℓ s k M lam u v →
      0 < s → 0 < lam.im → 2 * Real.pi * |(periodWinding ℓ u : ℝ)|
        * (1 + (2 * Real.pi * |(periodWinding ℓ u : ℝ)| / (|s| * ∫ x in 0..ℓ, k x)) ^ 2)
        * (|s| * |lam.im|) ≤ normSq lam * ∫ x in 0..ℓ, M x := fun {s k M lam u v} h hs him => by
    have h2 := mul_le_mul_of_nonneg_left ((h.normalize hs).winding_mul_le_of_pos him) hs.le
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div] at h2
    rw [abs_of_pos hs, abs_of_pos him]
    refine le_of_eq_of_le (by ring) (h2.trans_eq ?_)
    field_simp
  have h3 : ∀ {s : ℝ} {k M : ℝ → ℝ} {u v : ℝ → ℂ}, IsPeriodicMode ℓ s k M lam u v →
      (∀ x, u x ≠ 0) → 0 < s → 2 * Real.pi * |(periodWinding ℓ u : ℝ)|
        * (1 + (2 * Real.pi * |(periodWinding ℓ u : ℝ)| / (|s| * ∫ x in 0..ℓ, k x)) ^ 2)
        * (|s| * |lam.im|) ≤ normSq lam * ∫ x in 0..ℓ, M x := fun {s k M u v} h hz hs => by
    rcases lt_or_gt_of_ne him with h0 | h0
    · have h4 := h1 h.conj hs (by rwa [conj_im, neg_pos])
      rwa [periodWinding_conj h.continuous_u h.periodic hz, Int.cast_neg, abs_neg, conj_im,
        abs_neg, normSq_conj] at h4
    · exact h1 h hs h0
  rcases hs.lt_or_gt with h0 | h0
  · have h4 := h3 h.reflect (fun x => hz (-x)) (neg_pos.2 h0)
    rwa [periodWinding_comp_neg h.continuous_u h.periodic hz, Int.cast_neg, abs_neg, abs_neg,
      integral_period_comp_neg h.periodic_speed, integral_period_comp_neg h.periodic_weight] at h4
  · exact h3 h hz h0

end PhysicsMath.Mathematics.IsPeriodicMode
