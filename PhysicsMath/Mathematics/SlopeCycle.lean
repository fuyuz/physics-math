module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import PhysicsMath.Mathematics.CyclicWave

/-!
# The slopes of a wave on a cycle

The values of a cyclic wave are the corners of a closed polygon around the origin. The form
`ℓ z = Re z + ρ Im z` with `ρ = -Re λ / Im λ` vanishes at `λ`. The bond `i → i + 1` starts with the
slope `p i = (ℓ(z) - 1) / Im z` and ends with the slope `e i`, where `z = u (i+1) / u i`; both are
positive. In these variables the wave equation becomes the conservation law
`w i Q(p i)/p i - w (i+1) Q(e i)/e i = e i - p i` on every bond, with `Q(t) = (t - ρ)² + 1` and
positive weights `w i` at the sites. Pure mathematics; no physical assumption is used.

## Main definitions
- `slopeQuad ρ t = (t - ρ)² + 1`
- `IsSlopeCycle ρ Θ p e w`: the closed polygon in terms of slopes, with the total angle `Θ`
- `waveRho lam`, `startSlope lam u`, `endSlope lam u`, `slopeWeight F J lam u`

## Main results
- `IsCyclicWave.isSlopeCycle`: the slopes of a cyclic wave form a slope cycle
- `IsCyclicWave.sum_log_eq`: `∑ log (F i / G i) = ∑ log (e i / p i)`
- `IsCyclicWave.im_mul_sum_eq`: `Im λ ∑ m i = J ∑ (w i / p i - w (i+1) / e i)`
- `IsCyclicWave.exists_sum_arg_eq`: the total angle is `2πW` with an integer `W ≥ 1`
-/

@[expose] public section

open Complex Finset

namespace PhysicsMath.Mathematics

variable {N : ℕ}

/-- The square `(t - ρ)² + 1` of the length of a vector with the slope `t - ρ`. -/
def slopeQuad (ρ t : ℝ) : ℝ := (t - ρ) ^ 2 + 1

theorem slopeQuad_pos (ρ t : ℝ) : 0 < slopeQuad ρ t := by
  unfold slopeQuad
  positivity

/-- **A closed polygon in terms of slopes.** The bond `i` starts with the slope `p i` and ends with
the slope `e i > p i > 0`; the sites have weights `w i > 0`. The bonds turn by the total angle `Θ`,
the lengths at the two ends of the cycle agree, and the weights satisfy the conservation law. -/
structure IsSlopeCycle [NeZero N] (ρ Θ : ℝ) (p e w : ZMod N → ℝ) : Prop where
  rho_pos : 0 < ρ
  p_pos : ∀ i, 0 < p i
  lt : ∀ i, p i < e i
  w_pos : ∀ i, 0 < w i
  /-- The total angle of the polygon. -/
  sum_angle : ∑ i, (Real.arctan (e i - ρ) - Real.arctan (p i - ρ)) = Θ
  /-- The polygon is closed. -/
  sum_log : ∑ i, (Real.log (slopeQuad ρ (e i)) - Real.log (slopeQuad ρ (p i))) = 0
  /-- The conservation law on the bond `i → i + 1`. -/
  bond : ∀ i, w i * slopeQuad ρ (p i) / p i - w (i + 1) * slopeQuad ρ (e i) / e i = e i - p i

/-- The angle of `z` in terms of the two slopes of the segment from `1` to `z`. -/
theorem arg_eq_arctan_sub_arctan {z : ℂ} (hz : 0 < z.im) :
    arg z = Real.arctan ((normSq z - z.re) / z.im) - Real.arctan ((z.re - 1) / z.im) := by
  set P := (z.re - 1) / z.im with hP
  set E := (normSq z - z.re) / z.im with hE
  have hn := normSq_apply z
  have hd : 0 < ((z.re - 1) ^ 2 + z.im ^ 2) / z.im ^ 2 := by positivity
  set d := ((z.re - 1) ^ 2 + z.im ^ 2) / z.im ^ 2 with hd'
  have h1 : 1 + E * P = d * z.re := by
    rw [hE, hP, hd', hn]
    field_simp
    ring
  have h2 : E - P = d * z.im := by
    rw [hE, hP, hd', hn]
    field_simp
    ring
  have hcP := Real.cos_arctan_pos P
  have hcE := Real.cos_arctan_pos E
  have hsP : Real.sin (Real.arctan P) = P * Real.cos (Real.arctan P) := by
    rw [Real.sin_arctan, Real.cos_arctan]
    ring
  have hsE : Real.sin (Real.arctan E) = E * Real.cos (Real.arctan E) := by
    rw [Real.sin_arctan, Real.cos_arctan]
    ring
  set c := Real.cos (Real.arctan E) * Real.cos (Real.arctan P) with hc
  have hcpos : 0 < c := mul_pos hcE hcP
  have h3 : Real.cos (Real.arctan E - Real.arctan P) = c * d * z.re := by
    rw [Real.cos_sub, hsP, hsE, hc]
    linear_combination Real.cos (Real.arctan E) * Real.cos (Real.arctan P) * h1
  have h4 : Real.sin (Real.arctan E - Real.arctan P) = c * d * z.im := by
    rw [Real.sin_sub, hsP, hsE, hc]
    linear_combination Real.cos (Real.arctan E) * Real.cos (Real.arctan P) * h2
  have hz' : z = ((c * d)⁻¹ : ℝ) * (Complex.cos ((Real.arctan E - Real.arctan P : ℝ) : ℂ)
      + Complex.sin ((Real.arctan E - Real.arctan P : ℝ) : ℂ) * I) := by
    rw [← ofReal_cos, ← ofReal_sin, h3, h4]
    have h5 := mul_pos hcpos hd
    apply Complex.ext
    · simp only [mul_re, add_re, mul_im, add_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
        mul_one, zero_mul, sub_zero, add_zero]
      field_simp
    · simp only [mul_re, add_re, mul_im, add_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
        mul_one, zero_mul, sub_zero, add_zero, zero_add]
      field_simp
  have b1 := Real.arctan_lt_pi_div_two E
  have b2 := Real.neg_pi_div_two_lt_arctan E
  have b3 := Real.arctan_lt_pi_div_two P
  have b4 := Real.neg_pi_div_two_lt_arctan P
  rw [hz', arg_mul_cos_add_sin_mul_I (inv_pos.2 (mul_pos hcpos hd))
    ⟨by linarith, by linarith⟩]

/-- The ratio `ρ = -Re λ / Im λ` of the decay rate and the frequency. -/
noncomputable def waveRho (lam : ℂ) : ℝ := -lam.re / lam.im

/-- The slope with which the bond `i → i + 1` starts. -/
noncomputable def startSlope (lam : ℂ) (u : ZMod N → ℂ) (i : ZMod N) : ℝ :=
  ((bondRatio u i).re - 1) / (bondRatio u i).im + waveRho lam

/-- The slope with which the bond `i → i + 1` ends. -/
noncomputable def endSlope (lam : ℂ) (u : ZMod N → ℂ) (i : ZMod N) : ℝ :=
  (normSq (bondRatio u i) - (bondRatio u i).re) / (bondRatio u i).im + waveRho lam

/-- The weight of a site. -/
noncomputable def slopeWeight (F : ZMod N → ℝ) (J : ℝ) (lam : ℂ) (u : ZMod N → ℂ)
    (i : ZMod N) : ℝ := F i * (bondRatio u i).im * startSlope lam u i / J

namespace IsCyclicWave

variable {F G m : ZMod N → ℝ} {J : ℝ} {lam : ℂ} {u : ZMod N → ℂ} [NeZero N]

theorem waveRho_pos (h : IsCyclicWave F G m J lam u) : 0 < waveRho lam :=
  div_pos (neg_pos.2 h.re_neg) h.im_pos

/-- The wave equation divided by `u (i + 1)`: real and imaginary part. -/
theorem ratio_eq (h : IsCyclicWave F G m J lam u) (i : ZMod N) :
    F (i + 1) * ((bondRatio u (i + 1)).re - 1)
        - G i * (1 - (bondRatio u i).re / normSq (bondRatio u i)) = lam.re * m (i + 1) ∧
      F (i + 1) * (bondRatio u (i + 1)).im
        - G i * ((bondRatio u i).im / normSq (bondRatio u i)) = lam.im * m (i + 1) := by
  have h0 := h.ne_zero_apply i
  have h1 := h.ne_zero_apply (i + 1)
  have key : (F (i + 1) : ℂ) * (bondRatio u (i + 1) - 1) - G i * (1 - (bondRatio u i)⁻¹)
      = lam * m (i + 1) := by
    have := h.eq i
    simp only [bondRatio]
    field_simp
    linear_combination this
  have hr := congrArg re key
  have hi := congrArg im key
  simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero,
    mul_zero, inv_re, inv_im, one_re, one_im, zero_sub] at hr hi
  exact ⟨hr, by linear_combination hi⟩

/-- The balance of the form `ℓ` at a site. -/
theorem slope_balance (h : IsCyclicWave F G m J lam u) (i : ZMod N) :
    F (i + 1) * (bondRatio u (i + 1)).im * startSlope lam u (i + 1)
      = G i * ((bondRatio u i).im / normSq (bondRatio u i)) * endSlope lam u i := by
  obtain ⟨hr, hi⟩ := h.ratio_eq i
  have y0 := h.bondRatio_im_pos i
  have y1 := h.bondRatio_im_pos (i + 1)
  have hn : 0 < normSq (bondRatio u i) := normSq_pos.2 fun h0 => by
    rw [h0, zero_im] at y0
    exact y0.false
  have hρ : waveRho lam * lam.im = -lam.re := div_mul_cancel₀ _ h.im_pos.ne'
  have e1 : (bondRatio u (i + 1)).im * startSlope lam u (i + 1)
      = (bondRatio u (i + 1)).re - 1 + waveRho lam * (bondRatio u (i + 1)).im := by
    rw [startSlope]
    field_simp
  have e2 : (bondRatio u i).im / normSq (bondRatio u i) * endSlope lam u i
      = 1 - (bondRatio u i).re / normSq (bondRatio u i)
        + waveRho lam * ((bondRatio u i).im / normSq (bondRatio u i)) := by
    rw [endSlope]
    field_simp
  rw [mul_assoc, mul_assoc, e1, e2]
  linear_combination hr + waveRho lam * hi + m (i + 1) * hρ

/-- The slope grows along a bond: `e - p = |z - 1|² / Im z`. -/
theorem endSlope_sub (h : IsCyclicWave F G m J lam u) (i : ZMod N) :
    endSlope lam u i - startSlope lam u i
      = (bondRatio u i).im * slopeQuad (waveRho lam) (startSlope lam u i) := by
  have y0 := h.bondRatio_im_pos i
  rw [endSlope, startSlope, slopeQuad, normSq_apply]
  field_simp
  ring

theorem slopeQuad_endSlope (h : IsCyclicWave F G m J lam u) (i : ZMod N) :
    slopeQuad (waveRho lam) (endSlope lam u i)
      = normSq (bondRatio u i) * slopeQuad (waveRho lam) (startSlope lam u i) := by
  have y0 := h.bondRatio_im_pos i
  rw [endSlope, startSlope, slopeQuad, slopeQuad, normSq_apply]
  field_simp
  ring

theorem startSlope_lt_endSlope (h : IsCyclicWave F G m J lam u) (i : ZMod N) :
    startSlope lam u i < endSlope lam u i := by
  rw [← sub_pos, h.endSlope_sub]
  exact mul_pos (h.bondRatio_im_pos i) (slopeQuad_pos _ _)

theorem normSq_bondRatio_pos (h : IsCyclicWave F G m J lam u) (i : ZMod N) :
    0 < normSq (bondRatio u i) :=
  normSq_pos.2 (div_ne_zero (h.ne_zero_apply _) (h.ne_zero_apply _))

theorem prod_normSq_bondRatio (h : IsCyclicWave F G m J lam u) :
    ∏ i, normSq (bondRatio u i) = 1 := by
  rw [← map_prod, h.prod_bondRatio, map_one]

/-- **All slopes are positive.** -/
theorem startSlope_pos (h : IsCyclicWave F G m J lam u) (i : ZMod N) : 0 < startSlope lam u i := by
  by_contra hi
  have hall := forall_of_cyclic_step_back (P := fun j => startSlope lam u j ≤ 0) (not_lt.1 hi)
    fun j hj => by
      have h1 := h.slope_balance j
      have h2 := mul_nonpos_of_nonneg_of_nonpos
        (mul_pos (h.F_pos (j + 1)) (h.bondRatio_im_pos (j + 1))).le hj
      have h3 : 0 < G j * ((bondRatio u j).im / normSq (bondRatio u j)) :=
        mul_pos (h.G_pos j) (div_pos (h.bondRatio_im_pos j) (h.normSq_bondRatio_pos j))
      rw [h1] at h2
      exact (h.startSlope_lt_endSlope j).le.trans (nonpos_of_mul_nonpos_right h2 h3)
  have hend : ∀ j, endSlope lam u j ≤ 0 := fun j => by
    have h1 := h.slope_balance j
    have h2 := mul_nonpos_of_nonneg_of_nonpos
      (mul_pos (h.F_pos (j + 1)) (h.bondRatio_im_pos (j + 1))).le (hall (j + 1))
    have h3 : 0 < G j * ((bondRatio u j).im / normSq (bondRatio u j)) :=
      mul_pos (h.G_pos j) (div_pos (h.bondRatio_im_pos j) (h.normSq_bondRatio_pos j))
    rw [h1] at h2
    exact nonpos_of_mul_nonpos_right h2 h3
  have hlt : ∀ j, normSq (bondRatio u j) < 1 := fun j => by
    have h1 := h.slopeQuad_endSlope j
    have h2 := slopeQuad_pos (waveRho lam) (startSlope lam u j)
    have h3 : slopeQuad (waveRho lam) (endSlope lam u j)
        < slopeQuad (waveRho lam) (startSlope lam u j) := by
      have h4 := h.startSlope_lt_endSlope j
      have h5 := hend j
      have h6 := h.waveRho_pos
      unfold slopeQuad
      nlinarith
    rw [h1] at h3
    exact lt_of_not_ge fun h4 => h3.not_ge (le_mul_of_one_le_left h2.le h4)
  have h1 : ∑ j, Real.log (normSq (bondRatio u j)) < 0 :=
    sum_neg (fun j _ => Real.log_neg (h.normSq_bondRatio_pos j) (hlt j)) univ_nonempty
  rw [← Real.log_prod fun j _ => (h.normSq_bondRatio_pos j).ne', h.prod_normSq_bondRatio,
    Real.log_one] at h1
  exact h1.false

theorem endSlope_pos (h : IsCyclicWave F G m J lam u) (i : ZMod N) : 0 < endSlope lam u i :=
  (h.startSlope_pos i).trans (h.startSlope_lt_endSlope i)

theorem sum_arctan_eq (h : IsCyclicWave F G m J lam u) :
    ∑ i, (Real.arctan (endSlope lam u i - waveRho lam)
      - Real.arctan (startSlope lam u i - waveRho lam)) = ∑ i, arg (bondRatio u i) :=
  sum_congr rfl fun i _ => by
    rw [endSlope, startSlope, add_sub_cancel_right, add_sub_cancel_right,
      arg_eq_arctan_sub_arctan (h.bondRatio_im_pos i)]

/-- **The slopes of a cyclic wave form a slope cycle.** -/
theorem isSlopeCycle (h : IsCyclicWave F G m J lam u) :
    IsSlopeCycle (waveRho lam) (∑ i, arg (bondRatio u i)) (startSlope lam u) (endSlope lam u)
      (slopeWeight F J lam u) where
  rho_pos := h.waveRho_pos
  p_pos := h.startSlope_pos
  lt := h.startSlope_lt_endSlope
  w_pos i := div_pos (mul_pos (mul_pos (h.F_pos i) (h.bondRatio_im_pos i)) (h.startSlope_pos i))
    h.J_pos
  sum_angle := h.sum_arctan_eq
  sum_log := by
    have h1 : ∀ i, Real.log (slopeQuad (waveRho lam) (endSlope lam u i))
        - Real.log (slopeQuad (waveRho lam) (startSlope lam u i))
        = Real.log (normSq (bondRatio u i)) := fun i => by
      rw [h.slopeQuad_endSlope, Real.log_mul (h.normSq_bondRatio_pos i).ne'
        (slopeQuad_pos _ _).ne', add_sub_cancel_right]
    rw [sum_congr rfl fun i _ => h1 i, ← Real.log_prod fun i _ => (h.normSq_bondRatio_pos i).ne',
      h.prod_normSq_bondRatio, Real.log_one]
  bond i := by
    have hp := h.startSlope_pos i
    have he := h.endSlope_pos i
    have hy := h.bondRatio_im_pos i
    have hn := h.normSq_bondRatio_pos i
    have hJ := h.J_pos
    have e1 : slopeWeight F J lam u i * slopeQuad (waveRho lam) (startSlope lam u i)
        / startSlope lam u i = F i / J * (endSlope lam u i - startSlope lam u i) := by
      rw [h.endSlope_sub, slopeWeight]
      field_simp
    have e2 : slopeWeight F J lam u (i + 1) * slopeQuad (waveRho lam) (endSlope lam u i)
        / endSlope lam u i = G i / J * (endSlope lam u i - startSlope lam u i) := by
      rw [h.endSlope_sub, slopeWeight, h.slope_balance, h.slopeQuad_endSlope]
      field_simp
    have e3 : F i / J - G i / J = 1 := by
      rw [← sub_div, h.sub_eq, div_self hJ.ne']
    rw [e1, e2, ← sub_mul, e3, one_mul]

/-- The affinity in terms of the slopes. -/
theorem sum_log_eq (h : IsCyclicWave F G m J lam u) :
    ∑ i, Real.log (F i / G i) = ∑ i, Real.log (endSlope lam u i / startSlope lam u i) := by
  have hw := h.isSlopeCycle.w_pos
  have key : ∀ i, Real.log (F i / G i) = Real.log (endSlope lam u i / startSlope lam u i)
      + (Real.log (slopeWeight F J lam u i) - Real.log (slopeWeight F J lam u (i + 1)))
      - Real.log (normSq (bondRatio u i)) := fun i => by
    have hp := h.startSlope_pos i
    have he := h.endSlope_pos i
    have hy := h.bondRatio_im_pos i
    have hn := h.normSq_bondRatio_pos i
    have hJ := h.J_pos
    have hG := h.G_pos i
    rw [← Real.log_div (hw i).ne' (hw (i + 1)).ne',
      ← Real.log_mul (div_pos he hp).ne' (div_pos (hw i) (hw (i + 1))).ne',
      ← Real.log_div (mul_pos (div_pos he hp) (div_pos (hw i) (hw (i + 1)))).ne' hn.ne',
      slopeWeight, slopeWeight, h.slope_balance]
    congr 1
    field_simp
  rw [sum_congr rfl fun i _ => key i, sum_sub_distrib, sum_add_distrib, sum_sub_distrib,
    sum_cyclic_succ fun i => Real.log (slopeWeight F J lam u i),
    ← Real.log_prod fun i _ => (h.normSq_bondRatio_pos i).ne', h.prod_normSq_bondRatio,
    Real.log_one, sub_self, add_zero, sub_zero]

/-- The frequency in terms of the slopes. -/
theorem im_mul_sum_eq (h : IsCyclicWave F G m J lam u) :
    lam.im * ∑ i, m i = J * ∑ i, (slopeWeight F J lam u i / startSlope lam u i
      - slopeWeight F J lam u (i + 1) / endSlope lam u i) := by
  have key : ∀ i, lam.im * m (i + 1) = J * (slopeWeight F J lam u (i + 1)
      / startSlope lam u (i + 1) - slopeWeight F J lam u (i + 1) / endSlope lam u i) := fun i => by
    have hp := h.startSlope_pos (i + 1)
    have he := h.endSlope_pos i
    have hJ := h.J_pos
    have e1 : J * (slopeWeight F J lam u (i + 1) / startSlope lam u (i + 1))
        = F (i + 1) * (bondRatio u (i + 1)).im := by
      rw [slopeWeight]
      field_simp
    have e2 : J * (slopeWeight F J lam u (i + 1) / endSlope lam u i)
        = G i * ((bondRatio u i).im / normSq (bondRatio u i)) := by
      rw [slopeWeight, h.slope_balance]
      field_simp
    rw [mul_sub, e1, e2, (h.ratio_eq i).2]
  rw [mul_sum, ← sum_cyclic_succ, sum_congr rfl fun i _ => key i, ← mul_sum, sum_sub_distrib,
    sum_sub_distrib, sum_cyclic_succ fun i => slopeWeight F J lam u i / startSlope lam u i]

/-- **The winding number**: the wave turns around the origin `W ≥ 1` times. -/
theorem exists_sum_arg_eq (h : IsCyclicWave F G m J lam u) :
    ∃ W : ℕ, 1 ≤ W ∧ ∑ i, arg (bondRatio u i) = 2 * Real.pi * W := by
  have h1 : exp ((∑ i, arg (bondRatio u i) : ℝ) * I) = 1 := by
    have h2 : ∏ i, ((‖bondRatio u i‖ : ℂ) * exp (arg (bondRatio u i) * I)) = 1 := by
      rw [prod_congr rfl fun i _ => norm_mul_exp_arg_mul_I (bondRatio u i), h.prod_bondRatio]
    rw [prod_mul_distrib, ← exp_sum, ← sum_mul, ← ofReal_prod, ← norm_prod, h.prod_bondRatio,
      norm_one, ofReal_one, one_mul, ← ofReal_sum] at h2
    exact h2
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h1
  have h3 : ∑ i, arg (bondRatio u i) = 2 * Real.pi * n := by
    have h4 := congrArg im hn
    simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, add_zero, zero_mul,
      intCast_re, intCast_im, mul_re, re_ofNat, im_ofNat, sub_zero] at h4
    linarith
  have h5 : 0 < ∑ i, arg (bondRatio u i) := sum_pos (fun i _ => by
    have h6 := (arg_nonneg_iff (z := bondRatio u i)).2 (h.bondRatio_im_pos i).le
    refine lt_of_le_of_ne h6 fun h7 => ?_
    have := (arg_eq_zero_iff.1 h7.symm).2
    exact (h.bondRatio_im_pos i).ne' this) univ_nonempty
  rw [h3] at h5
  have h6 : (0 : ℝ) < n := (pos_iff_pos_of_mul_pos h5).1 Real.two_pi_pos
  have h7 : 0 < n := by exact_mod_cast h6
  refine ⟨n.toNat, by omega, ?_⟩
  rw [h3]
  congr 1
  exact_mod_cast (Int.toNat_of_nonneg h7.le).symm

end IsCyclicWave

end PhysicsMath.Mathematics
