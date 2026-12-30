module

public import PhysicsMath.Mathematics.PrueferAngle
public import PhysicsMath.QuantumMechanics.PotentialScattering.ScatteringLength

/-!
# The continuous phase shift

Prüfer's angle `θ` of the regular solution, `u = ρ sin θ`, `u' = kρ cos θ`, obeys
`θ' = k - (U/k) sin² θ`, `θ(0) = 0`. So `δ(k) = θ(a) - ka` is a phase shift for every `k > 0`,

`δ(k) = -∫₀^a k U u² / (u'² + k² u²) dr`,

it is continuous in `k`, tends to zero for `k → ∞`, and is the only such phase shift. A larger
potential gives a smaller phase: attraction raises it.

## Physical assumptions
Those of `RegularSolution.lean`.

## Main definitions
- `ShortRangePotential.angle P k`: Prüfer's angle
- `ShortRangePotential.phase P k`: the continuous phase shift

## Main results
- `phase_isPhaseShift`, `u_eq_amplitude_sin`
- `phase_eq_integral`, `abs_phase_le`, `tendsto_phase_atTop`
- `continuousOn_phase`, `eqOn_phase`: it is the unique continuous phase that vanishes at
  infinity
- `phase_le_of_le`: **more attraction, larger phase**

## Not covered
Phase shifts of higher angular momenta.

## References
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §132
-/

@[expose] public section

open Set Real MeasureTheory Filter
open scoped Topology

namespace PhysicsMath.QuantumMechanics.PotentialScattering

open Mathematics

namespace ShortRangePotential

variable (P : ShortRangePotential)

/-- **Prüfer's angle** of the regular solution of wave number `k`, with the scale `1/k`. It has
its physical meaning inside the range. -/
noncomputable def angle (k : ℝ) : ℝ → ℝ :=
  prueferAngle (fun r => P.extension r - k ^ 2) k⁻¹ (P.inside (k ^ 2)) (P.dinside (k ^ 2))

/-- **The continuous phase shift** `δ(k) = θ(a) - ka`. -/
noncomputable def phase (k : ℝ) : ℝ := P.angle k P.range - k * P.range

/-- The amplitude `A` of the wave outside the range. -/
noncomputable def amplitude (k : ℝ) : ℝ :=
  √(P.u (k ^ 2) P.range ^ 2 + (P.du (k ^ 2) P.range / k) ^ 2)

theorem amplitude_pos {k : ℝ} (hk : k ≠ 0) : 0 < P.amplitude k := by
  rw [amplitude, sqrt_pos, ← P.sinCoeff_sq_add_cosCoeff_sq]
  exact P.sinCoeff_sq_add_cosCoeff_sq_pos hk

private theorem continuous_q (k : ℝ) : Continuous fun r => P.extension r - k ^ 2 :=
  P.continuous_extension.sub continuous_const

private theorem range_mem : P.range ∈ Icc 0 P.range := ⟨P.range_pos.le, le_rfl⟩

theorem hasDerivAt_angle {k : ℝ} (hk : 0 < k) (r : ℝ) :
    HasDerivAt (P.angle k)
      (k * cos (P.angle k r) ^ 2 + (k - P.extension r / k) * sin (P.angle k r) ^ 2) r := by
  obtain ⟨hs, h0, h1⟩ := P.inside_spec (k ^ 2)
  refine (hasDerivAt_prueferAngle hs (P.continuous_q k) h1 (inv_pos.2 hk) r).congr_deriv ?_
  rw [rate_eq_cos_sin hs (P.continuous_q k) h0 h1 (inv_pos.2 hk) r, inv_inv,
    show -(k⁻¹ * (P.extension r - k ^ 2)) = k - P.extension r / k by
      field_simp
      ring]
  rfl

@[simp] theorem angle_zero (k : ℝ) : P.angle k 0 = 0 := intervalIntegral.integral_same

/-- The angle describes the solution: `u = ρ sin θ` and `u'/k = ρ cos θ` with `ρ > 0`. -/
theorem exists_polar_angle {k r : ℝ} (hk : 0 < k) (hr : r ∈ Icc 0 P.range) :
    ∃ ρ > 0, P.u (k ^ 2) r = ρ * sin (P.angle k r)
      ∧ P.du (k ^ 2) r / k = ρ * cos (P.angle k r) := by
  obtain ⟨hs, h0, h1⟩ := P.inside_spec (k ^ 2)
  have a := sin_prueferAngle_mul hs (P.continuous_q k) h0 h1 (inv_pos.2 hk) r
  have b := sin_cos_prueferAngle_pos hs (P.continuous_q k) h0 h1 (inv_pos.2 hk) r
  rw [(P.u_eq_inside _ hr).1, (P.u_eq_inside _ hr).2, div_eq_inv_mul, angle]
  refine ⟨_, b, ?_, ?_⟩
  · linear_combination
      -P.inside (k ^ 2) r * sin_sq_add_cos_sq (prueferAngle (fun r => P.extension r - k ^ 2) k⁻¹
        (P.inside (k ^ 2)) (P.dinside (k ^ 2)) r)
      - cos (prueferAngle (fun r => P.extension r - k ^ 2) k⁻¹
        (P.inside (k ^ 2)) (P.dinside (k ^ 2)) r) * a
  · linear_combination
      -(k⁻¹ * P.dinside (k ^ 2) r) * sin_sq_add_cos_sq (prueferAngle
        (fun r => P.extension r - k ^ 2) k⁻¹ (P.inside (k ^ 2)) (P.dinside (k ^ 2)) r)
      + sin (prueferAngle (fun r => P.extension r - k ^ 2) k⁻¹
        (P.inside (k ^ 2)) (P.dinside (k ^ 2)) r) * a

/-- **Outside the range** the solution is `A sin(kr + δ(k))` with the continuous phase. -/
theorem u_eq_amplitude_sin {k r : ℝ} (hk : 0 < k) (hr : P.range ≤ r) :
    P.u (k ^ 2) r = P.amplitude k * sin (k * r + P.phase k) := by
  obtain ⟨ρ, hρ, hu, hv⟩ := P.exists_polar_angle hk P.range_mem
  have hA : P.amplitude k = ρ := by
    have e : (ρ * sin (P.angle k P.range)) ^ 2 + (ρ * cos (P.angle k P.range)) ^ 2 = ρ ^ 2 := by
      linear_combination ρ ^ 2 * sin_sq_add_cos_sq (P.angle k P.range)
    rw [amplitude, hu, hv, e, sqrt_sq hρ.le]
  have e : P.du (k ^ 2) P.range / k = P.du (k ^ 2) P.range * k⁻¹ := div_eq_mul_inv _ _
  rw [(P.u_outside hk.ne' hr).1, hA, sinCoeff, cosCoeff, mul_div_right_comm,
    mul_div_right_comm, hv, hu, show k * r + P.phase k
      = k * r + (P.angle k P.range - k * P.range) from rfl, sin_add, sin_sub, cos_sub]
  ring

/-- **The continuous phase is a phase shift** at every wave number. -/
theorem phase_isPhaseShift {k : ℝ} (hk : 0 < k) : P.IsPhaseShift k (P.phase k) :=
  ⟨P.amplitude k, P.amplitude_pos hk.ne', fun _ hr => P.u_eq_amplitude_sin hk hr⟩

/-- The integrand of the phase: `k U u²/(u'² + k² u²)`. -/
private theorem rate_eq {k r : ℝ} (hk : 0 < k) (hr : r ∈ Icc 0 P.range) :
    prueferRate (fun r => P.extension r - k ^ 2) k⁻¹ (P.inside (k ^ 2)) (P.dinside (k ^ 2)) r
      = k - P.U r * (k * P.u (k ^ 2) r ^ 2
        / (P.du (k ^ 2) r ^ 2 + k ^ 2 * P.u (k ^ 2) r ^ 2)) := by
  obtain ⟨hs, -, h1⟩ := P.inside_spec (k ^ 2)
  have pos := sq_add_sq_pos_of_secondOrder hs (P.continuous_q k) h1 (inv_pos.2 hk) r
  rw [(P.u_eq_inside _ hr).1, (P.u_eq_inside _ hr).2, ← P.extension_of_le hr.2, prueferRate]
  have pos' : 0 < P.dinside (k ^ 2) r ^ 2 + k ^ 2 * P.inside (k ^ 2) r ^ 2 := by
    have := mul_pos (pow_pos hk 2) pos
    have e : k ^ 2 * (P.inside (k ^ 2) r ^ 2 + k⁻¹ ^ 2 * P.dinside (k ^ 2) r ^ 2)
        = P.dinside (k ^ 2) r ^ 2 + k ^ 2 * P.inside (k ^ 2) r ^ 2 := by
      field_simp
      ring
    rwa [e] at this
  have e : P.inside (k ^ 2) r ^ 2 + k⁻¹ ^ 2 * P.dinside (k ^ 2) r ^ 2
      = (P.dinside (k ^ 2) r ^ 2 + k ^ 2 * P.inside (k ^ 2) r ^ 2) / k ^ 2 := by
    field_simp
    ring
  have hD := pos'.ne'
  rw [e]
  field_simp
  ring

private theorem continuousOn_integrand :
    ContinuousOn (fun p : ℝ × ℝ => P.U p.2 * (p.1 * P.u (p.1 ^ 2) p.2 ^ 2
      / (P.du (p.1 ^ 2) p.2 ^ 2 + p.1 ^ 2 * P.u (p.1 ^ 2) p.2 ^ 2)))
      (Ioi 0 ×ˢ Icc 0 P.range) := by
  have h := P.continuousOn_u_du.comp (f := fun p : ℝ × ℝ => (p.1 ^ 2, p.2))
    (s := Ioi 0 ×ˢ Icc 0 P.range) (by fun_prop) fun p hp => ⟨mem_univ _, hp.2⟩
  have hu : ContinuousOn (fun p : ℝ × ℝ => P.u (p.1 ^ 2) p.2) (Ioi 0 ×ˢ Icc 0 P.range) := h.fst
  have hv : ContinuousOn (fun p : ℝ × ℝ => P.du (p.1 ^ 2) p.2) (Ioi 0 ×ˢ Icc 0 P.range) := h.snd
  have hU : ContinuousOn (fun p : ℝ × ℝ => P.U p.2) (Ioi 0 ×ˢ Icc 0 P.range) :=
    P.continuousOn.comp continuousOn_snd fun p hp => hp.2.2
  refine hU.mul ((continuousOn_fst.mul (hu.pow 2)).div
    ((hv.pow 2).add ((continuousOn_fst.pow 2).mul (hu.pow 2))) fun p hp => ?_)
  have hk : 0 < p.1 := hp.1
  rcases P.u_du_ne_zero (p.1 ^ 2) p.2 with h | h
  · exact (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos (pow_pos hk 2) (pow_two_pos_of_ne_zero h))).ne'
  · exact (add_pos_of_pos_of_nonneg (pow_two_pos_of_ne_zero h)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))).ne'

private theorem intervalIntegrable_integrand {k : ℝ} (hk : 0 < k) :
    IntervalIntegrable (fun r => P.U r * (k * P.u (k ^ 2) r ^ 2
      / (P.du (k ^ 2) r ^ 2 + k ^ 2 * P.u (k ^ 2) r ^ 2))) volume 0 P.range := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le P.range_pos.le]
  exact P.continuousOn_integrand.comp (f := fun r => (k, r)) (by fun_prop)
    fun r hr => ⟨hk, hr⟩

/-- **The phase as an integral**: `δ(k) = -∫₀^a U k u²/(u'² + k² u²) dr`. -/
theorem phase_eq_integral {k : ℝ} (hk : 0 < k) :
    P.phase k = -∫ r in (0 : ℝ)..P.range, P.U r * (k * P.u (k ^ 2) r ^ 2
      / (P.du (k ^ 2) r ^ 2 + k ^ 2 * P.u (k ^ 2) r ^ 2)) := by
  have e : P.angle k P.range = ∫ r in (0 : ℝ)..P.range, (k - P.U r * (k * P.u (k ^ 2) r ^ 2
      / (P.du (k ^ 2) r ^ 2 + k ^ 2 * P.u (k ^ 2) r ^ 2))) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le P.range_pos.le] at hr
    exact P.rate_eq hk hr
  rw [phase, e, intervalIntegral.integral_sub intervalIntegrable_const
    (P.intervalIntegrable_integrand hk), intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  ring

/-- `|δ(k)| ≤ (1/k) ∫₀^a |U|`. -/
theorem abs_phase_le {k : ℝ} (hk : 0 < k) :
    |P.phase k| ≤ (∫ r in (0 : ℝ)..P.range, |P.U r|) / k := by
  have hU : IntervalIntegrable P.U volume 0 P.range := by
    have := (P.isRegularCoefficient 0).intervalIntegrable 0 P.range
    simpa only [sub_zero] using this
  rw [P.phase_eq_integral hk, abs_neg, ← intervalIntegral.integral_div, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le P.range_pos.le
    (Eventually.of_forall fun r _ => ?_) (hU.abs.div_const k)
  rw [Real.norm_eq_abs, abs_mul, div_eq_mul_one_div (|P.U r|)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  set x := P.u (k ^ 2) r
  set y := P.du (k ^ 2) r
  have hD : 0 < y ^ 2 + k ^ 2 * x ^ 2 := by
    rcases P.u_du_ne_zero (k ^ 2) r with h | h
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mul_pos (pow_pos hk 2) (pow_two_pos_of_ne_zero h))
    · exact add_pos_of_pos_of_nonneg (pow_two_pos_of_ne_zero h)
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [abs_of_nonneg (div_nonneg (mul_nonneg hk.le (sq_nonneg _)) hD.le),
    div_le_div_iff₀ hD hk, one_mul]
  have e : k * x ^ 2 * k = k ^ 2 * x ^ 2 := by ring
  rw [e]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- **At high energies the phase vanishes.** -/
theorem tendsto_phase_atTop : Tendsto P.phase atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun k => (∫ r in (0 : ℝ)..P.range, |P.U r|) / k) ?_
    (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact P.abs_phase_le hk

/-- The phase is continuous in the wave number. -/
theorem continuousOn_phase : ContinuousOn P.phase (Ioi 0) := by
  have h : ContinuousOn (fun k => -∫ r in (0 : ℝ)..P.range, P.U r * (k * P.u (k ^ 2) r ^ 2
      / (P.du (k ^ 2) r ^ 2 + k ^ 2 * P.u (k ^ 2) r ^ 2))) (Ioi 0) := by
    refine ContinuousOn.neg ?_
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun p : Ioi (0 : ℝ) × ℝ => ((p.1 : ℝ), max 0 (min p.2 P.range)) := by
      fun_prop
    have h1 := P.continuousOn_integrand.comp_continuous hc fun p =>
      ⟨p.1.2, le_max_left _ _, max_le P.range_pos.le (min_le_right _ _)⟩
    have h2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun (k : Ioi (0 : ℝ)) r => P.U (max 0 (min r P.range))
        * ((k : ℝ) * P.u ((k : ℝ) ^ 2) (max 0 (min r P.range)) ^ 2
          / (P.du ((k : ℝ) ^ 2) (max 0 (min r P.range)) ^ 2
            + (k : ℝ) ^ 2 * P.u ((k : ℝ) ^ 2) (max 0 (min r P.range)) ^ 2))) h1 0 P.range
    refine h2.congr fun k => intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le P.range_pos.le] at hr
    simp only [min_eq_left hr.2, max_eq_right hr.1]
  exact h.congr fun k hk => P.phase_eq_integral hk

/-- **Uniqueness of the continuous phase**: a continuous phase shift that vanishes at high
energies is `phase`. -/
theorem eqOn_phase {δ : ℝ → ℝ} (hc : ContinuousOn δ (Ioi 0))
    (hδ : ∀ k > 0, P.IsPhaseShift k (δ k)) (h0 : Tendsto δ atTop (𝓝 0)) :
    EqOn δ P.phase (Ioi 0) := by
  set f : ℝ → ℝ := fun k => (δ k - P.phase k) / (2 * π) with hf
  have hfc : ContinuousOn f (Ioi 0) := (hc.sub P.continuousOn_phase).div_const _
  have hint : ∀ k > 0, ∃ n : ℤ, f k = n := fun k hk => by
    obtain ⟨n, hn⟩ := IsPhaseShift.eq_add_two_pi_mul P hk (P.phase_isPhaseShift hk) (hδ k hk)
    refine ⟨n, ?_⟩
    simp only [hf, hn]
    field_simp
    ring
  have hconst : ∀ x > (0 : ℝ), ∀ y > (0 : ℝ), f x = f y := by
    intro x hx y hy
    by_contra hne
    wlog hlt : f x < f y generalizing x y
    · exact this y hy x hx (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    obtain ⟨m, hm⟩ := hint x hx
    obtain ⟨n, hn⟩ := hint y hy
    have hmn : m < n := by exact_mod_cast hm ▸ hn ▸ hlt
    have hmn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
    have hsub : uIcc x y ⊆ Ioi 0 := fun z hz => (lt_min hx hy).trans_le hz.1
    obtain ⟨z, hz, hfz⟩ := intermediate_value_uIcc (hfc.mono hsub)
      (show (m : ℝ) + 1 / 2 ∈ uIcc (f x) (f y) by
        rw [uIcc_of_le hlt.le, hm, hn]
        exact ⟨by linarith, by linarith⟩)
    obtain ⟨l, hl⟩ := hint z (hsub hz)
    have h2 : ((2 * l : ℤ) : ℝ) = ((2 * m + 1 : ℤ) : ℝ) := by
      push_cast
      linear_combination 2 * (hfz.symm.trans hl).symm
    have h3 : 2 * l = 2 * m + 1 := by exact_mod_cast h2
    lia
  intro k hk
  have hlim : Tendsto f atTop (𝓝 0) := by
    simpa [hf] using (h0.sub P.tendsto_phase_atTop).div_const (2 * π)
  have : Tendsto f atTop (𝓝 (f k)) := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_gt_atTop 0] with y hy
    exact hconst k hk y hy)
  have h1 := tendsto_nhds_unique this hlim
  have h2 : (δ k - P.phase k) / (2 * π) = 0 := h1
  rw [div_eq_zero_iff, or_iff_left (by positivity : (2 : ℝ) * π ≠ 0), sub_eq_zero] at h2
  exact h2

/-! ### More attraction, larger phase -/

/-- **More attraction, larger phase**: if `U₁ ≤ U₂` everywhere, then `δ₂(k) ≤ δ₁(k)`. -/
theorem phase_le_of_le {P Q : ShortRangePotential} (h : ∀ r, 0 ≤ r → P.U r ≤ Q.U r) {k : ℝ}
    (hk : 0 < k) : Q.phase k ≤ P.phase k := by
  have line : ∀ (c b r : ℝ), HasDerivAt (fun r => c + k * (r - b))
      (k * cos (c + k * (r - b)) ^ 2 + k * sin (c + k * (r - b)) ^ 2) r := fun c b r => by
    rw [← mul_add, cos_sq_add_sin_sq]
    exact (((hasDerivAt_id' r).sub_const b).const_mul k).const_add c
  have cont : ∀ R : ShortRangePotential, Continuous fun r => k - R.extension r / k :=
    fun R => continuous_const.sub (R.continuous_extension.div_const k)
  -- up to the smaller range both angles solve their equations
  set m := min P.range Q.range with hm
  have hm0 : 0 ≤ m := le_min P.range_pos.le Q.range_pos.le
  have first : Q.angle k m ≤ P.angle k m := by
    refine le_of_angle_equations (b := 0) (c := m) (Q.hasDerivAt_angle hk)
      (P.hasDerivAt_angle hk) (cont Q) (fun r hr => ?_) (by simp) m ⟨hm0, le_rfl⟩
    rw [P.extension_of_le (hr.2.le.trans (min_le_left _ _)),
      Q.extension_of_le (hr.2.le.trans (min_le_right _ _))]
    exact sub_le_sub_left (div_le_div_of_nonneg_right (h r hr.1.le) hk.le) _
  rcases le_total P.range Q.range with hr | hr
  · have e : m = P.range := min_eq_left hr
    rw [e] at first
    have := le_of_angle_equations (b := P.range) (c := Q.range) (Q.hasDerivAt_angle hk)
      (line (P.angle k P.range) P.range) (cont Q) (fun r hr => by
        have h1 := h r (P.range_pos.le.trans hr.1.le)
        rw [P.eq_zero r hr.1] at h1
        rw [Q.extension_of_le hr.2.le]
        exact sub_le_self _ (div_nonneg h1 hk.le)) (by simpa using first) Q.range ⟨hr, le_rfl⟩
    rw [phase, phase]
    linarith
  · have e : m = Q.range := min_eq_right hr
    rw [e] at first
    have := le_of_angle_equations (b := Q.range) (c := P.range) (β₁ := fun _ => k)
      (line (Q.angle k Q.range) Q.range) (P.hasDerivAt_angle hk) continuous_const (fun r hr => by
        have h1 := h r (Q.range_pos.le.trans hr.1.le)
        rw [Q.eq_zero r hr.1] at h1
        rw [P.extension_of_le hr.2.le]
        exact le_sub_self_iff _ |>.2 (div_nonpos_of_nonpos_of_nonneg h1 hk.le))
      (by simpa using first) P.range ⟨hr, le_rfl⟩
    rw [phase, phase]
    linarith

end ShortRangePotential

end PhysicsMath.QuantumMechanics.PotentialScattering
