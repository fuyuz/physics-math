module

public import PhysicsMath.ParticlePhysics.FlavourMixing.SolarNeutrinos

/-!
# Solar neutrinos from dense matter

A neutrino produced in dense matter and detected in vacuum. In dense matter the electron neutrino
is the heavier of the two states, and, the levels being followed adiabatically, it arrives as the
heavier state in vacuum: its probability to be found as `ν_e` is `sin² θ`. This is below `1/2` for
`|θ| < π/4`, while oscillations in vacuum give on average at least `1/2`. A survival probability
below `1/2` therefore shows matter effects.

## Physical assumptions
Those of `SolarNeutrinos.lean`: the von Neumann equation with a time-dependent Hamiltonian, and the
Hamiltonian of two flavours in matter with the potential `A`, an input.

## Main results
- `exists_abs_survivalProbability_sub_le_vacuum`: detection in vacuum
- `tendsto_norm_inner_upperState`: in dense matter `ν_e` is the upper state
- `tendsto_averagedSurvival_dense`, `tendsto_interferenceBound_dense`
- `exists_abs_survivalProbability_sub_sin_sq_le`: `|P - sin² θ| ≤ ε + C ħ/T`
- `sin_sq_lt_half_le_averagedSurvival`: the comparison with oscillations in vacuum

## Not covered
Level crossing beyond the adiabatic limit (see `LevelCrossing.lean`), and the profile of the density
of the sun.

## References
- S. J. Parke, *Nonadiabatic level crossing in resonant neutrino oscillations*, Phys. Rev. Lett.
  57, 1275 (1986)
- H. A. Bethe, *Possible explanation of the solar-neutrino puzzle*, Phys. Rev. Lett. 56, 1305
  (1986)
-/

@[expose] public section

open Matrix Complex Filter
open scoped InnerProductSpace Topology

namespace PhysicsMath.ParticlePhysics.FlavourMixing

variable {Δ θ : ℝ} {A : ℝ → ℝ}

/-! ### Detection in vacuum -/

/-- In vacuum, for `Δ > 0`, the mixing angle in matter has the double angle of `θ`. -/
theorem cos_sin_matterAngle_zero (hΔ : 0 < Δ) (θ : ℝ) :
    Real.cos (2 * matterAngle Δ θ 0) = Real.cos (2 * θ) ∧
      Real.sin (2 * matterAngle Δ θ 0) = Real.sin (2 * θ) := by
  set z : ℂ := ((Δ * Real.cos (2 * θ) - 0 : ℝ) : ℂ) + (Δ * Real.sin (2 * θ) : ℝ) * I with hz
  have h2 : 2 * matterAngle Δ θ 0 = arg z := by
    rw [matterAngle, ← hz]
    ring
  have hn : ‖z‖ = Δ := by
    have e : z = (Δ : ℂ) * exp ((2 * θ : ℝ) * I) := by
      rw [hz, exp_mul_I, ← ofReal_cos, ← ofReal_sin, sub_zero]
      push_cast
      ring
    rw [e, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hΔ.le]
  have hc := norm_mul_cos_arg z
  have hs := norm_mul_sin_arg z
  have hre : z.re = Δ * Real.cos (2 * θ) := by
    simp only [hz, sub_zero, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
  have him : z.im = Δ * Real.sin (2 * θ) := by
    simp only [hz, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]
  rw [hn, hre] at hc
  rw [hn, him] at hs
  rw [h2]
  exact ⟨mul_left_cancel₀ hΔ.ne' hc, mul_left_cancel₀ hΔ.ne' hs⟩

/-- **Detection in vacuum**: with `A 1 = 0` and `Δ > 0`, the angle at detection is the vacuum
angle `θ`. -/
theorem exists_abs_survivalProbability_sub_le_vacuum (hΔ : 0 < Δ) (hθ : Real.sin (2 * θ) ≠ 0)
    (hA : ContDiff ℝ 2 A) (h1 : A 1 = 0) :
    ∃ C, 0 ≤ C ∧ ∀ ħ T : ℝ, 0 < ħ → 0 < T →
      |survivalProbability ħ Δ θ A T - averagedSurvival (matterAngle Δ θ (A 0)) θ|
      ≤ interferenceBound (matterAngle Δ θ (A 0)) θ + C * ħ / T := by
  obtain ⟨C, hC, h⟩ := exists_abs_survivalProbability_sub_le (mul_ne_zero hΔ.ne' hθ) hA
  refine ⟨C, hC, fun ħ T hħ hT => ?_⟩
  have e := cos_sin_matterAngle_zero hΔ θ
  have h' := h ħ T hħ hT
  rw [h1] at h'
  simpa only [averagedSurvival, interferenceBound, e.1, e.2] using h'

/-! ### Production in dense matter -/

/-- The cosine and sine of the double angle in dense matter tend to `-1` and `0`. -/
theorem tendsto_cos_sin_matterAngle (Δ θ : ℝ) :
    Tendsto (fun a => Real.cos (2 * matterAngle Δ θ a)) atTop (𝓝 (-1)) ∧
      Tendsto (fun a => Real.sin (2 * matterAngle Δ θ a)) atTop (𝓝 0) := by
  set c := Δ * Real.cos (2 * θ) with hc
  set d := Δ * Real.sin (2 * θ) with hd
  have hu : Tendsto (fun a : ℝ => (a - c)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-c) tendsto_id)
  -- the number with the argument `2 θ_m`, divided by `a - c > 0`
  have hw : Tendsto (fun a : ℝ => (-1 : ℂ) + ((d * (a - c)⁻¹ : ℝ) : ℂ) * I) atTop (𝓝 (-1)) := by
    have h := ((continuous_ofReal.tendsto _).comp (hu.const_mul d)).mul_const I
    simpa using h.const_add (-1 : ℂ)
  have harg : ∀ᶠ a in atTop, 2 * matterAngle Δ θ a
      = arg ((-1 : ℂ) + ((d * (a - c)⁻¹ : ℝ) : ℂ) * I) := by
    filter_upwards [eventually_gt_atTop c] with a ha
    have hpos : 0 < a - c := sub_pos.2 ha
    have e : ((Δ * Real.cos (2 * θ) - a : ℝ) : ℂ) + (Δ * Real.sin (2 * θ) : ℝ) * I
        = ((a - c : ℝ) : ℂ) * ((-1 : ℂ) + ((d * (a - c)⁻¹ : ℝ) : ℂ) * I) := by
      have h0 : ((a - c : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hpos.ne'
      rw [← hc, ← hd]
      push_cast
      have h1 : (a : ℂ) - c ≠ 0 := by rwa [ofReal_sub] at h0
      field_simp
      ring
    rw [matterAngle, e, arg_ofReal_mul hpos]
    ring
  have hn : Tendsto (fun a : ℝ => ‖(-1 : ℂ) + ((d * (a - c)⁻¹ : ℝ) : ℂ) * I‖) atTop (𝓝 1) := by
    simpa using hw.norm
  have hne : ∀ a : ℝ, (-1 : ℂ) + ((d * (a - c)⁻¹ : ℝ) : ℂ) * I ≠ 0 := fun a h => by
    have := congrArg re h
    simp at this
  constructor
  · have h := ((continuous_re.tendsto _).comp hw).div hn one_ne_zero
    rw [neg_re, one_re, div_one] at h
    refine h.congr' ?_
    filter_upwards [harg] with a ha
    rw [ha, cos_arg (hne a)]
    rfl
  · have h := ((continuous_im.tendsto _).comp hw).div hn one_ne_zero
    rw [neg_im, one_im, neg_zero, zero_div] at h
    refine h.congr' ?_
    filter_upwards [harg] with a ha
    rw [ha, sin_arg]
    rfl

/-- **In dense matter the electron neutrino is the upper state**: `|⟨ν_e, n_upper⟩|² → 1`. -/
theorem tendsto_norm_inner_upperState (Δ θ : ℝ) :
    Tendsto (fun a => ‖⟪(EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 2)),
      upperState (matterAngle Δ θ a)⟫_ℂ‖ ^ 2) atTop (𝓝 1) := by
  have h := ((tendsto_cos_sin_matterAngle Δ θ).1.const_sub 1).div_const 2
  rw [sub_neg_eq_add, one_add_one_eq_two, div_self two_ne_zero] at h
  refine h.congr fun a => ?_
  rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  simp only [upperState, cons_val_zero]
  rw [norm_real, Real.norm_eq_abs, sq_abs, Real.sin_sq_eq_half_sub]
  ring

/-- **Production in dense matter**: the probability without interference tends to `sin² θ`. -/
theorem tendsto_averagedSurvival_dense (Δ θ : ℝ) :
    Tendsto (fun a => averagedSurvival (matterAngle Δ θ a) θ) atTop (𝓝 (Real.sin θ ^ 2)) := by
  have h := (((tendsto_cos_sin_matterAngle Δ θ).1.mul_const (Real.cos (2 * θ))).const_add
    1).div_const 2
  have e : (1 + -1 * Real.cos (2 * θ)) / 2 = Real.sin θ ^ 2 := by
    rw [Real.sin_sq_eq_half_sub]
    ring
  rwa [e] at h

/-- In dense matter the interference disappears. -/
theorem tendsto_interferenceBound_dense (Δ θ : ℝ) :
    Tendsto (fun a => interferenceBound (matterAngle Δ θ a) θ) atTop (𝓝 0) := by
  have h := (((tendsto_cos_sin_matterAngle Δ θ).2.mul_const (Real.sin (2 * θ))).abs).div_const 2
  rwa [zero_mul, abs_zero, zero_div] at h

/-- **An electron neutrino from dense matter arrives with the probability `sin² θ`**: for every
`ε > 0` there is a potential `a₀` such that for every profile that starts above `a₀` and ends in
vacuum, `|P - sin² θ| ≤ ε + C ħ/T`. -/
theorem exists_abs_survivalProbability_sub_sin_sq_le (hΔ : 0 < Δ) (hθ : Real.sin (2 * θ) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a₀, ∀ A : ℝ → ℝ, ContDiff ℝ 2 A → a₀ ≤ A 0 → A 1 = 0 →
      ∃ C, 0 ≤ C ∧ ∀ ħ T : ℝ, 0 < ħ → 0 < T →
        |survivalProbability ħ Δ θ A T - Real.sin θ ^ 2| ≤ ε + C * ħ / T := by
  have h := ((((tendsto_averagedSurvival_dense Δ θ).sub_const (Real.sin θ ^ 2)).abs).add
    (tendsto_interferenceBound_dense Δ θ))
  rw [sub_self, abs_zero, add_zero] at h
  obtain ⟨a₀, ha₀⟩ := eventually_atTop.1 (h.eventually_le_const hε)
  refine ⟨a₀, fun A hA h0 h1 => ?_⟩
  obtain ⟨C, hC, hP⟩ := exists_abs_survivalProbability_sub_le_vacuum hΔ hθ hA h1
  refine ⟨C, hC, fun ħ T hħ hT => ?_⟩
  refine (abs_sub_le _ (averagedSurvival (matterAngle Δ θ (A 0)) θ) _).trans ?_
  have h2 := hP ħ T hħ hT
  have h3 := ha₀ (A 0) h0
  linarith

/-- **Matter effects**: for `|θ| < π/4`, the value `sin² θ` of production in dense matter is below
`1/2`, while without matter the probability without interference, `1 - sin² 2θ/2`, is at least
`1/2`. -/
theorem sin_sq_lt_half_le_averagedSurvival (hθ : |θ| < Real.pi / 4) :
    Real.sin θ ^ 2 < 1 / 2 ∧ 1 / 2 ≤ averagedSurvival θ θ ∧
      averagedSurvival θ θ = 1 - Real.sin (2 * θ) ^ 2 / 2 := by
  have h := abs_lt.1 hθ
  have hc : 0 < Real.cos (2 * θ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1], by linarith [h.2]⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.sin_sq_eq_half_sub]
    linarith
  · unfold averagedSurvival
    linarith [mul_self_nonneg (Real.cos (2 * θ))]
  · rw [averagedSurvival, ← sq, Real.cos_sq']
    ring

end PhysicsMath.ParticlePhysics.FlavourMixing
