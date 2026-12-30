module

public import PhysicsMath.Electromagnetism.Cherenkov.Mode
public import PhysicsMath.Mathematics.OutgoingCylinderWave

/-!
# The outgoing wave of a charge faster than light in a medium, and the formula of Frank and Tamm

For `v n > 1` the radial amplitude `ψ(ρ) = (q/2π) Ψ(sρ)/(1 - i)`, with the outgoing solution `Ψ`
of Bessel's equation, has the charge `q` as its source, `2πρ B_φ → q`. It is the only solution
with this source that is outgoing at infinity. Its far amplitude `a` has `|a|² = q²/(8πs)`, and
the energy that passes a cylinder, per length of the path and per frequency, is
`(q²/4π) ω (1 - 1/(v² n²))`.

## Physical assumptions
As in `Mode.lean`. The system is described by its source, the current `q` through a small circle
about the path, and by the choice of the **outgoing solution**: there is no incoming wave.

## Main results
- `isCherenkovMode_outgoing`, `tendsto_source_outgoing`, `tendsto_outgoingWave`
- `eq_outgoingWave`: uniqueness
- `normSq_amplitude`, `frank_tamm`

## References
- I. M. Frank, I. E. Tamm, *Coherent Visible Radiation of Fast Electrons Passing Through Matter*,
  C. R. Acad. Sci. URSS **14**, 109 (1937)
- J. D. Jackson, *Classical Electrodynamics*
-/

@[expose] public section

open Filter Complex PhysicsMath.Mathematics
open scoped Real Topology ComplexConjugate

namespace PhysicsMath.Electromagnetism.Cherenkov

variable {n v ω q s ρ : ℝ} {ψ ψ' : ℝ → ℂ} {a : ℂ}

/-- The outgoing amplitude `ψ(ρ) = (q/2π) Ψ(sρ)/(1 - i)`. -/
noncomputable def outgoingWave (q s ρ : ℝ) : ℂ :=
  q / (2 * π) * cylinderWave (s * ρ) / (1 - I)

/-- Its derivative. -/
noncomputable def outgoingWaveDeriv (q s ρ : ℝ) : ℂ :=
  q / (2 * π) * (s * cylinderWaveDeriv (s * ρ)) / (1 - I)

/-- The far amplitude of `outgoingWave`. -/
noncomputable def outgoingAmplitude (q s : ℝ) : ℂ :=
  q / (2 * π) * (√π / √s : ℝ) / (1 - I)

private theorem one_sub_I_ne_zero : (1 : ℂ) - I ≠ 0 := fun h => by
  simpa using congrArg Complex.re h

theorem hasDerivAt_outgoingWave (hs : 0 < s) (hρ : 0 < ρ) :
    HasDerivAt (outgoingWave q s) (outgoingWaveDeriv q s ρ) ρ := by
  have h := (hasDerivAt_cylinderWave (mul_pos hs hρ)).scomp ρ ((hasDerivAt_id' ρ).const_mul s)
  refine ((h.const_mul ((q : ℂ) / (2 * π))).div_const (1 - I)).congr_deriv ?_
  rw [outgoingWaveDeriv, mul_one, real_smul]

/-- The outgoing amplitude solves Bessel's equation. -/
theorem hasDerivAt_outgoingWaveDeriv (hs : 0 < s) (hρ : 0 < ρ) :
    HasDerivAt (outgoingWaveDeriv q s)
      (-outgoingWaveDeriv q s ρ / ρ - (s ^ 2 : ℝ) * outgoingWave q s ρ) ρ := by
  have h := (hasDerivAt_cylinderWaveDeriv (mul_pos hs hρ)).scomp ρ
    ((hasDerivAt_id' ρ).const_mul s)
  refine (((h.const_mul (s : ℂ)).const_mul ((q : ℂ) / (2 * π))).div_const (1 - I)).congr_deriv ?_
  have : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have := one_sub_I_ne_zero
  rw [outgoingWaveDeriv, outgoingWave, mul_one, real_smul]
  push_cast
  field_simp

/-- **The field of the charge** is a mode of Maxwell's equations. -/
theorem isCherenkovMode_outgoing (hn : n ≠ 0) (hω : ω ≠ 0) (hs : 0 < s)
    (hs2 : s ^ 2 = radialWaveNumberSq n v ω) :
    IsCherenkovMode n v ω (fun ρ => -((ω / v : ℝ) * outgoingWaveDeriv q s ρ) / (ω * n ^ 2))
      (fun ρ => I * radialWaveNumberSq n v ω * outgoingWave q s ρ / (ω * n ^ 2))
      fun ρ => -outgoingWaveDeriv q s ρ :=
  isCherenkovMode_of_bessel hn hω (fun _ hρ => hasDerivAt_outgoingWave hs hρ) fun _ hρ => by
    rw [← hs2]
    exact hasDerivAt_outgoingWaveDeriv hs hρ

/-- **The source is the charge `q`**: `2πρ B → q` at the axis. -/
theorem tendsto_source_outgoing (hs : 0 < s) :
    Tendsto (fun ρ : ℝ => 2 * π * ρ * -outgoingWaveDeriv q s ρ) (𝓝[>] 0) (𝓝 (q : ℂ)) := by
  have h0 : Tendsto (fun ρ => s * ρ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun ρ : ℝ => s * ρ) (𝓝 0) (𝓝 (s * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ using mul_pos hs hρ
  have h1 := (tendsto_mul_cylinderWaveDeriv.comp h0).const_mul (-(q : ℂ) / (1 - I))
  have e : -(q : ℂ) / (1 - I) * (-1 + I) = q := by
    have := one_sub_I_ne_zero
    field_simp
    ring
  rw [e] at h1
  refine h1.congr fun ρ => ?_
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have := one_sub_I_ne_zero
  rw [Function.comp_apply, outgoingWaveDeriv]
  push_cast
  field_simp

private theorem tendsto_mul_atTop (hs : 0 < s) : Tendsto (fun ρ => s * ρ) atTop atTop :=
  tendsto_id.const_mul_atTop hs

/-- **The wave is outgoing**: `√ρ ψ e^{-isρ} → a` and `√ρ ψ' e^{-isρ} → isa`. -/
theorem tendsto_outgoingWave (hs : 0 < s) :
    Tendsto (fun ρ => (√ρ : ℂ) * outgoingWave q s ρ * cexp (-(I * s * ρ))) atTop
        (𝓝 (outgoingAmplitude q s)) ∧
      Tendsto (fun ρ => (√ρ : ℂ) * outgoingWaveDeriv q s ρ * cexp (-(I * s * ρ))) atTop
        (𝓝 (I * s * outgoingAmplitude q s)) := by
  have hs' : (√s : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hs).ne'
  have := one_sub_I_ne_zero
  have e1 : ∀ ρ : ℝ, (√(s * ρ) : ℂ) = √s * √ρ := fun ρ => by
    rw [Real.sqrt_mul hs.le, ofReal_mul]
  have e2 : ∀ ρ : ℝ, I * ((s * ρ : ℝ) : ℂ) = I * s * ρ := fun ρ => by
    push_cast
    ring
  constructor
  · have h := (tendsto_cylinderWave_atTop.comp (tendsto_mul_atTop hs)).const_mul
      ((q : ℂ) / (2 * π) / (1 - I) / √s)
    have e : (q : ℂ) / (2 * π) / (1 - I) / √s * √π = outgoingAmplitude q s := by
      rw [outgoingAmplitude]
      push_cast
      ring
    rw [e] at h
    refine h.congr fun ρ => ?_
    rw [Function.comp_apply, e1, e2, outgoingWave]
    field_simp
  · have h := (tendsto_cylinderWaveDeriv_atTop.comp (tendsto_mul_atTop hs)).const_mul
      ((q : ℂ) / (2 * π) / (1 - I) * s / √s)
    have e : (q : ℂ) / (2 * π) / (1 - I) * s / √s * (I * √π) = I * s * outgoingAmplitude q s := by
      rw [outgoingAmplitude]
      push_cast
      ring
    rw [e] at h
    refine h.congr fun ρ => ?_
    rw [Function.comp_apply, e1, e2, outgoingWaveDeriv]
    field_simp

/-- **The square of the far amplitude** is `q²/(8πs)`. -/
theorem normSq_outgoingAmplitude (hs : 0 < s) :
    normSq (outgoingAmplitude q s) = q ^ 2 / (8 * π * s) := by
  have h1 : normSq (1 - I) = 2 := by
    rw [normSq_apply]
    norm_num
  have e : outgoingAmplitude q s = ((q / (2 * π) * (√π / √s) : ℝ) : ℂ) / (1 - I) := by
    rw [outgoingAmplitude]
    push_cast
    ring
  rw [e, normSq_div, normSq_ofReal, h1, ← sq, mul_pow, div_pow √π, Real.sq_sqrt Real.pi_pos.le,
    Real.sq_sqrt hs.le]
  have := Real.pi_ne_zero
  have := hs.ne'
  field_simp
  ring

/-- Two solutions of Bessel's equation that both have the outgoing form at infinity have a
vanishing Wronskian: `ρ (ψ Φ' - ψ' Φ)` is constant and tends to zero. -/
private theorem wronskian_eq_zero_of_outgoing {Φ Φ' : ℝ → ℂ} {b : ℂ}
    (h : ∀ ρ : ℝ, 0 < ρ → HasDerivAt ψ (ψ' ρ) ρ)
    (h' : ∀ ρ : ℝ, 0 < ρ → HasDerivAt ψ' (-ψ' ρ / ρ - (s ^ 2 : ℝ) * ψ ρ) ρ)
    (hd : ∀ ρ : ℝ, 0 < ρ → HasDerivAt Φ (Φ' ρ) ρ)
    (hd' : ∀ ρ : ℝ, 0 < ρ → HasDerivAt Φ' (-Φ' ρ / ρ - (s ^ 2 : ℝ) * Φ ρ) ρ)
    (ha : Tendsto (fun ρ => (√ρ : ℂ) * ψ ρ * cexp (-(I * s * ρ))) atTop (𝓝 a))
    (ha' : Tendsto (fun ρ => (√ρ : ℂ) * ψ' ρ * cexp (-(I * s * ρ))) atTop (𝓝 (I * s * a)))
    (hb : Tendsto (fun ρ => (√ρ : ℂ) * Φ ρ * cexp (-(I * s * ρ))) atTop (𝓝 b))
    (hb' : Tendsto (fun ρ => (√ρ : ℂ) * Φ' ρ * cexp (-(I * s * ρ))) atTop (𝓝 (I * s * b))) :
    ∀ r : ℝ, 0 < r → ψ r * Φ' r - ψ' r * Φ r = 0 := by
  set W : ℝ → ℂ := fun r => (r : ℂ) * (ψ r * Φ' r - ψ' r * Φ r) with hW
  have hWd : ∀ r : ℝ, 0 < r → HasDerivAt W 0 r := by
    intro r hr
    have h1 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 r := by
      simpa using (hasDerivAt_id r).ofReal_comp
    refine (h1.mul (((h r hr).mul (hd' r hr)).sub ((h' r hr).mul (hd r hr)))).congr_deriv ?_
    have : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
    simp only [Pi.sub_apply, Pi.mul_apply]
    field_simp
    ring
  intro r hr
  have hW0 : W r = 0 := by
    have hconst : ∀ t : ℝ, 0 < t → W t = W r := fun t ht =>
      isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
        (fun x hx => (hWd x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => (hWd x hx).deriv) ht hr
    have hbr := (ha.mul hb').sub (ha'.mul hb)
    have e : a * (I * s * b) - I * s * a * b = 0 := by ring
    rw [e] at hbr
    have h0 : Tendsto W atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using hbr.norm)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have h1 : (√t : ℂ) * (√t : ℂ) = t := by rw [← ofReal_mul, Real.mul_self_sqrt ht]
      have h2 : ‖cexp (-(I * s * t))‖ = 1 := by
        rw [show -(I * s * t) = ((-(s * t) : ℝ) : ℂ) * I by push_cast; ring,
          norm_exp_ofReal_mul_I]
      have e2 : √t * ψ t * cexp (-(I * s * t)) * (√t * Φ' t * cexp (-(I * s * t)))
            - √t * ψ' t * cexp (-(I * s * t)) * (√t * Φ t * cexp (-(I * s * t)))
          = W t * cexp (-(I * s * t)) ^ 2 := by
        simp only [hW]
        rw [← h1]
        ring
      rw [e2, norm_mul (W t), norm_pow, h2, one_pow, mul_one]
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h0
    filter_upwards [eventually_gt_atTop 0] with t ht using (hconst t ht).symm
  exact (mul_eq_zero.1 hW0).resolve_left (ofReal_ne_zero.2 hr.ne')

/-- **Uniqueness**: a solution of Bessel's equation with the source `q` and the outgoing form at
infinity is `outgoingWave q s`. -/
theorem eq_outgoingWave (hs : 0 < s) (h : ∀ ρ : ℝ, 0 < ρ → HasDerivAt ψ (ψ' ρ) ρ)
    (h' : ∀ ρ : ℝ, 0 < ρ → HasDerivAt ψ' (-ψ' ρ / ρ - (s ^ 2 : ℝ) * ψ ρ) ρ)
    (hsrc : Tendsto (fun ρ : ℝ => 2 * π * ρ * -ψ' ρ) (𝓝[>] 0) (𝓝 (q : ℂ)))
    (ha : Tendsto (fun ρ => (√ρ : ℂ) * ψ ρ * cexp (-(I * s * ρ))) atTop (𝓝 a))
    (ha' : Tendsto (fun ρ => (√ρ : ℂ) * ψ' ρ * cexp (-(I * s * ρ))) atTop (𝓝 (I * s * a)))
    (hρ : 0 < ρ) : ψ ρ = outgoingWave q s ρ ∧ ψ' ρ = outgoingWaveDeriv q s ρ := by
  -- compare with the wave of a unit charge, which has no zeros
  set Φ := outgoingWave 1 s with hΦ
  set Φ' := outgoingWaveDeriv 1 s with hΦ'
  have hd : ∀ r : ℝ, 0 < r → HasDerivAt Φ (Φ' r) r := fun r hr => hasDerivAt_outgoingWave hs hr
  have hd' : ∀ r : ℝ, 0 < r → HasDerivAt Φ' (-Φ' r / r - (s ^ 2 : ℝ) * Φ r) r :=
    fun r hr => hasDerivAt_outgoingWaveDeriv hs hr
  obtain ⟨hb, hb'⟩ := tendsto_outgoingWave (q := 1) hs
  have hne : ∀ r : ℝ, 0 < r → Φ r ≠ 0 := by
    intro r hr h0
    have h1 := radialEnergy_eq_normSq (n := 1) (ω := 1) hd hd' hb hb' hr
    rw [radialEnergy_eq, h0, map_zero, zero_mul, zero_im, mul_zero, mul_zero,
      normSq_outgoingAmplitude hs] at h1
    have : (0 : ℝ) < 2 * s ^ 2 / (1 * 1 ^ 2) * (s * (1 ^ 2 / (8 * π * s))) := by positivity
    exact this.ne h1
  have hW0 := wronskian_eq_zero_of_outgoing h h' hd hd' ha ha' hb hb'
  -- hence `ψ` is a multiple of `Φ`
  have hquot : ∀ r : ℝ, 0 < r → HasDerivAt (fun r => ψ r / Φ r) 0 r := by
    intro r hr
    refine ((h r hr).div (hd r hr) (hne r hr)).congr_deriv ?_
    have h0 := hW0 r hr
    rw [div_eq_zero_iff]
    exact Or.inl (by linear_combination -h0)
  set c : ℂ := ψ 1 / Φ 1 with hc
  have hψ : ∀ r : ℝ, 0 < r → ψ r = c * Φ r := by
    intro r hr
    have := isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
      (fun x hx => (hquot x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hquot x hx).deriv) hr (Set.mem_Ioi.2 one_pos)
    rw [hc, ← this, div_mul_cancel₀ _ (hne r hr)]
  have hψ' : ∀ r : ℝ, 0 < r → ψ' r = c * Φ' r := by
    intro r hr
    refine (h r hr).unique (((hd r hr).const_mul c).congr_of_eventuallyEq ?_)
    filter_upwards [Ioi_mem_nhds hr] with t ht using hψ t ht
  -- the source fixes the factor
  have hcq : c = q := by
    have h1 := (tendsto_source_outgoing (q := 1) hs).const_mul c
    rw [ofReal_one, mul_one] at h1
    refine tendsto_nhds_unique (h1.congr' ?_) hsrc
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [hψ' r hr, hΦ']
    ring
  have hlin : outgoingWave q s ρ = q * Φ ρ ∧ outgoingWaveDeriv q s ρ = q * Φ' ρ := by
    simp only [hΦ, hΦ', outgoingWave, outgoingWaveDeriv, ofReal_one]
    constructor <;> ring
  rw [hlin.1, hlin.2, ← hcq]
  exact ⟨hψ ρ hρ, hψ' ρ hρ⟩

/-- The far amplitude of an outgoing solution with the source `q` has `|a|² = q²/(8πs)`. -/
theorem normSq_amplitude (hs : 0 < s) (h : ∀ ρ : ℝ, 0 < ρ → HasDerivAt ψ (ψ' ρ) ρ)
    (h' : ∀ ρ : ℝ, 0 < ρ → HasDerivAt ψ' (-ψ' ρ / ρ - (s ^ 2 : ℝ) * ψ ρ) ρ)
    (hsrc : Tendsto (fun ρ : ℝ => 2 * π * ρ * -ψ' ρ) (𝓝[>] 0) (𝓝 (q : ℂ)))
    (ha : Tendsto (fun ρ => (√ρ : ℂ) * ψ ρ * cexp (-(I * s * ρ))) atTop (𝓝 a))
    (ha' : Tendsto (fun ρ => (√ρ : ℂ) * ψ' ρ * cexp (-(I * s * ρ))) atTop (𝓝 (I * s * a))) :
    normSq a = q ^ 2 / (8 * π * s) := by
  have e : a = outgoingAmplitude q s := by
    refine tendsto_nhds_unique (ha.congr' ?_) (tendsto_outgoingWave hs).1
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [(eq_outgoingWave hs h h' hsrc ha ha' hr).1]
  rw [e, normSq_outgoingAmplitude hs]

/-- **The formula of Frank and Tamm.** For `v n > 1` let `ψ` solve Bessel's equation with the
charge `q` as its source and the outgoing form at infinity. Then the energy through every
cylinder, per length and per frequency, is `(q²/4π) ω (1 - 1/(v² n²))`. -/
theorem frank_tamm (hn : n ≠ 0) (hv : v ≠ 0) (hω : ω ≠ 0) (hs : 0 < s)
    (hs2 : s ^ 2 = radialWaveNumberSq n v ω)
    (h : ∀ ρ : ℝ, 0 < ρ → HasDerivAt ψ (ψ' ρ) ρ)
    (h' : ∀ ρ : ℝ, 0 < ρ → HasDerivAt ψ' (-ψ' ρ / ρ - (s ^ 2 : ℝ) * ψ ρ) ρ)
    (hsrc : Tendsto (fun ρ : ℝ => 2 * π * ρ * -ψ' ρ) (𝓝[>] 0) (𝓝 (q : ℂ)))
    (ha : Tendsto (fun ρ => (√ρ : ℂ) * ψ ρ * cexp (-(I * s * ρ))) atTop (𝓝 a))
    (ha' : Tendsto (fun ρ => (√ρ : ℂ) * ψ' ρ * cexp (-(I * s * ρ))) atTop (𝓝 (I * s * a)))
    (hρ : 0 < ρ) :
    radialEnergy (fun ρ => I * (s ^ 2 : ℝ) * ψ ρ / (ω * n ^ 2)) (fun ρ => -ψ' ρ) ρ
      = q ^ 2 / (4 * π) * ω * (1 - 1 / (v ^ 2 * n ^ 2)) := by
  rw [radialEnergy_eq_normSq h h' ha ha' hρ, normSq_amplitude hs h h' hsrc ha ha', hs2,
    radialWaveNumberSq]
  have := Real.pi_ne_zero
  have := hs.ne'
  field_simp
  ring

end PhysicsMath.Electromagnetism.Cherenkov
