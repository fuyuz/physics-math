module

public import PhysicsMath.Electromagnetism.Cherenkov.Mode
public import PhysicsMath.Mathematics.ModifiedBesselZero

/-!
# Below the threshold: no radiation

For `v n < 1` the radial wave number is imaginary, `s² = -κ²`. The field of the charge is
`ψ = (q/2π) K₀(κρ)`; it is the only mode with `E_z → 0` at infinity up to a factor, which the
charge fixes. It decays exponentially and carries no energy through any cylinder.

## Physical assumptions
As in `Mode.lean`; the source is the charge on the axis: the current through a small circle is
`2πρ B_φ → q`.

## Main results
- `isCherenkovMode_subluminal`, `tendsto_source`
- `radialEnergy_subluminal`, `norm_subluminal_le`
- `eq_macdonald_of_tendsto`

## References
- I. M. Frank, I. E. Tamm, *Coherent Visible Radiation of Fast Electrons Passing Through Matter*, C.
  R. Acad. Sci. URSS **14**, 109 (1937)
- J. D. Jackson, *Classical Electrodynamics*
-/

@[expose] public section

open Filter Set Complex PhysicsMath.Mathematics
open scoped Real Topology

namespace PhysicsMath.Electromagnetism.Cherenkov

variable {n v ω q κ ρ : ℝ} {ψ ψ' : ℝ → ℂ}

/-- The amplitude `ψ(ρ) = (q/2π) K₀(κρ)` below the threshold. -/
noncomputable def subluminalWave (q κ ρ : ℝ) : ℂ :=
  (q / (2 * π) * macdonaldIm 0 (κ * ρ) : ℝ)

/-- Its derivative, `-(q/2π) κ K₁(κρ)`. -/
noncomputable def subluminalWaveDeriv (q κ ρ : ℝ) : ℂ :=
  (q / (2 * π) * (-(κ * macdonaldMoment 0 1 (κ * ρ))) : ℝ)

theorem hasDerivAt_subluminalWave (hκ : 0 < κ) (hρ : 0 < ρ) :
    HasDerivAt (subluminalWave q κ) (subluminalWaveDeriv q κ ρ) ρ := by
  have h := (hasDerivAt_macdonaldIm 0 (mul_pos hκ hρ)).comp ρ ((hasDerivAt_id' ρ).const_mul κ)
  refine ((h.const_mul (q / (2 * π))).ofReal_comp).congr_deriv ?_
  rw [subluminalWaveDeriv]
  congr 1
  ring

/-- The wave solves Bessel's equation with `s² = -κ²`. -/
theorem hasDerivAt_subluminalWaveDeriv (hκ : 0 < κ) (hρ : 0 < ρ) :
    HasDerivAt (subluminalWaveDeriv q κ)
      (-subluminalWaveDeriv q κ ρ / ρ - (-κ ^ 2 : ℝ) * subluminalWave q κ ρ) ρ := by
  have hx := mul_pos hκ hρ
  have h := (hasDerivAt_macdonaldMoment 0 1 hx).comp ρ ((hasDerivAt_id' ρ).const_mul κ)
  refine (((h.const_mul κ).neg.const_mul (q / (2 * π))).ofReal_comp).congr_deriv ?_
  have h0 := macdonaldIm_ode 0 hx
  rw [zero_pow two_ne_zero, zero_div, zero_sub] at h0
  have h2 : macdonaldMoment 0 2 (κ * ρ)
      = macdonaldIm 0 (κ * ρ) + macdonaldMoment 0 1 (κ * ρ) / (κ * ρ) := by
    rw [neg_div] at h0
    linear_combination h0
  rw [subluminalWaveDeriv, subluminalWave, h2]
  have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have := hρ.ne'
  have := hκ.ne'
  push_cast
  field_simp
  ring

/-- **The field below the threshold** is a mode of Maxwell's equations. -/
theorem isCherenkovMode_subluminal (hn : n ≠ 0) (hω : ω ≠ 0) (hκ : 0 < κ)
    (hκ2 : radialWaveNumberSq n v ω = -κ ^ 2) :
    IsCherenkovMode n v ω (fun ρ => -((ω / v : ℝ) * subluminalWaveDeriv q κ ρ) / (ω * n ^ 2))
      (fun ρ => I * radialWaveNumberSq n v ω * subluminalWave q κ ρ / (ω * n ^ 2))
      fun ρ => -subluminalWaveDeriv q κ ρ :=
  isCherenkovMode_of_bessel hn hω (fun _ hρ => hasDerivAt_subluminalWave hκ hρ) fun _ hρ => by
    rw [hκ2]
    exact hasDerivAt_subluminalWaveDeriv hκ hρ

/-- **The source is the charge `q`**: `2πρ B → q` at the axis. -/
theorem tendsto_source (hκ : 0 < κ) :
    Tendsto (fun ρ : ℝ => 2 * π * ρ * -subluminalWaveDeriv q κ ρ) (𝓝[>] 0) (𝓝 (q : ℂ)) := by
  have h0 : Tendsto (fun ρ => κ * ρ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun ρ : ℝ => κ * ρ) (𝓝 0) (𝓝 (κ * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ using mul_pos hκ hρ
  have h1 := ((tendsto_mul_macdonaldMoment_one.comp h0).const_mul q).ofReal
  rw [mul_one] at h1
  refine h1.congr fun ρ => ?_
  rw [subluminalWaveDeriv, Function.comp_apply]
  have := Real.pi_ne_zero
  have e : q * (κ * ρ * macdonaldMoment 0 1 (κ * ρ))
      = 2 * π * ρ * -(q / (2 * π) * (-(κ * macdonaldMoment 0 1 (κ * ρ)))) := by
    field_simp
  rw [e]
  push_cast
  ring

/-- **No energy is radiated**: the flux through every cylinder vanishes. -/
theorem radialEnergy_subluminal (n ω s q κ ρ : ℝ) :
    radialEnergy (fun ρ => I * (s ^ 2 : ℝ) * subluminalWave q κ ρ / (ω * n ^ 2))
      (fun ρ => -subluminalWaveDeriv q κ ρ) ρ = 0 := by
  rw [radialEnergy_eq]
  have : (starRingEnd ℂ (subluminalWave q κ ρ) * subluminalWaveDeriv q κ ρ).im = 0 := by
    rw [subluminalWave, subluminalWaveDeriv, conj_ofReal, ← ofReal_mul, ofReal_im]
  rw [this, mul_zero, mul_zero]

/-- **The field decays exponentially** with the distance from the path. -/
theorem norm_subluminal_le (hκρ : 1 ≤ κ * ρ) :
    ‖subluminalWave q κ ρ‖
      ≤ |q| / (2 * π) * macdonaldIm 0 1 * Real.exp (-(κ * ρ - 1)) := by
  have h0 : 0 < κ * ρ := one_pos.trans_le hκρ
  rw [subluminalWave, norm_real, Real.norm_eq_abs, abs_mul, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_of_pos (macdonaldIm_zero_pos h0),
    mul_assoc (|q| / (2 * π))]
  exact mul_le_mul_of_nonneg_left (macdonaldIm_zero_le hκρ) (by positivity)

/-- **The solutions that vanish far away** are the multiples of `K₀(κρ)`. -/
theorem eq_macdonald_of_tendsto (hκ : 0 < κ) (h : ∀ ρ : ℝ, 0 < ρ → HasDerivAt ψ (ψ' ρ) ρ)
    (h' : ∀ ρ : ℝ, 0 < ρ → HasDerivAt ψ' (-ψ' ρ / ρ - (-κ ^ 2 : ℝ) * ψ ρ) ρ)
    (hlim : Tendsto ψ atTop (𝓝 0)) :
    ∃ c : ℂ, ∀ ρ : ℝ, 0 < ρ → ψ ρ = c * macdonaldIm 0 (κ * ρ) := by
  -- the real and the imaginary part solve the equation of order zero in `x = κρ`
  have key : ∀ L : ℂ →L[ℝ] ℝ, ∀ x : ℝ, 0 < x →
      L (ψ (x / κ)) = L (ψ (1 / κ)) / macdonaldIm 0 1 * macdonaldIm 0 x := by
    intro L
    have hdiv : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x / κ) κ⁻¹ x := fun x => by
      simpa only [one_div] using (hasDerivAt_id' x).div_const κ
    refine eq_const_mul_macdonald_of_tendsto (f := fun x => L (ψ (x / κ)))
      (f' := fun x => L (ψ' (x / κ)) / κ) (fun x hx => ?_) (fun x hx => ?_) ?_
    · refine (L.hasFDerivAt.comp_hasDerivAt x ((h _ (div_pos hx hκ)).scomp x
        (hdiv x))).congr_deriv ?_
      rw [map_smul, smul_eq_mul, inv_mul_eq_div]
    · refine ((L.hasFDerivAt.comp_hasDerivAt x ((h' _ (div_pos hx hκ)).scomp x
        (hdiv x))).div_const κ).congr_deriv ?_
      have e : -ψ' (x / κ) / ((x / κ : ℝ) : ℂ) - ((-κ ^ 2 : ℝ) : ℂ) * ψ (x / κ)
          = (-(κ / x) : ℝ) • ψ' (x / κ) + (κ ^ 2 : ℝ) • ψ (x / κ) := by
        have : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
        have : (κ : ℂ) ≠ 0 := ofReal_ne_zero.2 hκ.ne'
        simp only [real_smul]
        push_cast
        field_simp
        ring
      rw [e, map_smul, map_add, map_smul, map_smul]
      simp only [smul_eq_mul]
      have := hx.ne'
      have := hκ.ne'
      field_simp
      ring
    · have h1 := (L.continuous.tendsto 0).comp
        (hlim.comp (tendsto_id.atTop_div_const hκ))
      rwa [map_zero] at h1
  refine ⟨ψ (1 / κ) / macdonaldIm 0 1, fun ρ hρ => ?_⟩
  have h1 := key reCLM (κ * ρ) (mul_pos hκ hρ)
  have h2 := key imCLM (κ * ρ) (mul_pos hκ hρ)
  rw [mul_div_cancel_left₀ _ hκ.ne'] at h1 h2
  simp only [reCLM_apply] at h1
  simp only [imCLM_apply] at h2
  apply Complex.ext
  · rw [re_mul_ofReal, div_ofReal_re, h1]
  · rw [im_mul_ofReal, div_ofReal_im, h2]

end PhysicsMath.Electromagnetism.Cherenkov
