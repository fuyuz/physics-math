module

public import PhysicsMath.Electromagnetism.EquivalentPhotons.Impulse

/-!
# The field of a fast charge as a stream of photons

The pulse of the field across the path of a charge at the distance `b` has the Fourier transform
`(q/2πbβ) g(ωb/γβ)`, where `g(ξ) = ∫₀^∞ cos(ξu) (1 + u²)^(-3/2) du`. For a charge that moves
almost with the speed of light the pulse passes like a flash of light, and the energy per area and
frequency, `(1/π) |Ẽ(ω)|²`, divided by `ω`, counts photons. Their number per interval of `ω`,
beyond the distance `b₁`, is

`n(ω) = (2Z²α/(πωβ²)) ∫_{ωb₁/γβ}^∞ g(ξ)² dξ/ξ`,

and `ω n(ω)/ln(γ/ωb₁) → 2Z²α/π` for `γ → ∞` (Fermi, Weizsäcker, Williams).

## Physical assumptions
The field of a charge in uniform motion (`Impulse.lean`). Approximations that describe the method
of equivalent photons: the pulse is replaced by a wave that runs with the charge, so that only the
field across the path counts and the energy per area and interval of the angular frequency
`ω > 0` is `(1/π) |Ẽ_⊥(ω)|²` (Heaviside–Lorentz, `c = 1`); the number of photons is this energy
divided by `ω`; distances below `b₁`, where the charge and its target are not points, are left
out. The distance `b₁` is not derived.

## Main definitions
- `transverseSpectrum`: `Ẽ_⊥(ω)`
- `equivalentPhotonDensity`: `n(ω)`

## Main results
- `transverseSpectrum_eq`
- `equivalentPhotonDensity_eq`
- `tendsto_equivalentPhotonDensity`: **the logarithm of Weizsäcker and Williams**

## Not covered
The longitudinal part; the energy flux of the pulse is not derived from the Poynting vector. (That
`g(ξ) = ξ K₁(ξ)` is proved in `Mathematics/BassetIntegrals.lean`.)

## References
- E. Fermi, *Über die Theorie des Stoßes zwischen Atomen und elektrisch geladenen Teilchen*,
  Z. Phys. **29**, 315 (1924)
- C. F. v. Weizsäcker, *Ausstrahlung bei Stößen sehr schneller Elektronen*, Z. Phys. **88**, 612
  (1934)
- E. J. Williams, *Nature of the High Energy Particles of Penetrating Radiation and Status of
  Ionization and Radiation Formulae*, Phys. Rev. **45**, 729 (1934)
-/

@[expose] public section

open MeasureTheory Filter Matrix Real Set PhysicsMath.Mathematics
open PhysicsMath.Electromagnetism.Electrostatics
open scoped Topology

namespace PhysicsMath.Electromagnetism.EquivalentPhotons

/-- The Fourier transform `Ẽ_⊥(ω) = ∫ e^{iωt} E_⊥(t) dt` of the field across the path at the
distance `b`. -/
noncomputable def transverseSpectrum (q β b : ℝ) (n e : Space) (ω : ℝ) : ℂ :=
  ∫ t : ℝ, Complex.exp (Complex.I * (ω * t : ℝ)) * ((e ⬝ᵥ passingField q β b n e t : ℝ) : ℂ)

variable {q β b : ℝ} {n e : Space}

/-- **The spectrum of the pulse**: `Ẽ_⊥(ω) = (q/2πbβ) g(ωb/γβ)`. -/
theorem transverseSpectrum_eq (h : IsPassage β b n e) (ω : ℝ) :
    transverseSpectrum q β b n e ω
      = (q / (2 * π * b * β) * algebraicCosine (ω * b / (lorentzFactor β * β)) : ℝ) := by
  have hγ := lorentzFactor_pos h.speed_pos h.speed_lt
  have hb := h.dist_pos
  have hβ := h.speed_pos
  obtain ⟨c, hcd⟩ : ∃ c, c = lorentzFactor β * β / b := ⟨_, rfl⟩
  have hc : 0 < c := hcd ▸ div_pos (mul_pos hγ hβ) hb
  set F : ℝ → ℂ := fun u => Complex.exp (Complex.I * (ω / c * u : ℝ)) * (algebraicWeight u : ℂ)
    with hF
  have h1 : ∀ t : ℝ, Complex.exp (Complex.I * (ω * t : ℝ))
      * ((e ⬝ᵥ passingField q β b n e t : ℝ) : ℂ)
        = ((q * lorentzFactor β / (4 * π * b ^ 2) : ℝ) : ℂ) * F (c * t) := by
    intro t
    have e1 : ω / c * (c * t) = ω * t := by
      have := hc.ne'
      field_simp
    rw [dotProduct_passingField h, ← hcd]
    simp only [hF, e1, Complex.ofReal_mul (q * lorentzFactor β / (4 * π * b ^ 2))]
    ring
  rw [transverseSpectrum]
  simp only [h1]
  rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.2 hc), hF,
    integral_cexp_mul_algebraicWeight]
  have e2 : ω / c = ω * b / (lorentzFactor β * β) := by
    rw [hcd, div_div_eq_mul_div]
  rw [e2, Complex.real_smul]
  have e3 : q * lorentzFactor β / (4 * π * b ^ 2) * c⁻¹ * 2 = q / (2 * π * b * β) := by
    rw [hcd]
    have := hγ.ne'
    have := hb.ne'
    have := hβ.ne'
    have := pi_ne_zero
    field_simp
    ring
  rw [← e3]
  push_cast
  ring

/-- **The number of equivalent photons** per interval of the angular frequency `ω`, from the
distances larger than `b₁`: the energy `(1/π) |Ẽ_⊥|²` per area and interval of `ω`, integrated over
the plane across the path and divided by `ω`. -/
noncomputable def equivalentPhotonDensity (q β b₁ : ℝ) (n e : Space) (ω : ℝ) : ℝ :=
  ω⁻¹ * ∫ b in Ioi b₁, 2 * π * b * (π⁻¹ * Complex.normSq (transverseSpectrum q β b n e ω))

/-- **The spectrum of equivalent photons** of a charge `Z e`, `q² = 4πZ²α`:
`n(ω) = (2Z²α/(πωβ²)) ∫_{ωb₁/γβ}^∞ g(ξ)² dξ/ξ`. -/
theorem equivalentPhotonDensity_eq (hβ0 : 0 < β) (hβ1 : β < 1) (hn : n ⬝ᵥ n = 1)
    (he : e ⬝ᵥ e = 1) (hne : n ⬝ᵥ e = 0) {Z α ω b₁ : ℝ} (hq : q ^ 2 = 4 * π * Z ^ 2 * α)
    (hω : 0 < ω) (hb₁ : 0 < b₁) :
    equivalentPhotonDensity q β b₁ n e ω
      = 2 * Z ^ 2 * α / (π * ω * β ^ 2)
        * ∫ ξ in Ioi (ω * b₁ / (lorentzFactor β * β)), algebraicCosine ξ ^ 2 / ξ := by
  have hγ := lorentzFactor_pos hβ0 hβ1
  obtain ⟨c, hcd⟩ : ∃ c, c = ω / (lorentzFactor β * β) := ⟨_, rfl⟩
  have hc : 0 < c := hcd ▸ div_pos hω (mul_pos hγ hβ0)
  have h1 : ∀ b ∈ Ioi b₁,
      2 * π * b * (π⁻¹ * Complex.normSq (transverseSpectrum q β b n e ω))
        = 2 * Z ^ 2 * α / (π * β ^ 2) * c
          * (algebraicCosine (c * b) ^ 2 / (c * b)) := by
    intro b hb
    have hb0 : 0 < b := hb₁.trans hb
    have e1 : ω * b / (lorentzFactor β * β) = c * b := by
      rw [hcd]
      ring
    rw [transverseSpectrum_eq ⟨hβ0, hβ1, hb0, hn, he, hne⟩, Complex.normSq_ofReal, e1, ← sq,
      mul_pow, div_pow, hq]
    have := pi_ne_zero
    have := hb0.ne'
    have := hβ0.ne'
    have := hc.ne'
    field_simp
    ring
  have e2 : ω * b₁ / (lorentzFactor β * β) = c * b₁ := by
    rw [hcd]
    ring
  rw [equivalentPhotonDensity, setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul,
    integral_comp_mul_left_Ioi (fun ξ => algebraicCosine ξ ^ 2 / ξ) b₁ hc, smul_eq_mul, e2]
  have := hc.ne'
  have := hω.ne'
  have := pi_ne_zero
  have := hβ0.ne'
  field_simp

/-- **The logarithm of Weizsäcker and Williams**: for a charge with the Lorentz factor `γ → ∞`,
`ω n(ω)/ln(γ/ωb₁) → 2Z²α/π`. -/
theorem tendsto_equivalentPhotonDensity (hn : n ⬝ᵥ n = 1) (he : e ⬝ᵥ e = 1) (hne : n ⬝ᵥ e = 0)
    {Z α ω b₁ : ℝ} (hq : q ^ 2 = 4 * π * Z ^ 2 * α) (hω : 0 < ω) (hb₁ : 0 < b₁) :
    Tendsto (fun γ => ω * equivalentPhotonDensity q (√(1 - (γ ^ 2)⁻¹)) b₁ n e ω
        / log (γ / (ω * b₁)))
      atTop (𝓝 (2 * Z ^ 2 * α / π)) := by
  set β : ℝ → ℝ := fun γ => √(1 - (γ ^ 2)⁻¹) with hβ
  have hβlim : Tendsto β atTop (𝓝 1) := by
    have h := (((tendsto_pow_atTop (α := ℝ) two_ne_zero).inv_tendsto_atTop).const_sub
      (1 : ℝ)).sqrt
    rwa [sub_zero, sqrt_one] at h
  -- the facts for large `γ`
  have hbig : ∀ᶠ γ in atTop, 0 < β γ ∧ β γ < 1 ∧ lorentzFactor (β γ) = γ := by
    filter_upwards [eventually_gt_atTop 1] with γ hγ
    have hγ0 : 0 < γ := one_pos.trans hγ
    have h1 : (γ ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hγ two_ne_zero)
    have h2 : 0 < (γ ^ 2)⁻¹ := inv_pos.2 (pow_pos hγ0 2)
    have h3 : β γ ^ 2 = 1 - (γ ^ 2)⁻¹ := sq_sqrt (by linarith)
    refine ⟨sqrt_pos.2 (by linarith), ?_, ?_⟩
    · have h4 := sqrt_lt_sqrt (by linarith) (show 1 - (γ ^ 2)⁻¹ < 1 by linarith)
      rwa [sqrt_one] at h4
    · have e : 1 - β γ ^ 2 = (γ⁻¹) ^ 2 := by
        rw [h3, inv_pow]
        ring
      rw [lorentzFactor, e, sqrt_sq (inv_nonneg.2 hγ0.le), inv_inv]
  set x : ℝ → ℝ := fun γ => ω * b₁ / (γ * β γ) with hx
  have hlog : Tendsto (fun γ => log (γ / (ω * b₁))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_id.atTop_div_const (mul_pos hω hb₁))
  have hx0 : Tendsto x atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact Tendsto.div_atTop tendsto_const_nhds
        (tendsto_id.atTop_mul_pos one_pos hβlim)
    · filter_upwards [hbig, eventually_gt_atTop 0] with γ h hγ
      exact div_pos (mul_pos hω hb₁) (mul_pos hγ h.1)
  -- the logarithm of `1/x` differs from `ln (γ/ωb₁)` by `ln β`
  have hratio : Tendsto (fun γ => log (x γ)⁻¹ / log (γ / (ω * b₁))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun γ => log (β γ) / log (γ / (ω * b₁))) atTop (𝓝 0) :=
      Tendsto.div_atTop (hβlim.log one_ne_zero) hlog
    have h2 := h1.const_add 1
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hbig, hlog.eventually_gt_atTop 0, eventually_gt_atTop 0] with γ h hl hγ
    have e : (x γ)⁻¹ = γ / (ω * b₁) * β γ := by
      simp only [hx, inv_div]
      ring
    rw [e, log_mul (div_ne_zero hγ.ne' (mul_pos hω hb₁).ne') h.1.ne', add_div,
      div_self hl.ne']
  have h1 := ((tendsto_integral_algebraicCosine_sq_div.comp hx0).mul hratio).div
    (hβlim.pow 2) (by norm_num)
  have h2 := h1.const_mul (2 * Z ^ 2 * α / π)
  rw [show 2 * Z ^ 2 * α / π * (1 * 1 / 1 ^ 2) = 2 * Z ^ 2 * α / π by ring] at h2
  refine h2.congr' ?_
  filter_upwards [hbig, (tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hx0)
    ).eventually_gt_atTop 0, hlog.eventually_gt_atTop 0] with γ h hl1 hl2
  rw [equivalentPhotonDensity_eq h.1 h.2.1 hn he hne hq hω hb₁, h.2.2]
  have hl1' : log (x γ)⁻¹ ≠ 0 := (by simpa using hl1 : 0 < log (x γ)⁻¹).ne'
  simp only [Pi.div_apply, Function.comp_apply]
  have := hl2.ne'
  have := h.1.ne'
  have := hω.ne'
  have := pi_ne_zero
  field_simp
  simp only [hx, one_div] at hl1' ⊢
  rw [mul_div_cancel_right₀ _ hl1']

end PhysicsMath.Electromagnetism.EquivalentPhotons
