module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The field of a charge in uniform motion through a medium (Tamm and Frank)

A charge `q` moves along the `z`-axis with the velocity `v` through a transparent medium with the
index of refraction `n`. The Fourier component of the frequency `ω` of its field is
`∝ e^{iω(z/v - t)}`, with the radial amplitudes `E_ρ(ρ)`, `E_z(ρ)`, `B_φ(ρ)`. Maxwell's equations
off the axis reduce to Bessel's equation `ψ'' + ψ'/ρ + s² ψ = 0` with `s² = ω²(n² - 1/v²)`.

If `v n > 1` the outgoing wave leaves at the angle `cos θ = 1/(nv)` against the velocity, and the
energy that passes a large cylinder, per length of the path and per frequency, is
`(q²/4π) ω (1 - 1/(v² n²))`.

## Physical assumptions
- **Maxwell's equations in a transparent medium** with `ε = n²`, `μ = 1` (Heaviside–Lorentz units,
  `c = 1`). The index at the frequency `ω` is a given number: an input. Absorption is neglected.
- The charge has a **constant velocity**; its recoil and energy loss are neglected.
- **Parseval**: the energy through the cylinder of radius `ρ`, per length and per positive
  frequency, is `(1/π) Re(E × B̄)` integrated over the circle (`radialEnergy`).
- **The outgoing wave** (input from the theory of Bessel functions, not proved here): the solution
  with the source `q` and no incoming wave is `(iq/4) H₀⁽¹⁾(sρ)`, so that
  `√ρ ψ e^{-isρ} → a` with `|a|² = q²/(8πs)`.

## Main definitions
- `IsCherenkovMode n v ω Eρ Ez B`, `radialEnergy`, `axialEnergy`

## Main results
- `isCherenkovMode_of_bessel`, `IsCherenkovMode.exists_bessel`: the reduction
- `radialEnergy_eq`, `im_conj_mul_const`: the radial flux does not depend on the radius
- `frank_tamm`, `tendsto_axialEnergy`, `cherenkov_angle`

## References
- I. M. Frank, I. E. Tamm, *Coherent Visible Radiation of Fast Electrons Passing Through Matter*,
  C. R. Acad. Sci. URSS **14**, 109 (1937)
- P. A. Čerenkov, *Visible Radiation Produced by Electrons Moving in a Medium with Velocities
  Exceeding that of Light*, Phys. Rev. **52**, 378 (1937), doi 10.1103/PhysRev.52.378
- J. D. Jackson, *Classical Electrodynamics*, §13.4
-/

@[expose] public section

open Filter Complex
open scoped Real Topology ComplexConjugate

namespace PhysicsMath.Electromagnetism.Cherenkov

variable {n v ω q s ρ : ℝ} {Eρ Ez B ψ ψ' : ℝ → ℂ} {a : ℂ}

/-- **Maxwell's equations off the axis** for the mode `∝ e^{iω(z/v - t)}` in cylindrical
coordinates, with `k = ω/v`: `ik E_ρ - E_z' = iω B`, `k B = ω n² E_ρ` and
`(ρB)' = -iω n² ρ E_z`. -/
structure IsCherenkovMode (n v ω : ℝ) (Eρ Ez B : ℝ → ℂ) : Prop where
  faraday : ∀ ρ : ℝ, 0 < ρ → HasDerivAt Ez (I * (ω / v) * Eρ ρ - I * ω * B ρ) ρ
  ampere_radial : ∀ ρ : ℝ, 0 < ρ → (ω / v : ℝ) * B ρ = ω * n ^ 2 * Eρ ρ
  ampere_axial : ∀ ρ : ℝ, 0 < ρ →
    HasDerivAt (fun r : ℝ => r * B r) (-(I * ω * n ^ 2 * ρ * Ez ρ)) ρ

/-- The square of the radial wave number, `s² = ω²(n² - 1/v²)`. -/
noncomputable def radialWaveNumberSq (n v ω : ℝ) : ℝ :=
  ω ^ 2 * (n ^ 2 - 1 / v ^ 2)

/-- The energy through the cylinder of radius `ρ` per length and per positive frequency,
`2ρ Re(-E_z B̄)`. -/
noncomputable def radialEnergy (Ez B : ℝ → ℂ) (ρ : ℝ) : ℝ :=
  2 * ρ * (-(Ez ρ * conj (B ρ))).re

/-- The corresponding flux along the axis, `2ρ Re(E_ρ B̄)`. -/
noncomputable def axialEnergy (Eρ B : ℝ → ℂ) (ρ : ℝ) : ℝ :=
  2 * ρ * (Eρ ρ * conj (B ρ)).re

/-- **Every solution of Bessel's equation gives a mode**: `B = -ψ'`, `E_ρ = -kψ'/(ωn²)`,
`E_z = i s² ψ/(ωn²)`. -/
theorem isCherenkovMode_of_bessel (hn : n ≠ 0) (hω : ω ≠ 0)
    (h : ∀ ρ : ℝ, 0 < ρ → HasDerivAt ψ (ψ' ρ) ρ)
    (h' : ∀ ρ : ℝ, 0 < ρ →
      HasDerivAt ψ' (-ψ' ρ / ρ - radialWaveNumberSq n v ω * ψ ρ) ρ) :
    IsCherenkovMode n v ω (fun ρ => -((ω / v : ℝ) * ψ' ρ) / (ω * n ^ 2))
      (fun ρ => I * radialWaveNumberSq n v ω * ψ ρ / (ω * n ^ 2)) fun ρ => -ψ' ρ := by
  have hn' : (n : ℂ) ≠ 0 := ofReal_ne_zero.2 hn
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  refine ⟨fun ρ hρ => ?_, fun ρ _ => ?_, fun ρ hρ => ?_⟩
  · refine (((h ρ hρ).const_mul (I * radialWaveNumberSq n v ω)).div_const
      ((ω : ℂ) * n ^ 2)).congr_deriv ?_
    simp only [radialWaveNumberSq]
    push_cast
    field_simp
    ring
  · push_cast
    field_simp
  · have h1 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 ρ := by
      simpa using (hasDerivAt_id ρ).ofReal_comp
    refine (h1.mul (h' ρ hρ).neg).congr_deriv ?_
    have : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
    simp only [Pi.neg_apply]
    field_simp
    rw [I_sq]
    ring

/-- **Every mode comes from Bessel's equation**, if `s² ≠ 0`: `ψ = -iωn² E_z/s²` satisfies
`ψ' = -B` and `ψ'' = -ψ'/ρ - s²ψ`. -/
theorem IsCherenkovMode.exists_bessel (h : IsCherenkovMode n v ω Eρ Ez B) (hn : n ≠ 0)
    (hω : ω ≠ 0) (hs : radialWaveNumberSq n v ω ≠ 0) :
    ∃ ψ : ℝ → ℂ, (∀ ρ : ℝ, 0 < ρ → HasDerivAt ψ (-B ρ) ρ) ∧
      (∀ ρ : ℝ, 0 < ρ → HasDerivAt (fun r => -B r)
        (-(-B ρ) / ρ - radialWaveNumberSq n v ω * ψ ρ) ρ) ∧
      ∀ ρ, Ez ρ = I * radialWaveNumberSq n v ω * ψ ρ / (ω * n ^ 2) := by
  have hn' : (n : ℂ) ≠ 0 := ofReal_ne_zero.2 hn
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  set S : ℝ := radialWaveNumberSq n v ω with hS
  have hS' : (S : ℂ) ≠ 0 := ofReal_ne_zero.2 hs
  have hSc : (S : ℂ) = ω ^ 2 * (n ^ 2 - 1 / v ^ 2) := by
    rw [hS, radialWaveNumberSq]
    push_cast
    ring
  set ψ : ℝ → ℂ := fun ρ => -(I * ω * n ^ 2 * Ez ρ) / S with hψ
  have hEz : ∀ ρ, Ez ρ = I * S * ψ ρ / (ω * n ^ 2) := fun ρ => by
    simp only [hψ]
    field_simp
    rw [I_sq]
    ring
  refine ⟨ψ, fun ρ hρ => ?_, fun ρ hρ => ?_, hEz⟩
  · refine (((h.faraday ρ hρ).const_mul (I * ω * n ^ 2)).neg.div_const (S : ℂ)).congr_deriv ?_
    have hE : Eρ ρ = (ω / v : ℝ) * B ρ / (ω * n ^ 2) := by
      rw [h.ampere_radial ρ hρ]
      field_simp
    rw [div_eq_iff hS', hE, hSc]
    push_cast
    field_simp
    rw [I_sq]
    ring
  · have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
    have h1 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 ρ := by
      simpa using (hasDerivAt_id ρ).ofReal_comp
    have h2 := (h.ampere_axial ρ hρ).div h1 hρ'
    have h3 : (fun r => -B r) =ᶠ[𝓝 ρ] fun r => -((r : ℂ) * B r / (r : ℂ)) := by
      filter_upwards [eventually_ne_nhds hρ.ne'] with r hr
      rw [mul_div_cancel_left₀ _ (ofReal_ne_zero.2 hr)]
    refine (h2.neg.congr_of_eventuallyEq h3).congr_deriv ?_
    rw [hEz ρ]
    field_simp
    rw [I_sq]
    ring

/-- The radial flux of a mode is that of the Bessel function, `(2s²/(ωn²)) ρ Im(ψ̄ ψ')`. -/
theorem radialEnergy_eq (n ω s ρ : ℝ) (ψ ψ' : ℝ → ℂ) :
    radialEnergy (fun ρ => I * (s ^ 2 : ℝ) * ψ ρ / (ω * n ^ 2)) (fun ρ => -ψ' ρ) ρ
      = 2 * s ^ 2 / (ω * n ^ 2) * (ρ * (conj (ψ ρ) * ψ' ρ).im) := by
  have e : -(I * (s ^ 2 : ℝ) * ψ ρ / (ω * n ^ 2) * conj (-ψ' ρ))
      = ((s ^ 2 / (ω * n ^ 2) : ℝ) : ℂ) * (I * (ψ ρ * conj (ψ' ρ))) := by
    rw [map_neg]
    push_cast
    ring
  have e2 : (I * (ψ ρ * conj (ψ' ρ))).re = (conj (ψ ρ) * ψ' ρ).im := by
    simp only [mul_re, mul_im, I_re, I_im, conj_re, conj_im]
    ring
  rw [radialEnergy, e, re_ofReal_mul, e2]
  ring

/-- **The radial flux is the same through every cylinder**: for real `s²` the quantity
`ρ Im(ψ̄ ψ')` is constant. -/
theorem im_conj_mul_const {S : ℝ} (h : ∀ ρ : ℝ, 0 < ρ → HasDerivAt ψ (ψ' ρ) ρ)
    (h' : ∀ ρ : ℝ, 0 < ρ → HasDerivAt ψ' (-ψ' ρ / ρ - S * ψ ρ) ρ) {ρ₁ ρ₂ : ℝ} (h1 : 0 < ρ₁)
    (h2 : 0 < ρ₂) : ρ₁ * (conj (ψ ρ₁) * ψ' ρ₁).im = ρ₂ * (conj (ψ ρ₂) * ψ' ρ₂).im := by
  set W : ℝ → ℝ := fun ρ => (conj (ψ ρ) * ((ρ : ℂ) * ψ' ρ)).im with hW
  have hWd : ∀ ρ : ℝ, 0 < ρ → HasDerivAt W 0 ρ := by
    intro ρ hρ
    have hc : HasDerivAt (fun ρ => conj (ψ ρ)) (conj (ψ' ρ)) ρ :=
      conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt ρ (h ρ hρ)
    have hr : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 ρ := by
      simpa using (hasDerivAt_id ρ).ofReal_comp
    have h3 := imCLM.hasFDerivAt.comp_hasDerivAt ρ (hc.mul (hr.mul (h' ρ hρ)))
    refine h3.congr_deriv ?_
    have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
    have e : conj (ψ' ρ) * ((ρ : ℂ) * ψ' ρ)
          + conj (ψ ρ) * (1 * ψ' ρ + ρ * (-ψ' ρ / ρ - S * ψ ρ))
        = ((ρ * normSq (ψ' ρ) - S * ρ * normSq (ψ ρ) : ℝ) : ℂ) := by
      push_cast
      rw [normSq_eq_conj_mul_self, normSq_eq_conj_mul_self]
      field_simp
      ring
    simp only [imCLM_apply, Pi.mul_apply]
    rw [e, ofReal_im]
  have hconst : W ρ₁ = W ρ₂ := by
    refine isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
      (fun x hx => (hWd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hWd x hx).deriv) h1 h2
  have e : ∀ ρ, W ρ = ρ * (conj (ψ ρ) * ψ' ρ).im := fun ρ => by
    simp only [hW]
    rw [mul_left_comm, im_ofReal_mul]
  rwa [e, e] at hconst

/-- The limit of `ρ ψ̄ ψ'`-like products from the asymptotic form of the wave. -/
private theorem tendsto_mul_conj_of_asymptotic {f g : ℝ → ℂ} {b c : ℂ}
    (hf : Tendsto (fun ρ => (√ρ : ℂ) * f ρ * cexp (-(I * s * ρ))) atTop (𝓝 b))
    (hg : Tendsto (fun ρ => (√ρ : ℂ) * g ρ * cexp (-(I * s * ρ))) atTop (𝓝 c)) :
    Tendsto (fun ρ : ℝ => (ρ : ℂ) * (conj (f ρ) * g ρ)) atTop (𝓝 (conj b * c)) := by
  refine ((continuous_conj.tendsto _ |>.comp hf).mul hg).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with ρ hρ
  have h1 : (√ρ : ℂ) * (√ρ : ℂ) = ρ := by rw [← ofReal_mul, Real.mul_self_sqrt hρ]
  have h2 : conj (cexp (-(I * s * ρ))) * cexp (-(I * s * ρ)) = 1 := by
    rw [← exp_conj, ← Complex.exp_add]
    simp
  simp only [Function.comp_apply, map_mul, conj_ofReal]
  linear_combination (conj (f ρ) * g ρ * (√ρ : ℂ) * (√ρ : ℂ)) * h2
    + (conj (f ρ) * g ρ) * h1

/-- **The formula of Frank and Tamm.** For `v n > 1` let `ψ` solve Bessel's equation with the
outgoing asymptotic form of amplitude `|a|² = q²/(8πs)`. Then the energy through every cylinder,
per length and per frequency, is `(q²/4π) ω (1 - 1/(v² n²))`. -/
theorem frank_tamm (hn : n ≠ 0) (hv : v ≠ 0) (hω : ω ≠ 0) (hs : 0 < s)
    (hs2 : s ^ 2 = radialWaveNumberSq n v ω)
    (h : ∀ ρ : ℝ, 0 < ρ → HasDerivAt ψ (ψ' ρ) ρ)
    (h' : ∀ ρ : ℝ, 0 < ρ → HasDerivAt ψ' (-ψ' ρ / ρ - (s ^ 2 : ℝ) * ψ ρ) ρ)
    (ha : Tendsto (fun ρ => (√ρ : ℂ) * ψ ρ * cexp (-(I * s * ρ))) atTop (𝓝 a))
    (ha' : Tendsto (fun ρ => (√ρ : ℂ) * ψ' ρ * cexp (-(I * s * ρ))) atTop (𝓝 (I * s * a)))
    (hsrc : normSq a = q ^ 2 / (8 * π * s)) (hρ : 0 < ρ) :
    radialEnergy (fun ρ => I * (s ^ 2 : ℝ) * ψ ρ / (ω * n ^ 2)) (fun ρ => -ψ' ρ) ρ
      = q ^ 2 / (4 * π) * ω * (1 - 1 / (v ^ 2 * n ^ 2)) := by
  have hlim := (continuous_im.tendsto _).comp (tendsto_mul_conj_of_asymptotic ha ha')
  have hval : (conj a * (I * s * a)).im = s * normSq a := by
    have e : conj a * (I * s * a) = ((s * normSq a : ℝ) : ℂ) * I := by
      push_cast
      rw [normSq_eq_conj_mul_self]
      ring
    rw [e, im_ofReal_mul, I_im, mul_one]
  rw [hval] at hlim
  have hconst : ρ * (conj (ψ ρ) * ψ' ρ).im = s * normSq a := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [Function.comp_apply, im_ofReal_mul]
    exact im_conj_mul_const h h' hρ hr
  rw [radialEnergy_eq, hconst, hsrc, hs2, radialWaveNumberSq]
  have := Real.pi_ne_zero
  have := hs.ne'
  field_simp
  ring

/-- Far away the flux along the axis tends to `k/s` times the radial one: the energy moves in the
direction of the wave vector `(s, k)`. -/
theorem tendsto_axialEnergy (hs : s ≠ 0)
    (ha' : Tendsto (fun ρ => (√ρ : ℂ) * ψ' ρ * cexp (-(I * s * ρ))) atTop (𝓝 (I * s * a))) :
    Tendsto (axialEnergy (fun ρ => -((ω / v : ℝ) * ψ' ρ) / (ω * n ^ 2)) fun ρ => -ψ' ρ) atTop
      (𝓝 ((ω / v) / s * (2 * s ^ 2 / (ω * n ^ 2) * (s * normSq a)))) := by
  have hlim := (continuous_re.tendsto _).comp (tendsto_mul_conj_of_asymptotic ha' ha')
  have hval : (conj (I * s * a) * (I * s * a)).re = s ^ 2 * normSq a := by
    rw [← normSq_eq_conj_mul_self, ofReal_re, map_mul, map_mul, normSq_I, normSq_ofReal, one_mul,
      sq]
  rw [hval] at hlim
  have e : ∀ ρ, axialEnergy (fun ρ => -((ω / v : ℝ) * ψ' ρ) / (ω * n ^ 2)) (fun ρ => -ψ' ρ) ρ
      = 2 * ((ω / v) / (ω * n ^ 2)) * ((ρ : ℂ) * (conj (ψ' ρ) * ψ' ρ)).re := by
    intro ρ
    have e1 : -((ω / v : ℝ) * ψ' ρ) / (ω * n ^ 2) * conj (-ψ' ρ)
        = (((ω / v) / (ω * n ^ 2) : ℝ) : ℂ) * (conj (ψ' ρ) * ψ' ρ) := by
      rw [map_neg]
      push_cast
      ring
    rw [axialEnergy, e1, re_ofReal_mul, re_ofReal_mul]
    ring
  have h2 := hlim.const_mul (2 * ((ω / v) / (ω * n ^ 2)))
  have e2 : 2 * ((ω / v) / (ω * n ^ 2)) * (s ^ 2 * normSq a)
      = (ω / v) / s * (2 * s ^ 2 / (ω * n ^ 2) * (s * normSq a)) := by
    field_simp
  rw [e2] at h2
  exact h2.congr fun ρ => (e ρ).symm

/-- **The Cherenkov angle.** The wave vector `(s, k)` has the length `nω`, and its angle to the
velocity has `cos θ = 1/(nv)`. -/
theorem cherenkov_angle (hn : 0 < n) (hv : 0 < v) (hω : 0 < ω)
    (hs2 : s ^ 2 = radialWaveNumberSq n v ω) :
    √(s ^ 2 + (ω / v) ^ 2) = n * ω ∧ (ω / v) / √(s ^ 2 + (ω / v) ^ 2) = 1 / (n * v) := by
  have h : √(s ^ 2 + (ω / v) ^ 2) = n * ω := by
    rw [← Real.sqrt_sq (mul_pos hn hω).le, hs2, radialWaveNumberSq]
    congr 1
    ring
  refine ⟨h, ?_⟩
  have := hn.ne'
  have := hv.ne'
  have := hω.ne'
  rw [h]
  field_simp

end PhysicsMath.Electromagnetism.Cherenkov
