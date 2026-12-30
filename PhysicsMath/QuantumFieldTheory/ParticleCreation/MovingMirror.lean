module

public import Mathlib.NumberTheory.ZetaValues
public import PhysicsMath.Mathematics.BoseIntegrals
public import PhysicsMath.Mathematics.GaussianMellin
public import PhysicsMath.Mathematics.Schwarzian

/-!
# The radiation of a moving mirror in two dimensions

A massless scalar field on a line obeys `∂_u ∂_v φ = 0` in the null coordinates `u, v`, and
vanishes on a mirror with the trajectory `v = p(u)`, `p' > 0`. A wave that comes in with the
coordinate `v` goes out with `u`: the modes are `e^(-iωv) - e^(-iωp(u))`. The correlation of
`∂_u φ` in the vacuum of the incoming waves is `-p'(u₁) p'(u₂)/(4π (p(u₁) - p(u₂))²)`. The energy
flux `⟨(∂_u φ)²⟩` is what is left when the two points approach each other and the correlation
without a mirror is subtracted: `-S(p)(u)/(24π)` with the Schwarzian derivative `S`. It vanishes
on an interval exactly if `p` is a Möbius map there, as for a mirror with a constant velocity or a
constant acceleration. For `p(u) = v₀ - A e^(-κu)` the flux is the constant `κ²/(48π) = π T²/12`,
`T = κ/(2π)`: the energy current of black-body radiation in one dimension.

## Physical assumptions
The free field, expanded in the modes of the incoming waves as
`φ = ∫₀^∞ (dω/√(4πω)) (a_ω φ_ω + a_ω† φ̄_ω)`, in the state that the `a_ω` annihilate (the
quantization of a free field, an input here). The trajectory of the mirror is given; the radiation
does not act on it. The renormalization of the flux by separating the points and subtracting the
correlation without mirror is a definition. Units `ħ = c = 1`.

## Main definitions
- `mirrorMode`, `mirrorCorrelation`, `mirrorKernel`, `mirrorFlux`

## Main results
- `mirrorCorrelation_eq`, `tendsto_mirrorCorrelation`: the correlation from the modes
- `tendsto_mirrorKernel_sub_vacuum`: the flux after Fulling and Davies
- `mirrorFlux_eq_zero_iff`: no radiation exactly for Möbius trajectories
- `mirrorFlux_exponential`, `mirrorFlux_exponential_eq_thermal`

## Not covered
The force on the mirror, the correlation of the whole field with both components, and states
other than the vacuum of the incoming waves.

## References
- S. A. Fulling, P. C. W. Davies, *Radiation from a moving mirror in two dimensional space-time:
  conformal anomaly*, Proc. R. Soc. Lond. A 348, 393 (1976)
- P. C. W. Davies, S. A. Fulling, *Radiation from moving mirrors and from black holes*,
  Proc. R. Soc. Lond. A 356, 237 (1977)
-/

@[expose] public section

open Complex Filter Set MeasureTheory PhysicsMath.Mathematics
open scoped ComplexConjugate Topology

namespace PhysicsMath.QuantumFieldTheory.ParticleCreation

/-- The mode `e^(-iωv) - e^(-iωp(u))`: the incoming wave of frequency `ω` and its reflection. -/
noncomputable def mirrorMode (p : ℝ → ℝ) (ω u v : ℝ) : ℂ :=
  cexp (-(I * ω * v)) - cexp (-(I * ω * p u))

/-- The modes vanish on the mirror. -/
theorem mirrorMode_mirror (p : ℝ → ℝ) (ω u : ℝ) : mirrorMode p ω u (p u) = 0 :=
  sub_self _

/-- The derivative of a mode along `u`. -/
theorem hasDerivAt_mirrorMode_u {p : ℝ → ℝ} {p' u : ℝ} (hp : HasDerivAt p p' u) (ω v : ℝ) :
    HasDerivAt (fun u => mirrorMode p ω u v) (I * ω * p' * cexp (-(I * ω * p u))) u := by
  refine (((hp.ofReal_comp.const_mul (I * ω)).fun_neg.cexp).const_sub _).congr_deriv ?_
  ring

/-- The modes solve the wave equation: `∂_v ∂_u φ = 0`. -/
theorem hasDerivAt_mirrorMode_uv {p : ℝ → ℝ} (hp : Differentiable ℝ p) (ω u v : ℝ) :
    HasDerivAt (fun v => deriv (fun u => mirrorMode p ω u v) u) 0 v := by
  simp only [(hasDerivAt_mirrorMode_u (hp u).hasDerivAt ω _).deriv]
  exact hasDerivAt_const v _

/-- The correlation `⟨∂_u φ(u₁) ∂_u φ(u₂)⟩` in the vacuum of the incoming waves, as the integral
over the modes with the damping `e^(-εω)`. -/
noncomputable def mirrorCorrelation (p : ℝ → ℝ) (ε u₁ u₂ : ℝ) : ℂ :=
  ∫ ω in Ioi (0 : ℝ), (4 * Real.pi * ω : ℝ)⁻¹ * deriv (fun u => mirrorMode p ω u 0) u₁
    * conj (deriv (fun u => mirrorMode p ω u 0) u₂) * Real.exp (-(ε * ω))

/-- **The damped correlation** is `-p'(u₁) p'(u₂)/(4π (p(u₁) - p(u₂) - iε)²)`. -/
theorem mirrorCorrelation_eq {p : ℝ → ℝ} {p₁ p₂ u₁ u₂ ε : ℝ} (h₁ : HasDerivAt p p₁ u₁)
    (h₂ : HasDerivAt p p₂ u₂) (hε : 0 < ε) :
    mirrorCorrelation p ε u₁ u₂
      = -(p₁ * p₂) / (4 * Real.pi * ((p u₁ - p u₂ : ℝ) - ε * I) ^ 2) := by
  set w : ℂ := ε + I * (p u₁ - p u₂ : ℝ) with hw
  have hw0 : 0 < w.re := by simpa [hw] using hε
  have hint : ∫ ω in Ioi (0 : ℝ), (ω : ℂ) * cexp (-(w * ω)) = (w ^ 2)⁻¹ := by
    have h := integral_cpow_mul_exp_neg_complex (s := 2) (w := w) (by simp) hw0
    have hg : Complex.Gamma 2 = 1 := by
      rw [← one_add_one_eq_two, Complex.Gamma_add_one 1 one_ne_zero, Complex.Gamma_one, one_mul]
    have e : (2 : ℂ) - 1 = 1 := by norm_num
    simpa only [e, cpow_one, hg, one_mul, cpow_neg, cpow_ofNat] using h
  have e : ∀ ω ∈ Ioi (0 : ℝ), (4 * Real.pi * ω : ℝ)⁻¹ * deriv (fun u => mirrorMode p ω u 0) u₁
      * conj (deriv (fun u => mirrorMode p ω u 0) u₂) * Real.exp (-(ε * ω))
      = (p₁ * p₂ / (4 * Real.pi)) * ((ω : ℂ) * cexp (-(w * ω))) := by
    intro ω (hω : 0 < ω)
    have he : cexp (-(I * ω * p u₁)) * conj (cexp (-(I * ω * p u₂))) * cexp (-(ε * ω))
        = cexp (-(w * ω)) := by
      rw [← exp_conj, map_neg, map_mul, map_mul, conj_I, conj_ofReal, conj_ofReal,
        ← Complex.exp_add, ← Complex.exp_add, hw]
      push_cast
      ring_nf
    rw [(hasDerivAt_mirrorMode_u h₁ ω 0).deriv, (hasDerivAt_mirrorMode_u h₂ ω 0).deriv, ← he,
      map_mul, map_mul, map_mul, conj_I, conj_ofReal, conj_ofReal, ofReal_exp]
    have hωC : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω.ne'
    have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
    rw [I_sq]
    ring
  rw [mirrorCorrelation, setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, hint]
  have h2 : w ^ 2 = -(((p u₁ - p u₂ : ℝ) - ε * I) ^ 2) := by
    rw [hw]
    linear_combination (((p u₁ - p u₂ : ℝ) : ℂ) ^ 2 + (ε : ℂ) ^ 2) * I_sq
  rw [h2]
  generalize ((p u₁ - p u₂ : ℝ) : ℂ) - ε * I = d
  ring

/-- The correlation of `∂_u φ` at separate points, `-p'(u₁) p'(u₂)/(4π (p(u₁) - p(u₂))²)`. -/
noncomputable def mirrorKernel (p : ℝ → ℝ) (u₁ u₂ : ℝ) : ℝ :=
  -(deriv p u₁ * deriv p u₂) / (4 * Real.pi * (p u₁ - p u₂) ^ 2)

/-- Without damping the correlation is `mirrorKernel`. -/
theorem tendsto_mirrorCorrelation {p : ℝ → ℝ} {u₁ u₂ : ℝ} (h₁ : DifferentiableAt ℝ p u₁)
    (h₂ : DifferentiableAt ℝ p u₂) (hne : p u₁ ≠ p u₂) :
    Tendsto (fun ε => mirrorCorrelation p ε u₁ u₂) (𝓝[>] 0) (𝓝 (mirrorKernel p u₁ u₂)) := by
  have hc : ContinuousAt (fun ε : ℝ => -(((deriv p u₁ : ℝ) : ℂ) * ((deriv p u₂ : ℝ) : ℂ))
      / (4 * Real.pi * ((p u₁ - p u₂ : ℝ) - ε * I) ^ 2)) 0 := by
    refine continuousAt_const.div (Continuous.continuousAt (by fun_prop)) ?_
    rw [ofReal_zero, zero_mul, sub_zero]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.2 Real.pi_ne_zero))
      (pow_ne_zero 2 (ofReal_ne_zero.2 (sub_ne_zero.2 hne)))
  have e : -(((deriv p u₁ : ℝ) : ℂ) * ((deriv p u₂ : ℝ) : ℂ))
      / (4 * Real.pi * ((p u₁ - p u₂ : ℝ) - (0 : ℝ) * I) ^ 2) = (mirrorKernel p u₁ u₂ : ℂ) := by
    rw [mirrorKernel, ofReal_zero, zero_mul, sub_zero]
    push_cast
    ring
  have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (mirrorCorrelation_eq h₁.hasDerivAt h₂.hasDerivAt hε).symm

/-- The **energy flux** `-S(p)/(24π)` of the mirror. -/
noncomputable def mirrorFlux (p : ℝ → ℝ) (u : ℝ) : ℝ := -schwarzian p u / (24 * Real.pi)

/-- **The flux of a moving mirror** (Fulling and Davies): the correlation at the points `u ± h/2`,
less that without a mirror, tends to `-S(p)(u)/(24π)`. -/
theorem tendsto_mirrorKernel_sub_vacuum {p : ℝ → ℝ} (hp : ContDiff ℝ 3 p) {u : ℝ}
    (hu : deriv p u ≠ 0) :
    Tendsto (fun h => mirrorKernel p (u + h / 2) (u - h / 2)
        - mirrorKernel id (u + h / 2) (u - h / 2)) (𝓝[≠] 0) (𝓝 (mirrorFlux p u)) := by
  have h := (tendsto_deriv_mul_div_sq_sub hp hu).const_mul (-(4 * Real.pi)⁻¹)
  have e : -(4 * Real.pi)⁻¹ * (schwarzian p u / 6) = mirrorFlux p u := by
    rw [mirrorFlux]
    ring
  rw [e] at h
  refine h.congr fun h => ?_
  have e2 : u + h / 2 - (u - h / 2) = h := by ring
  simp only [mirrorKernel, deriv_id, id_eq, e2]
  generalize p (u + h / 2) - p (u - h / 2) = D
  ring

/-- **A mirror does not radiate on an interval exactly if its trajectory is a Möbius map**
there. -/
theorem mirrorFlux_eq_zero_iff {p : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (hc : IsPreconnected s)
    (hp : ContDiffOn ℝ 3 p s) (h0 : ∀ u ∈ s, 0 < deriv p u) :
    (∀ u ∈ s, mirrorFlux p u = 0) ↔ ∃ a b c d : ℝ, 0 < a * d - b * c ∧
      ∀ u ∈ s, c * u + d ≠ 0 ∧ p u = (a * u + b) / (c * u + d) := by
  rw [← schwarzian_eq_zero_iff hs hc hp h0]
  refine forall₂_congr fun u _ => ?_
  rw [mirrorFlux, div_eq_zero_iff, neg_eq_zero,
    or_iff_left (mul_ne_zero (by norm_num) Real.pi_ne_zero)]

/-- The trajectory `p(u) = v₀ - A e^(-κu)`. -/
noncomputable def exponentialTrajectory (κ A v₀ u : ℝ) : ℝ := v₀ - A * Real.exp (-(κ * u))

private theorem hasDerivAt_exponential (κ c : ℝ) (u : ℝ) :
    HasDerivAt (fun u => c * Real.exp (-(κ * u))) (-κ * c * Real.exp (-(κ * u))) u := by
  refine (((hasDerivAt_id u).const_mul κ).fun_neg.exp.const_mul c).congr_deriv ?_
  simp only [id_eq]
  ring

/-- **The flux of the exponential trajectory** is constant, `κ²/(48π)`. -/
theorem mirrorFlux_exponential {κ A : ℝ} (hκ : κ ≠ 0) (hA : A ≠ 0) (v₀ u : ℝ) :
    mirrorFlux (exponentialTrajectory κ A v₀) u = κ ^ 2 / (48 * Real.pi) := by
  have d1 : deriv (exponentialTrajectory κ A v₀) = fun u => κ * A * Real.exp (-(κ * u)) := by
    funext u
    exact (((hasDerivAt_exponential κ A u).const_sub v₀).congr_deriv (by ring)).deriv
  have d2 : deriv (fun u => κ * A * Real.exp (-(κ * u)))
      = fun u => -κ ^ 2 * A * Real.exp (-(κ * u)) := by
    funext u
    exact ((hasDerivAt_exponential κ (κ * A) u).congr_deriv (by ring)).deriv
  have d3 : deriv (fun u => -κ ^ 2 * A * Real.exp (-(κ * u)))
      = fun u => κ ^ 3 * A * Real.exp (-(κ * u)) := by
    funext u
    exact ((hasDerivAt_exponential κ (-κ ^ 2 * A) u).congr_deriv (by ring)).deriv
  rw [mirrorFlux, schwarzian, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, d1, d2, d3]
  have := Real.exp_ne_zero (-(κ * u))
  field_simp
  ring

/-- With `T = κ/(2π)` the flux is `π T²/12`, the energy current `∫₀^∞ (dω/2π) ω/(e^(ω/T) - 1)`
of black-body radiation in one dimension. -/
theorem mirrorFlux_exponential_eq_thermal {κ A : ℝ} (hκ : 0 < κ) (hA : A ≠ 0) (v₀ u : ℝ) :
    let T := κ / (2 * Real.pi)
    mirrorFlux (exponentialTrajectory κ A v₀) u = Real.pi * T ^ 2 / 12 ∧
      ∫ ω in Ioi (0 : ℝ), ω / (Real.exp (ω / T) - 1) / (2 * Real.pi) = Real.pi * T ^ 2 / 12 := by
  intro T
  have hT : 0 < T := div_pos hκ Real.two_pi_pos
  have hπ := Real.pi_ne_zero
  constructor
  · rw [mirrorFlux_exponential hκ.ne' hA]
    simp only [T]
    field_simp
    ring
  have hbose : ∫ x in Ioi (0 : ℝ), x / (Real.exp x - 1) = Real.pi ^ 2 / 6 := by
    have h := integral_rpow_div_exp_sub_one one_lt_two
    have hg : Real.Gamma 2 = 1 := by
      rw [← one_add_one_eq_two, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, one_mul]
    have e : (2 : ℝ) - 1 = 1 := by norm_num
    simp only [e, Real.rpow_one, hg, one_mul, Real.rpow_two] at h
    rw [h, hasSum_zeta_two.tsum_eq]
  have h := integral_comp_mul_left_Ioi (fun x => x / (Real.exp x - 1)) 0 (inv_pos.2 hT)
  rw [mul_zero, inv_inv, hbose, smul_eq_mul] at h
  have e : ∀ ω : ℝ, ω / (Real.exp (ω / T) - 1) / (2 * Real.pi)
      = T / (2 * Real.pi) * (T⁻¹ * ω / (Real.exp (T⁻¹ * ω) - 1)) := fun ω => by
    have e1 : ω / T = T⁻¹ * ω := div_eq_inv_mul ω T
    rw [e1]
    field_simp
  simp only [e]
  rw [integral_const_mul, h]
  field_simp
  ring

end PhysicsMath.QuantumFieldTheory.ParticleCreation
