module

public import PhysicsMath.Optics.Interfaces.Energy

/-!
# Brewster's angle and total reflection

## Physical assumptions
- `SolvesInterface`, `Postulates.lean`, through Fresnel's formulas (`Fresnel.lean`).

## Main results
- `rp_eq_zero_iff`, `brewster`: for `μ₁ = μ₂` and `ε₁ ≠ ε₂`, the `p` polarized wave is not
  reflected exactly if `tan θ₁ = n₂/n₁`
- `rs_eq_zero_iff`: for `μ₁ = μ₂` there is no such angle for the `s` polarization
- `total_reflection`: beyond the critical angle `p₂ = iκ`, `|r_s| = |r_p| = 1` and no energy is
  transmitted
- `norm_phase_evanescent`: the transmitted wave decays as `exp(-κz)`
- `critical_angle`: this happens exactly if `n₁ sin θ₁ > n₂`

## References
- J. D. Jackson, *Classical Electrodynamics*, §7.4
-/

@[expose] public section

open Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open scoped Real

namespace PhysicsMath.Optics.Interfaces.Incidence

variable {M₁ M₂ : Medium} (g : Incidence M₁ M₂)

theorem reflectionRatio_eq_zero {a b : ℂ} (hab : a + b ≠ 0) :
    reflectionRatio a b = 0 ↔ a = b := by
  rw [reflectionRatio, div_eq_zero_iff, or_iff_left hab, sub_eq_zero]

theorem p₂_eq_of_sq {r : ℝ} (hr : 0 < r) (h : g.p₂ ^ 2 = (r : ℂ) ^ 2) : g.p₂ = r := by
  refine (sq_eq_sq_iff_eq_or_eq_neg.1 h).resolve_right fun h' => ?_
  have := g.re_nonneg
  rw [h', neg_re, ofReal_re] at this
  linarith

/-- **Brewster's condition**: for equal permeabilities and different permittivities, `r_p = 0`
exactly if `ε₁ q² = ε₂ p₁²`. -/
theorem rp_eq_zero_iff (hμ : M₁.μ = M₂.μ) (hε : M₁.ε ≠ M₂.ε) :
    g.rp = 0 ↔ M₁.ε * g.q ^ 2 = M₂.ε * g.p₁ ^ 2 := by
  have h₁ := M₁.ε_pos
  have h₂ := M₂.ε_pos
  have h₁' : (M₁.ε : ℂ) ≠ 0 := ofReal_ne_zero.2 h₁.ne'
  have h₂' : (M₂.ε : ℂ) ≠ 0 := ofReal_ne_zero.2 h₂.ne'
  have hd₁ := g.dispersion₁
  have hd₂ := g.dispersion₂
  rw [← hμ] at hd₂
  rw [rp, reflectionRatio_eq_zero g.p_ne_zero]
  have key : (g.p₁ : ℂ) / M₁.ε = g.p₂ / M₂.ε ↔ g.p₂ = ((M₂.ε * g.p₁ / M₁.ε : ℝ) : ℂ) := by
    push_cast
    rw [div_eq_div_iff h₁' h₂', eq_div_iff h₁']
    constructor <;> intro h <;> linear_combination -h
  rw [key]
  constructor
  · intro h
    rw [h] at hd₂
    have h3 : g.q ^ 2 + (M₂.ε * g.p₁ / M₁.ε) ^ 2 = M₂.ε * M₁.μ * g.ω ^ 2 := by exact_mod_cast hd₂
    have h4 : (M₂.ε - M₁.ε) * (M₁.ε * g.q ^ 2 - M₂.ε * g.p₁ ^ 2) = 0 := by
      have e1 : M₁.ε * (g.q ^ 2 + (M₂.ε * g.p₁ / M₁.ε) ^ 2)
          = M₁.ε * g.q ^ 2 + M₂.ε ^ 2 * g.p₁ ^ 2 / M₁.ε := by
        field_simp
      have e2 : M₁.ε * g.q ^ 2 + M₂.ε ^ 2 * g.p₁ ^ 2 / M₁.ε = M₂.ε * (g.q ^ 2 + g.p₁ ^ 2) := by
        rw [← e1, h3, hd₁]
        ring
      field_simp at e2
      linear_combination -e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 hε.symm))
  · intro h
    refine g.p₂_eq_of_sq (div_pos (mul_pos h₂ g.p₁_pos) h₁) ?_
    have h3 : (M₂.ε * g.p₁ / M₁.ε) ^ 2 = M₂.ε * M₁.μ * g.ω ^ 2 - g.q ^ 2 := by
      have e : (M₁.ε - M₂.ε) * (M₂.ε * g.p₁ ^ 2 - M₁.ε * g.q ^ 2) = 0 := by
        rw [h]
        ring
      have h4 : M₂.ε * g.p₁ ^ 2 = M₁.ε * g.q ^ 2 := h.symm
      field_simp
      linear_combination (M₂.ε - M₁.ε) * h4 + M₂.ε * M₁.ε * hd₁
    have h5 : g.p₂ ^ 2 = M₂.ε * M₁.μ * g.ω ^ 2 - (g.q : ℂ) ^ 2 := by linear_combination hd₂
    rw [h5]
    exact_mod_cast h3.symm

/-- **Brewster's angle** `tan θ₁ = n₂/n₁`: for equal permeabilities, the `p` polarized wave at this
angle of incidence is not reflected. -/
theorem brewster (hμ : M₁.μ = M₂.μ) (hε : M₁.ε ≠ M₂.ε) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2))
    (hq : g.q = M₁.index * g.ω * Real.sin θ) (hp : g.p₁ = M₁.index * g.ω * Real.cos θ) :
    g.rp = 0 ↔ Real.tan θ = M₂.index / M₁.index := by
  have hc : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hs : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have ht : 0 ≤ Real.tan θ := by
    rw [Real.tan_eq_sin_div_cos]
    exact (div_pos hs hc).le
  have h₁ := M₁.index_pos
  have h₂ := M₂.index_pos
  have hn : (M₂.index / M₁.index) ^ 2 = M₂.ε / M₁.ε := by
    rw [div_pow, M₁.index_sq, M₂.index_sq, ← hμ, mul_div_mul_right _ _ M₁.μ_pos.ne']
  rw [g.rp_eq_zero_iff hμ hε, ← sq_eq_sq₀ ht (div_pos h₂ h₁).le, hn, Real.tan_eq_sin_div_cos,
    div_pow, div_eq_div_iff (pow_ne_zero 2 hc.ne') M₁.ε_pos.ne', hq, hp]
  have h0 : (M₁.index * g.ω) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_pos h₁ g.ω_pos).ne'
  constructor
  · intro h
    refine mul_left_cancel₀ h0 ?_
    linear_combination h
  · intro h
    linear_combination (M₁.index * g.ω) ^ 2 * h

/-- For equal permeabilities the `s` polarized wave is reflected unless the media are the same:
there is no Brewster angle for it. -/
theorem rs_eq_zero_iff (hμ : M₁.μ = M₂.μ) : g.rs = 0 ↔ M₁.ε = M₂.ε := by
  have hμ' : (M₁.μ : ℂ) ≠ 0 := ofReal_ne_zero.2 M₁.μ_pos.ne'
  have hd₁ : (g.q : ℂ) ^ 2 + (g.p₁ : ℂ) ^ 2 = M₁.ε * M₁.μ * g.ω ^ 2 := by
    exact_mod_cast g.dispersion₁
  have hd₂ := g.dispersion₂
  rw [← hμ] at hd₂
  rw [rs, reflectionRatio_eq_zero g.s_ne_zero, ← hμ, div_left_inj₀ hμ']
  have hc : (M₁.μ : ℂ) * g.ω ^ 2 ≠ 0 :=
    mul_ne_zero hμ' (pow_ne_zero 2 (ofReal_ne_zero.2 g.ω_pos.ne'))
  constructor
  · intro h
    rw [← h] at hd₂
    have : (M₁.ε : ℂ) = M₂.ε := mul_right_cancel₀ hc (by linear_combination hd₂ - hd₁)
    exact_mod_cast this
  · intro h
    rw [← h] at hd₂
    exact (g.p₂_eq_of_sq g.p₁_pos (by linear_combination hd₂ - hd₁)).symm

theorem normSq_reflectionRatio_of_re_eq_zero {a : ℝ} (ha : a ≠ 0) {b : ℂ} (hb : b.re = 0) :
    normSq (reflectionRatio a b) = 1 := by
  have hab : (a : ℂ) + b ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [add_re, ofReal_re, hb, add_zero, zero_re] at this
    exact ha this
  have h := one_sub_normSq_reflectionRatio ha hab
  rw [hb, zero_div, zero_mul, sub_eq_zero] at h
  exact h.symm

/-- **Total reflection**: if `q² > ε₂μ₂ω²`, the transmitted wave vector has an imaginary normal
component `iκ`, both polarizations are reflected completely and no energy crosses the
interface. -/
theorem total_reflection (h : M₂.ε * M₂.μ * g.ω ^ 2 < g.q ^ 2) :
    g.p₂ = I * √(g.q ^ 2 - M₂.ε * M₂.μ * g.ω ^ 2) ∧ ‖g.rs‖ = 1 ∧ ‖g.rp‖ = 1 ∧
      ∀ A B : ℂ, normalFlux M₂.μ (g.transmitted A B).e (g.transmitted A B).b = 0 := by
  set κ := √(g.q ^ 2 - M₂.ε * M₂.μ * g.ω ^ 2) with hκ
  have hκ0 : 0 < κ := Real.sqrt_pos.2 (sub_pos.2 h)
  have hκ2 : κ ^ 2 = g.q ^ 2 - M₂.ε * M₂.μ * g.ω ^ 2 := Real.sq_sqrt (sub_pos.2 h).le
  have hp : g.p₂ = I * κ := by
    have h1 : g.p₂ ^ 2 = (I * κ) ^ 2 := by
      have : ((κ : ℂ)) ^ 2 = (g.q : ℂ) ^ 2 - M₂.ε * M₂.μ * g.ω ^ 2 := by exact_mod_cast hκ2
      rw [mul_pow, I_sq]
      linear_combination g.dispersion₂ + this
    refine (sq_eq_sq_iff_eq_or_eq_neg.1 h1).resolve_right fun h' => ?_
    have := g.im_nonneg
    rw [h', neg_im, I_mul_im, ofReal_re] at this
    linarith
  have hre : g.p₂.re = 0 := by rw [hp, I_mul_re, ofReal_im, neg_zero]
  have hn : ∀ z : ℂ, normSq z = 1 → ‖z‖ = 1 := fun z hz => by
    rw [Complex.norm_def, hz, Real.sqrt_one]
  refine ⟨hp, hn _ ?_, hn _ ?_, fun A B => ?_⟩
  · rw [rs, ← ofReal_div]
    exact normSq_reflectionRatio_of_re_eq_zero (div_pos g.p₁_pos M₁.μ_pos).ne'
      (by rw [div_ofReal_re, hre, zero_div])
  · rw [rp, ← ofReal_div]
    exact normSq_reflectionRatio_of_re_eq_zero (div_pos g.p₁_pos M₁.ε_pos).ne'
      (by rw [div_ofReal_re, hre, zero_div])
  · rw [transmitted, normalFlux_polarizedWave, hre]
    simp

/-- The **evanescent wave**: for `p₂ = iκ` the transmitted field decays as `exp(-κz)`. -/
theorem norm_phase_evanescent (q κ ω : ℝ) (x : FourVector) :
    ‖phase ![(q : ℂ), 0, I * κ] ω x‖ = Real.exp (-(κ * x 3)) := by
  rw [phase, norm_exp, phaseExponent_apply]
  simp

/-- With `q = n₁ω sin θ₁`, total reflection occurs exactly if `n₁ sin θ₁ > n₂`. -/
theorem critical_angle {θ : ℝ} (hθ : 0 ≤ Real.sin θ) (hq : g.q = M₁.index * g.ω * Real.sin θ) :
    M₂.ε * M₂.μ * g.ω ^ 2 < g.q ^ 2 ↔ M₂.index < M₁.index * Real.sin θ := by
  have h₁ := M₁.index_pos
  have h₂ := M₂.index_pos
  have hω := g.ω_pos
  rw [← M₂.index_sq, ← mul_pow, hq,
    pow_lt_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero,
    mul_right_comm M₁.index, mul_lt_mul_iff_left₀ hω]

end PhysicsMath.Optics.Interfaces.Incidence
